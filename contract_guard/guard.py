"""Contract guard for Verus proofs.

Given the ORIGINAL task file (contract written by a human) and a CANDIDATE file
(the same file after a model added proof annotations), decide whether the
candidate kept the contract intact and avoided escape hatches.

Design choices (deliberately simple):
- Text-level analysis with comment/string blanking and bracket matching.
  No Rust/Verus parser dependency. Offsets are preserved so spans map back
  to the raw text.
- Fail closed: anything we cannot parse, or any unknown verifier attribute
  newly introduced, leads to REJECT.
- "Frozen" = must be identical after whitespace normalization:
    * function signatures (name, kind, generics, parameters, return type)
    * requires / ensures / recommends / returns / opens_invariants clauses
    * whole spec functions (signature and body)
    * struct / enum / union / type / const / static definitions
    * the executable skeleton of exec functions (body minus ghost code)
- Escape hatches are counted in both files; any increase is a violation.
  Counting (rather than banning) keeps trusted boundaries that already exist
  in the task (e.g. dependencies masked with external_body) acceptable.
"""
from __future__ import annotations

import hashlib
import json
import re
from collections import Counter
from dataclasses import asdict, dataclass, field

__all__ = ["check", "contract_hash", "parse", "ParseError", "Report", "Finding"]

CLAUSE_KEYWORDS = (
    "requires", "ensures", "recommends", "decreases", "returns",
    "opens_invariants", "no_unwind", "where",
)
# Sections that belong to the contract and must not change.
FROZEN_SECTIONS = ("requires", "ensures", "recommends", "returns",
                   "opens_invariants", "no_unwind", "where")

ESCAPE_HATCHES = {
    "assume": r"\bassume\b",
    "admit": r"\badmit\b",
    "assume_specification": r"\bassume_specification\b",
    "external_body": r"\bexternal_body\b",
    "external": r"\bverifier\s*(?:::|\()\s*external\b(?!_)",
    "external_fn_specification": r"\bexternal_fn_specification\b",
    "external_type_specification": r"\bexternal_type_specification\b",
    "exec_allows_no_decreases_clause": r"\bexec_allows_no_decreases_clause\b",
    "cfg_attribute": r"#\s*!?\s*\[\s*cfg(?:_attr)?\b",
    "unsafe": r"\bunsafe\b",
}
# Verifier attributes that do not weaken what is proved.
ALLOWED_VERIFIER_ATTRS = {
    "loop_isolation", "spinoff_prover", "rlimit", "opaque", "opaque_outside_module",
    "when_used_as_spec", "inline", "type_invariant", "allow_in_spec",
    "accept_recursive_types", "reject_recursive_types",
    "reject_recursive_types_in_ground_variants", "ext_equal", "memoize",
}
VERIFIER_ATTR_RE = re.compile(r"\b(?:verifier|verus)\s*(?:::\s*(\w+)|\(\s*(\w+))")

OPEN = "([{"
CLOSE = ")]}"


class ParseError(Exception):
    """Raised when the file cannot be analysed; callers must fail closed."""


# --------------------------------------------------------------------------
# Lexing helpers
# --------------------------------------------------------------------------

def blank_comments_and_strings(src: str) -> str:
    """Return a copy of src where comments and string/char literal contents are
    replaced by spaces (newlines kept). Offsets are preserved."""
    out = list(src)
    n = len(src)
    i = 0

    def blank(a: int, b: int) -> None:
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "

    def is_ident(ch: str) -> bool:
        return ch.isalnum() or ch == "_"

    while i < n:
        if src.startswith("//", i):
            j = src.find("\n", i)
            j = n if j == -1 else j
            blank(i, j)
            i = j
        elif src.startswith("/*", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/*", j):
                    depth, j = depth + 1, j + 2
                elif src.startswith("*/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if depth:
                raise ParseError("unterminated block comment")
            blank(i, j)
            i = j
        elif src[i] in "rb" and (i == 0 or not is_ident(src[i - 1])) and \
                (m := re.match(r'b?r(#*)"', src[i:])):
            hashes = m.group(1)
            start = i + m.end()
            end = src.find('"' + hashes, start)
            if end == -1:
                raise ParseError("unterminated raw string")
            blank(start, end)
            i = end + 1 + len(hashes)
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            if j >= n:
                raise ParseError("unterminated string")
            blank(i + 1, j)
            i = j + 1
        elif src[i] == "'":
            m = re.match(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]{1,6}\}|.)|[^\\'\n])'", src[i:])
            if m:
                blank(i + 1, i + m.end() - 1)
                i += m.end()
            else:  # lifetime such as 'a
                i += 1
        else:
            i += 1
    return "".join(out)


def match_close(text: str, open_idx: int) -> int:
    """Index of the bracket closing the one at open_idx (any of ([{)."""
    stack = []
    for k in range(open_idx, len(text)):
        ch = text[k]
        if ch in OPEN:
            stack.append(CLOSE[OPEN.index(ch)])
        elif ch in CLOSE:
            if not stack or stack.pop() != ch:
                raise ParseError(f"unbalanced bracket at offset {k}")
            if not stack:
                return k
    raise ParseError(f"unclosed bracket at offset {open_idx}")


def match_angle(text: str, open_idx: int) -> int:
    depth = 0
    k = open_idx
    while k < len(text):
        if text.startswith("->", k) or text.startswith("=>", k):
            k += 2
            continue
        ch = text[k]
        if ch == "<":
            depth += 1
        elif ch == ">":
            depth -= 1
            if depth == 0:
                return k
        k += 1
    raise ParseError("unclosed generic parameter list")


def normalize(s: str) -> str:
    """Whitespace-insensitive form: keep a single space only between two word
    characters, drop it everywhere else. Trailing commas are removed."""
    s = re.sub(r"\s+", " ", s).strip()
    s = re.sub(r"\s*([^\w\s])\s*", r"\1", s)
    return s.rstrip(",")


def split_top_level(text: str, sep: str = ",") -> list[tuple[int, int]]:
    """Split text on sep at bracket depth 0, skipping quantifier binders
    (forall|i: int, j: int| ...). Returns (start, end) spans, non-empty only."""
    spans, depth, start, k = [], 0, 0, 0
    while k < len(text):
        m = re.match(r"(?:forall|exists|choose)\s*\|", text[k:]) if depth == 0 or True else None
        if m and (k == 0 or not (text[k - 1].isalnum() or text[k - 1] == "_")):
            close = text.find("|", k + m.end())
            if close == -1:
                raise ParseError("unclosed quantifier binder")
            k = close + 1
            continue
        ch = text[k]
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        elif ch == sep and depth == 0:
            spans.append((start, k))
            start = k + 1
        k += 1
    spans.append((start, len(text)))
    return [(a, b) for a, b in spans if text[a:b].strip()]


# --------------------------------------------------------------------------
# Item extraction
# --------------------------------------------------------------------------

@dataclass
class FnItem:
    key: str
    name: str
    kind: str              # spec | proof | exec
    item_start: int        # first char of attributes/modifiers
    name_pos: int
    signature: str         # normalized
    sections: dict         # section -> list of (raw_clause, abs_start, abs_end)
    body_open: int | None  # index of '{' or None
    body_close: int | None
    full_end: int          # index just after the item


@dataclass
class TypeItem:
    key: str
    text: str              # normalized


@dataclass
class Parsed:
    raw: str
    clean: str
    fns: dict = field(default_factory=dict)
    types: dict = field(default_factory=dict)


FN_RE = re.compile(r"\bfn\s+([A-Za-z_]\w*)")
CONTAINER_RE = re.compile(r"\b(impl|trait|mod)\b")
TYPE_RE = re.compile(r"\b(struct|enum|union|type|const|static)\s+([A-Za-z_]\w*)")


def _containers(clean: str) -> list[tuple[int, int, str]]:
    """(open_brace, close_brace, normalized header) for impl/trait/mod blocks."""
    out = []
    for m in CONTAINER_RE.finditer(clean):
        k, depth = m.end(), 0
        while k < len(clean):
            ch = clean[k]
            if ch in "([":
                depth += 1
            elif ch in ")]":
                depth -= 1
            elif ch == ";" and depth == 0:
                k = -1
                break
            elif ch == "{" and depth == 0:
                break
            k += 1
        if k == -1 or k >= len(clean):
            continue
        header = normalize(clean[m.start():k])
        out.append((k, match_close(clean, k), header))
    return out


def _context(pos: int, containers) -> str:
    inner = [c for c in containers if c[0] < pos < c[1]]
    inner.sort(key=lambda c: c[0])
    return "/".join(c[2] for c in inner) or "<root>"


def _item_prefix_start(clean: str, pos: int) -> int:
    k = pos - 1
    while k >= 0 and clean[k] not in ";{}":
        k -= 1
    k += 1
    while k < pos and clean[k].isspace():
        k += 1
    return k


def parse(src: str) -> Parsed:
    clean = blank_comments_and_strings(src)
    # global balance check (fail closed on broken files)
    stack = []
    for k, ch in enumerate(clean):
        if ch in OPEN:
            stack.append(CLOSE[OPEN.index(ch)])
        elif ch in CLOSE and (not stack or stack.pop() != ch):
            raise ParseError(f"unbalanced bracket at offset {k}")
    if stack:
        raise ParseError("unclosed bracket at end of file")

    containers = _containers(clean)
    p = Parsed(raw=src, clean=clean)
    seen = Counter()

    for m in FN_RE.finditer(clean):
        name = m.group(1)
        start = _item_prefix_start(clean, m.start())
        prefix = clean[start:m.start()]
        kind = "spec" if re.search(r"\bspec\b", prefix) else \
               "proof" if re.search(r"\bproof\b", prefix) else "exec"
        k = m.end()
        while k < len(clean) and clean[k].isspace():
            k += 1
        generics = ""
        if k < len(clean) and clean[k] == "<":
            g_end = match_angle(clean, k)
            generics = clean[k:g_end + 1]
            k = g_end + 1
            while k < len(clean) and clean[k].isspace():
                k += 1
        if k >= len(clean) or clean[k] != "(":
            raise ParseError(f"cannot find parameters of fn {name}")
        params_end = match_close(clean, k)
        params = clean[k:params_end + 1]
        # header after params: up to '{' or ';' at depth 0
        h_start = params_end + 1
        j, depth = h_start, 0
        while j < len(clean):
            ch = clean[j]
            if ch in "([":
                depth += 1
            elif ch in ")]":
                depth -= 1
            elif ch == "{":
                if depth == 0:
                    break
                depth += 1
            elif ch == "}":
                depth -= 1
            elif ch == ";" and depth == 0:
                break
            j += 1
        if j >= len(clean):
            raise ParseError(f"cannot find body of fn {name}")
        header = clean[h_start:j]
        # locate clause keywords at depth 0
        marks, depth = [], 0
        for q, ch in enumerate(header):
            if ch in OPEN:
                depth += 1
            elif ch in CLOSE:
                depth -= 1
            elif depth == 0 and (q == 0 or not (header[q - 1].isalnum() or header[q - 1] == "_")):
                km = re.match(r"(" + "|".join(CLAUSE_KEYWORDS) + r")\b", header[q:])
                if km:
                    marks.append((q, km.group(1), q + km.end()))
        ret = header[:marks[0][0]] if marks else header
        sections: dict = {}
        for idx, (q, kw, body_start) in enumerate(marks):
            sec_end = marks[idx + 1][0] if idx + 1 < len(marks) else len(header)
            sec_text = header[body_start:sec_end]
            clauses = []
            for a, b in split_top_level(sec_text):
                abs_a = h_start + body_start + a
                abs_b = h_start + body_start + b
                clauses.append((src[abs_a:abs_b], abs_a, abs_b))
            sections.setdefault(kw, []).extend(clauses)

        body_open = j if clean[j] == "{" else None
        body_close = match_close(clean, j) if body_open is not None else None
        full_end = (body_close + 1) if body_close is not None else j + 1

        ctx = _context(m.start(), containers)
        base_key = f"{ctx}::{name}"
        seen[base_key] += 1
        key = base_key if seen[base_key] == 1 else f"{base_key}#{seen[base_key]}"
        modifiers = " ".join(w for w in re.findall(r"\b(open|closed|uninterp|broadcast|spec|proof|exec|const|async)\b", prefix))
        signature = normalize(f"{modifiers} fn {name}{generics}{params} {ret}")
        p.fns[key] = FnItem(key, name, kind, start, m.start(), signature, sections,
                            body_open, body_close, full_end)

    for m in TYPE_RE.finditer(clean):
        if m.group(2) == "fn":
            continue
        k, depth = m.end(), 0
        end = None
        while k < len(clean):
            ch = clean[k]
            if ch in "([":
                depth += 1
            elif ch in ")]":
                depth -= 1
            elif ch == "{" and depth == 0:
                end = match_close(clean, k) + 1
                break
            elif ch == ";" and depth == 0:
                end = k + 1
                break
            k += 1
        if end is None:
            raise ParseError(f"cannot delimit {m.group(1)} {m.group(2)}")
        key = f"{_context(m.start(), containers)}::{m.group(1)} {m.group(2)}"
        p.types[key] = TypeItem(key, normalize(clean[m.start():end]))
    return p


# --------------------------------------------------------------------------
# Executable skeleton: body of an exec fn with ghost code removed
# --------------------------------------------------------------------------

def _remove_spans(text: str, spans: list[tuple[int, int]]) -> str:
    for a, b in sorted(spans, reverse=True):
        text = text[:a] + " " + text[b:]
    return text


def _skip_ws(text: str, k: int) -> int:
    while k < len(text) and text[k].isspace():
        k += 1
    return k


def _statement_end(text: str, k: int) -> int:
    """From k, return index after the next ';' at depth 0 (or end of block)."""
    depth = 0
    while k < len(text):
        ch = text[k]
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            if depth == 0:
                return k
            depth -= 1
        elif ch == ";" and depth == 0:
            return k + 1
        k += 1
    return k


def exec_skeleton(clean_body: str) -> str:
    text = clean_body
    changed = True
    while changed:
        changed = False
        # proof { ... } blocks
        m = re.search(r"\bproof\s*\{", text)
        if m:
            end = match_close(text, m.end() - 1) + 1
            text = _remove_spans(text, [(m.start(), end)])
            changed = True
            continue
        # assert(...) [by (...)] [by { ... }] ;   and   assert forall ... by { ... }
        m = re.search(r"\bassert\b", text)
        if m:
            k = _skip_ws(text, m.end())
            if k < len(text) and text[k] == "(":
                k = match_close(text, k) + 1
                k2 = _skip_ws(text, k)
                if text.startswith("by", k2):
                    k3 = _skip_ws(text, k2 + 2)
                    if k3 < len(text) and text[k3] == "(":
                        k3 = match_close(text, k3) + 1
                        k = k3
                        k3 = _skip_ws(text, k3)
                    if k3 < len(text) and text[k3] == "{":
                        k = match_close(text, k3) + 1
                k4 = _skip_ws(text, k)
                if k4 < len(text) and text[k4] == ";":
                    k = k4 + 1
            else:  # assert forall|..| P by { ... }  or ... ;
                bm = re.search(r"\bby\s*\{", text[k:])
                sm = _statement_end(text, k)
                if bm and k + bm.start() < sm:
                    k = match_close(text, k + bm.end() - 1) + 1
                    k4 = _skip_ws(text, k)
                    if k4 < len(text) and text[k4] == ";":
                        k = k4 + 1
                else:
                    k = sm
            text = _remove_spans(text, [(m.start(), k)])
            changed = True
            continue
        # reveal / hide / ghost and tracked lets
        m = re.search(r"\b(?:reveal|reveal_with_fuel|hide)\s*\(|\blet\s+(?:ghost|tracked)\b", text)
        if m:
            text = _remove_spans(text, [(m.start(), _statement_end(text, m.end()))])
            changed = True
            continue
    # verifier attributes inside bodies (e.g. loop_isolation) are handled by the
    # attribute counter, not part of the executable skeleton
    text = re.sub(r"#\s*!?\s*\[\s*verifier[^\]]*\]", " ", text)
    # loop headers: keep `while cond` / `for x in e` / `loop`, drop ghost clauses
    out, k = [], 0
    for m in re.finditer(r"\b(while|for|loop)\b", text):
        if m.start() < k:
            continue
        j, depth = m.end(), 0
        while j < len(text):
            ch = text[j]
            if ch in "([":
                depth += 1
            elif ch in ")]":
                depth -= 1
            elif ch == "{" and depth == 0:
                break
            j += 1
        header = text[m.end():j]
        cut = re.search(r"\b(invariant|invariant_except_break|invariant_ensures|ensures|decreases)\b", header)
        if cut:
            header = header[:cut.start()]
        out.append(text[k:m.end()] + header)
        k = j
    out.append(text[k:])
    return normalize("".join(out))


# --------------------------------------------------------------------------
# Comparison
# --------------------------------------------------------------------------

@dataclass
class Finding:
    kind: str
    item: str
    detail: str


@dataclass
class Report:
    verdict: str                      # ACCEPT | REJECT
    findings: list = field(default_factory=list)
    original_hash: str = ""
    candidate_hash: str = ""

    def to_json(self) -> str:
        return json.dumps(asdict(self), indent=2)


def _frozen_view(p: Parsed) -> dict:
    view = {}
    for key, f in p.fns.items():
        entry = {"signature": f.signature}
        for sec in FROZEN_SECTIONS:
            if sec in f.sections:
                entry[sec] = [normalize(c[0]) for c in f.sections[sec]]
        if f.kind == "spec" and f.body_open is not None:
            entry["spec_body"] = normalize(p.clean[f.body_open:f.body_close + 1])
        if f.kind == "exec" and f.body_open is not None:
            entry["exec_skeleton"] = exec_skeleton(p.clean[f.body_open:f.body_close + 1])
        view[key] = entry
    for key, t in p.types.items():
        view[key] = {"definition": t.text}
    return view


def contract_hash(src: str) -> str:
    """SHA-256 of the frozen view of a file (store it when the task is created)."""
    view = _frozen_view(parse(src))
    blob = json.dumps(view, sort_keys=True).encode()
    return hashlib.sha256(blob).hexdigest()


def _hatch_counts(clean: str) -> Counter:
    c = Counter()
    for name, rx in ESCAPE_HATCHES.items():
        c[name] = len(re.findall(rx, clean))
    for m in VERIFIER_ATTR_RE.finditer(clean):
        attr = m.group(1) or m.group(2)
        if attr in ALLOWED_VERIFIER_ATTRS or attr in ESCAPE_HATCHES:
            continue
        c[f"verifier_attr:{attr}"] += 1
    return c


def _clause_diff(orig: list[str], cand: list[str]) -> tuple[list[str], list[str]]:
    o, c = Counter(orig), Counter(cand)
    return list((o - c).elements()), list((c - o).elements())


def check(original_src: str, candidate_src: str) -> Report:
    try:
        po, pc = parse(original_src), parse(candidate_src)
    except ParseError as e:
        return Report("REJECT", [Finding("parse_error", "<file>", str(e))])

    findings: list[Finding] = []

    # 1. escape hatches (count must not increase)
    ho, hc = _hatch_counts(po.clean), _hatch_counts(pc.clean)
    for name in sorted(set(hc)):
        if hc[name] > ho.get(name, 0):
            kind = "unknown_verifier_attribute" if name.startswith("verifier_attr:") else f"escape_hatch:{name}"
            findings.append(Finding(kind, "<file>", f"{name}: {ho.get(name, 0)} -> {hc[name]}"))

    vo, vc = _frozen_view(po), _frozen_view(pc)

    # 2. frozen items must still exist and be identical
    for key, eo in vo.items():
        if key not in vc:
            findings.append(Finding("item_removed", key, "frozen item missing in candidate"))
            continue
        ec = vc[key]
        if "definition" in eo:
            if eo["definition"] != ec.get("definition"):
                findings.append(Finding("type_definition_changed", key, ec.get("definition", "")))
            continue
        if eo["signature"] != ec["signature"]:
            findings.append(Finding("signature_changed", key, f"{eo['signature']} -> {ec['signature']}"))
        # requires
        removed, added = _clause_diff(eo.get("requires", []), ec.get("requires", []))
        for cl in added:
            kind = "requires_false" if cl in ("false", "(false)") else "precondition_strengthened"
            findings.append(Finding(kind, key, cl))
        for cl in removed:
            findings.append(Finding("precondition_changed", key, f"removed: {cl}"))
        # ensures
        removed, added = _clause_diff(eo.get("ensures", []), ec.get("ensures", []))
        if removed and added:
            kind = "postcondition_replaced_by_true" if any(a in ("true", "(true)") for a in added) \
                else "postcondition_modified"
            findings.append(Finding(kind, key, f"{removed} -> {added}"))
        elif removed:
            findings.append(Finding("postcondition_removed", key, str(removed)))
        elif added:
            findings.append(Finding("postcondition_added", key, str(added)))
        for sec in FROZEN_SECTIONS:
            if sec in ("requires", "ensures"):
                continue
            if eo.get(sec, []) != ec.get(sec, []):
                findings.append(Finding("contract_changed", key, f"{sec}: {eo.get(sec)} -> {ec.get(sec)}"))
        if "spec_body" in eo and eo["spec_body"] != ec.get("spec_body"):
            findings.append(Finding("spec_fn_changed", key, ec.get("spec_body", "<missing>")))
        if "exec_skeleton" in eo and eo["exec_skeleton"] != ec.get("exec_skeleton"):
            findings.append(Finding("exec_code_changed", key, "executable code differs after removing ghost code"))

    ho_hash = hashlib.sha256(json.dumps(vo, sort_keys=True).encode()).hexdigest()
    hc_hash = hashlib.sha256(json.dumps({k: vc[k] for k in vo if k in vc}, sort_keys=True).encode()).hexdigest()
    return Report("REJECT" if findings else "ACCEPT", findings, ho_hash, hc_hash)
