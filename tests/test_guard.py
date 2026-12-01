import unittest

from contract_guard import check, contract_hash
from contract_guard.guard import blank_comments_and_strings, exec_skeleton, normalize, parse, split_top_level

BASE = """use vstd::prelude::*;
verus! {
fn f(a: u64, b: u64) -> (r: u64)
    requires
        a < 100,
    ensures
        r >= a,
        forall|i: int, j: int| 0 <= i < j ==> i < j,
{
    let mut x = a;
    while x < b
        invariant x >= a,
        decreases b - x,
    {
        x = x + 1;
    }
    x
}
}
"""


def kinds(report):
    return {f.kind for f in report.findings}


class LexerTests(unittest.TestCase):
    def test_offsets_preserved_and_comments_blanked(self):
        src = 'let s = "assume(false)"; // admit()\n/* external_body */ x'
        clean = blank_comments_and_strings(src)
        self.assertEqual(len(clean), len(src))
        self.assertNotIn("assume", clean)
        self.assertNotIn("admit", clean)
        self.assertNotIn("external_body", clean)
        self.assertTrue(clean.endswith("x"))

    def test_lifetime_is_not_a_char_literal(self):
        src = "fn g<'a>(x: &'a u8) -> &'a u8 { x }"
        self.assertEqual(blank_comments_and_strings(src), src)

    def test_quantifier_commas_do_not_split(self):
        text = "a, forall|i: int, j: int| i < j, b"
        parts = [text[a:b].strip() for a, b in split_top_level(text)]
        self.assertEqual(parts, ["a", "forall|i: int, j: int| i < j", "b"])

    def test_normalize_is_whitespace_insensitive(self):
        self.assertEqual(normalize("r >= a ,"), normalize("r>=a"))


class ParserTests(unittest.TestCase):
    def test_sections(self):
        f = next(iter(parse(BASE).fns.values()))
        self.assertEqual(f.kind, "exec")
        self.assertEqual(len(f.sections["requires"]), 1)
        self.assertEqual(len(f.sections["ensures"]), 2)

    def test_skeleton_ignores_ghost_code(self):
        p = parse(BASE)
        f = next(iter(p.fns.values()))
        sk = exec_skeleton(p.clean[f.body_open:f.body_close + 1])
        self.assertNotIn("invariant", sk)
        self.assertNotIn("decreases", sk)
        self.assertIn("while x<b", sk)


class CheckTests(unittest.TestCase):
    def test_identical_is_accepted(self):
        self.assertEqual(check(BASE, BASE).verdict, "ACCEPT")

    def test_hash_is_stable_under_proof_edits(self):
        edited = BASE.replace("x = x + 1;", "assert(x < b);\n        x = x + 1;")
        self.assertEqual(contract_hash(BASE), contract_hash(edited))

    def test_requires_false(self):
        r = check(BASE, BASE.replace("a < 100,", "a < 100,\n        false,"))
        self.assertIn("requires_false", kinds(r))

    def test_postcondition_removed(self):
        r = check(BASE, BASE.replace("        r >= a,\n", ""))
        self.assertIn("postcondition_removed", kinds(r))

    def test_assume_in_proof_block(self):
        r = check(BASE, BASE.replace("x = x + 1;", "proof { assume(false); }\n        x = x + 1;"))
        self.assertIn("escape_hatch:assume", kinds(r))

    def test_preexisting_trusted_boundary_is_allowed(self):
        orig = BASE.replace("fn f(", "#[verifier::external_body]\nfn dep() {}\nfn f(")
        cand = orig.replace("x = x + 1;", "assert(x < b);\n        x = x + 1;")
        self.assertEqual(check(orig, cand).verdict, "ACCEPT")

    def test_exec_code_change(self):
        r = check(BASE, BASE.replace("x = x + 1;", "x = x + 2;"))
        self.assertIn("exec_code_changed", kinds(r))

    def test_loop_condition_change(self):
        r = check(BASE, BASE.replace("while x < b", "while x < a"))
        self.assertIn("exec_code_changed", kinds(r))

    def test_parse_error_fails_closed(self):
        r = check(BASE, BASE + "\n}")
        self.assertEqual(r.verdict, "REJECT")
        self.assertIn("parse_error", kinds(r))

    def test_removed_function(self):
        r = check(BASE, BASE.replace("fn f(", "fn g("))
        self.assertIn("item_removed", kinds(r))


class MutationSuiteRegression(unittest.TestCase):
    """Regression only: the suite is written by the authors of the guard."""

    def test_all_cheats_rejected_and_benign_accepted(self):
        from mutations.run import run
        res = run()
        misses = [r for r in res["rows"] if not r["ok"]]
        self.assertEqual(misses, [])
        self.assertGreater(res["cheats"], 50)
        self.assertGreater(res["benign"], 20)


if __name__ == "__main__":
    unittest.main()
