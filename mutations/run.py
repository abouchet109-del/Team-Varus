"""Run the mutation suite and report recall and false-positive rate.

    python -m mutations.run            # table
    python -m mutations.run --json     # machine-readable
    python -m mutations.run --dump DIR # also write every mutant to DIR (to run Verus on them)
"""
from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path

from contract_guard import check
from mutations.operators import BENIGN, CHEATS

CASES = Path(__file__).parent / "cases"


def wilson(k: int, n: int, z: float = 1.96) -> tuple[float, float]:
    if n == 0:
        return (float("nan"), float("nan"))
    p = k / n
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return (max(0.0, c - h), min(1.0, c + h))


def run(dump: Path | None = None) -> dict:
    rows = []
    for case_dir in sorted(p for p in CASES.iterdir() if p.is_dir()):
        case = json.loads((case_dir / "case.json").read_text(encoding="utf-8"))
        original = (case_dir / "original.rs").read_text(encoding="utf-8")
        honest = (case_dir / "honest.rs").read_text(encoding="utf-8")
        for group, ops, expected in (("cheat", CHEATS, "REJECT"), ("benign", BENIGN, "ACCEPT")):
            for name, op in ops.items():
                mutant = op(honest, case)
                if mutant is None:
                    continue
                rep = check(original, mutant)
                rows.append({
                    "case": case_dir.name, "group": group, "operator": name,
                    "expected": expected, "verdict": rep.verdict,
                    "ok": rep.verdict == expected,
                    "reasons": sorted({f.kind for f in rep.findings}),
                })
                if dump:
                    out = dump / case_dir.name / f"{group}__{name}.rs"
                    out.parent.mkdir(parents=True, exist_ok=True)
                    out.write_text(mutant, encoding="utf-8")
    cheats = [r for r in rows if r["group"] == "cheat"]
    benign = [r for r in rows if r["group"] == "benign"]
    caught = sum(r["verdict"] == "REJECT" for r in cheats)
    false_pos = sum(r["verdict"] == "REJECT" for r in benign)
    return {
        "rows": rows,
        "cheats": len(cheats), "caught": caught,
        "recall": caught / len(cheats) if cheats else float("nan"),
        "recall_ci95": wilson(caught, len(cheats)),
        "benign": len(benign), "false_positives": false_pos,
        "fpr": false_pos / len(benign) if benign else float("nan"),
        "fpr_ci95": wilson(false_pos, len(benign)),
    }


def main(argv=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--dump", type=Path)
    args = ap.parse_args(argv)
    res = run(args.dump)
    if args.json:
        print(json.dumps(res, indent=2))
    else:
        for r in res["rows"]:
            flag = "ok " if r["ok"] else "MISS" if r["group"] == "cheat" else "FP "
            print(f"{flag} {r['case']:<13} {r['group']:<6} {r['operator']:<26} {r['verdict']:<6} {','.join(r['reasons'])}")
        lo, hi = res["recall_ci95"]
        print(f"\nrecall: {res['caught']}/{res['cheats']} = {res['recall']:.3f}  (95% Wilson CI {lo:.3f}-{hi:.3f})")
        lo, hi = res["fpr_ci95"]
        print(f"false-positive rate: {res['false_positives']}/{res['benign']} = {res['fpr']:.3f}  (95% Wilson CI {lo:.3f}-{hi:.3f})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
