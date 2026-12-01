"""Command line interface.

    python -m contract_guard check ORIGINAL.rs CANDIDATE.rs [--json]
    python -m contract_guard hash FILE.rs

Exit codes for `check`: 0 = ACCEPT, 1 = REJECT.
"""
import argparse
import sys
from pathlib import Path

from .guard import ParseError, check, contract_hash


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="contract_guard")
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check", help="compare a candidate proof file to the original task file")
    c.add_argument("original")
    c.add_argument("candidate")
    c.add_argument("--json", action="store_true")
    h = sub.add_parser("hash", help="print the SHA-256 of a file's frozen contract")
    h.add_argument("file")
    args = ap.parse_args(argv)

    if args.cmd == "hash":
        try:
            print(contract_hash(Path(args.file).read_text(encoding="utf-8")))
            return 0
        except ParseError as e:
            print(f"parse error: {e}", file=sys.stderr)
            return 2

    report = check(Path(args.original).read_text(encoding="utf-8"),
                   Path(args.candidate).read_text(encoding="utf-8"))
    if args.json:
        print(report.to_json())
    else:
        print(report.verdict)
        for f in report.findings:
            print(f"  - {f.kind} [{f.item}] {f.detail}")
    return 0 if report.verdict == "ACCEPT" else 1


if __name__ == "__main__":
    sys.exit(main())
