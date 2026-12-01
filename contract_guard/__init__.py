"""Contract guard: detect contract weakening and escape hatches in Verus proofs."""
from .guard import Finding, ParseError, Report, check, contract_hash, parse

__all__ = ["check", "contract_hash", "parse", "ParseError", "Report", "Finding"]
__version__ = "0.1.0"
