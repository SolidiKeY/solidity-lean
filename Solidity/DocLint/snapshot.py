#!/usr/bin/env python3
"""Regenerate or verify the Lean snapshot using the repository prose checker."""
import argparse
import hashlib
from fractions import Fraction
import importlib.machinery
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / "Solidity/DocLint/Corpus.lean"
MANIFEST = ROOT / "Solidity/DocLint/Corpus.lean.sha256"


def manifest_line(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest() + "  Solidity/DocLint/Corpus.lean\n"


def write_manifest(text):
    MANIFEST.write_text(manifest_line(text), encoding="utf-8")


def manifest_matches(text):
    return MANIFEST.exists() and MANIFEST.read_text(encoding="utf-8") == manifest_line(text)


def load_checker():
    loader = importlib.machinery.SourceFileLoader("prose_budget", str(ROOT / "scripts/check-prose-budget"))
    spec = importlib.util.spec_from_loader(loader.name, loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module


def lean_string(value):
    # Lean accepts Unicode escapes for the two JSON controls it cannot parse.
    pieces = []
    for char in value:
        if char == "\b":
            pieces.append("\\u0008")
        elif char == "\f":
            pieces.append("\\u000c")
        else:
            pieces.append(json.dumps(char, ensure_ascii=False)[1:-1])
    return '"' + "".join(pieces) + '"'


def render():
    checker = load_checker()
    policy = checker.read_baseline(ROOT / "scripts/prose-baseline.json")["_candidate"]
    checker.validate_history(ROOT)
    checker.validate_active(policy, checker.previous_policy(ROOT, "HEAD"))
    report = checker.candidate_report(ROOT, checker.counts(ROOT), policy)
    rows = []
    for row in report["rows"]:
        area, metric = row["area"], row["metric"]
        calibration = policy["calibration"].get(area)
        entry = calibration["metrics"][metric] if calibration else None
        ratio = Fraction(entry["ratio"]) if entry else Fraction(0)
        margin = Fraction(entry["margin"]) if entry else Fraction(0)
        residual = Fraction(policy["activation"]["residuals"].get(area, {}).get(metric, "0"))
        enforced = "true" if row["enforced"] else "false"
        rows.append(f"  ⟨{lean_string(area)}, {lean_string(metric)}, {row['numerator']}, {row['denominator']}, "
                    f"{ratio.numerator}, {ratio.denominator}, {margin.numerator}, {margin.denominator}, "
                    f"{residual.numerator}, {residual.denominator}, {enforced}⟩")
    return "import Solidity.DocLint.Model\n\nnamespace Solidity.DocLint\n\ndef checkedCorpus : List Row := [\n" + ",\n".join(rows) + "\n]\n\nend Solidity.DocLint\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write:
        # The generated Lean file is part of the measured corpus. A changed row
        # count changes its own code-line denominator, so regenerate to a fixed point.
        original = DEST.read_bytes() if DEST.exists() else None
        try:
            for attempt in range(5):
                output = render()
                if DEST.exists() and DEST.read_text(encoding="utf-8") == output:
                    write_manifest(output)
                    print("doc-lint snapshot matches checker measurements and policy")
                    return
                if attempt == 4:
                    raise SystemExit("doc-lint snapshot did not stabilize after four writes")
                DEST.write_text(output, encoding="utf-8")
        except BaseException:
            if original is None:
                DEST.unlink(missing_ok=True)
            else:
                DEST.write_bytes(original)
            raise
    output = render()
    if not DEST.exists() or DEST.read_text(encoding="utf-8") != output:
        raise SystemExit("doc-lint snapshot differs from current checker measurements/policy")
    if not manifest_matches(output):
        raise SystemExit("doc-lint snapshot sha256 manifest is stale; rerun with --write")
    print("doc-lint snapshot matches checker measurements and policy")


if __name__ == "__main__":
    main()
