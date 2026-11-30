#!/usr/bin/env python3
"""Regenerate or verify the Lean snapshot using the repository prose checker."""
import argparse
from fractions import Fraction
import importlib.machinery
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / "Solidity/DocLint/Corpus.lean"


def load_checker():
    loader = importlib.machinery.SourceFileLoader("prose_budget", str(ROOT / "scripts/check-prose-budget"))
    spec = importlib.util.spec_from_loader(loader.name, loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module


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
        rows.append(f"  ⟨{json.dumps(area, ensure_ascii=False)}, {json.dumps(metric, ensure_ascii=False)}, {row['numerator']}, {row['denominator']}, "
                    f"{ratio.numerator}, {ratio.denominator}, {margin.numerator}, {margin.denominator}, "
                    f"{residual.numerator}, {residual.denominator}, {enforced}⟩")
    return "import Solidity.DocLint.Model\n\nnamespace Solidity.DocLint\n\ndef checkedCorpus : List Row := [\n" + ",\n".join(rows) + "\n]\n\nend Solidity.DocLint\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    output = render()
    if args.write:
        DEST.write_text(output, encoding="utf-8")
    elif not DEST.exists() or DEST.read_text(encoding="utf-8") != output:
        raise SystemExit("doc-lint snapshot differs from current checker measurements/policy")
    else:
        print("doc-lint snapshot matches checker measurements and policy")


if __name__ == "__main__":
    main()
