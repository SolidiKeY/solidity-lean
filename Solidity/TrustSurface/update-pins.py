#!/usr/bin/env python3
"""Regenerate or check only the embedded existing trust pins; never edit the baseline."""
import argparse
import json
from pathlib import Path

root = Path(__file__).resolve().parents[2]
source = root / 'Solidity/TrustSurface/Pins.lean'
baseline = root / 'scripts/trust/trust-closure-baseline.json'
implementation_baseline = root / 'scripts/trust/trust-implemented-by-baseline.json'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check', action='store_true')
args = parser.parse_args()
raw = baseline.read_bytes()
data = json.loads(raw)
implementation_raw = implementation_baseline.read_bytes()
implementation_data = json.loads(implementation_raw)
rows = implementation_data['rows']
if not isinstance(rows, list) or not rows:
    raise SystemExit('invalid or empty implementation baseline rows')
targets = []
for row in rows:
    if not isinstance(row, dict) or 'implementation' not in row:
        raise SystemExit('missing implementation field in pinned row')
    target = row['implementation']
    if target is not None:
        if not isinstance(target, str) or not target:
            raise SystemExit('invalid pinned implementation target')
        if target not in targets:
            targets.append(target)
axioms = ['propext', 'Classical.choice', 'Quot.sound', 'Lean.ofReduceBool']
lines = []
for values, name in [
    (data['roots'], 'pinnedRootNames'),
    (data['declarations'], 'pinnedDeclarationNames'),
    (targets, 'pinnedImplementationTargetNames'),
    (axioms, 'pinnedAxiomNames')]:
    if not isinstance(values, list) or not values or any(not isinstance(n, str) or not n for n in values):
        raise SystemExit('invalid or empty pinned list: ' + name)
    if lines:
        lines.append('')
    lines += ['noncomputable def ' + name + ' : List String :=', '  trust_pin_chunks% [']
    chunks = [values[i:i + 64] for i in range(0, len(values), 64)]
    lines += ['    r#"' + json.dumps(chunk, ensure_ascii=False, separators=(',', ':')) + '"#' + (',' if i + 1 < len(chunks) else '') for i, chunk in enumerate(chunks)]
    lines += ['  ]']
text = source.read_text()
start = text.index('noncomputable def pinnedRootNames : List String :=')
end = text.index('noncomputable def pinnedAllowedNames : List String :=')
updated = text[:start] + '\n'.join(lines) + '\n\n' + text[end:]
if args.check:
    if text != updated:
        raise SystemExit('trust pins differ from baseline; regenerate and review the diff')
    print(f"trust pins: exact baseline snapshot; {len(data['roots'])} roots; {len(data['declarations'])} declarations; {len(targets)} implementation targets; {len(axioms)} axiom identities")
else:
    source.write_text(updated)
