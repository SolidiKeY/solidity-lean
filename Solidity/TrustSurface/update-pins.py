#!/usr/bin/env python3
"""Regenerate or check only the embedded existing trust pins; never edit the baseline."""
import argparse
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parents[2]
source = root / 'Solidity/TrustSurface/Pins.lean'
baseline = root / 'scripts/trust/trust-closure-baseline.json'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check', action='store_true')
args = parser.parse_args()
raw = baseline.read_bytes()
data = json.loads(raw)
lines = ['-- BEGIN PINNED DATA', '-- Baseline SHA-256: ' + hashlib.sha256(raw).hexdigest()]
for key, name, description in [
    ('roots', 'pinnedRootNames', 'The main-theorem roots pinned by the existing statement-closure inventory.'),
    ('declarations', 'pinnedDeclarationNames', 'Existing statement-closure declaration ceiling, with no added names.')]:
    values = data[key]
    if not values or any(not isinstance(n, str) or not n for n in values):
        raise SystemExit('invalid or empty baseline field: ' + key)
    lines += ['', '/-- ' + description + ' -/', 'noncomputable def ' + name + ' : List String :=', '  trust_pin_chunks% [']
    chunks = [values[i:i + 64] for i in range(0, len(values), 64)]
    lines += ['    r#"' + json.dumps(chunk, ensure_ascii=False, separators=(',', ':')) + '"#' + (',' if i + 1 < len(chunks) else '') for i, chunk in enumerate(chunks)]
    lines += ['  ]']
lines += ['-- END PINNED DATA']
text = source.read_text()
start = text.index('-- BEGIN PINNED DATA')
end = text.index('-- END PINNED DATA') + len('-- END PINNED DATA')
updated = text[:start] + '\n'.join(lines) + text[end:]
if args.check:
    if text != updated:
        raise SystemExit('trust pins differ from baseline; regenerate and review the diff')
    print(f"trust pins: exact baseline snapshot; {len(data['roots'])} roots; {len(data['declarations'])} declarations")
else:
    source.write_text(updated)
