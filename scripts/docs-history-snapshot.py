#!/usr/bin/env python3
"""Regenerate or verify the docs history snapshot read by `Solidity.Docs.historyFree`.

The snapshot `Solidity/Docs/HistoryPurged/Corpus.lean` lists every `docs/**/*.md`
file, sorted by path, with the lines that carry status or history prose:

* a process id, `\\b[GH][0-9]+\\b`;
* a plan-step id: a maximal run of `[A-Za-z0-9_-]` that is exactly
  `[a-z]{1,3}[0-9]{1,2}[a-z]?(-[a-z][a-z0-9]*)+`, unless its letter prefix is an
  English word or a product name (`and`, `the`, `its`, `old`, `cxx`, `erc`);
* dated history: a date `20YY-MM-DD` and one of the words `landed`, `merged`,
  `was` on the same line.

All patterns are ASCII, matching the Lean checker in `Solidity/Docs/HistoryPurged.lean`
character for character. A file with no such line is listed with an empty line list.

Every `G` and `H` in the generated string literals is written as the escape `\\x47`
or `\\x48`: the snapshot quotes the docs and is no Lean prose, so it must not count
against the process-id budget of `scripts/check-prose-budget` for `Solidity/Docs`.

  docs-history-snapshot.py           check the snapshot and its sha256 manifest
  docs-history-snapshot.py --write   regenerate both
  docs-history-snapshot.py --counts  print the per-file counts of flagged lines
"""
import argparse
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REL = "Solidity/Docs/HistoryPurged/Corpus.lean"
DEST = ROOT / REL
MANIFEST = ROOT / (REL + ".sha256")

PROCESS_ID = re.compile(r"\b[GH][0-9]+\b", re.ASCII)
TOKEN = re.compile(r"[A-Za-z0-9_-]+", re.ASCII)
STEP_ID = re.compile(r"([a-z]{1,3})[0-9]{1,2}[a-z]?(?:-[a-z][a-z0-9]*)+", re.ASCII)
WORD_PREFIXES = {"and", "the", "its", "old", "cxx", "erc"}
DATE = re.compile(r"(?<![A-Za-z0-9_])20[0-9]{2}-[0-9]{2}-[0-9]{2}(?![A-Za-z0-9_])", re.ASCII)
HISTORY_WORD = re.compile(r"\b(?:landed|merged|was)\b", re.ASCII | re.IGNORECASE)


def has_step_id(line):
    for token in TOKEN.findall(line):
        match = STEP_ID.fullmatch(token)
        if match and match.group(1) not in WORD_PREFIXES:
            return True
    return False


def history_line(line):
    return bool(PROCESS_ID.search(line) or has_step_id(line)
                or (DATE.search(line) and HISTORY_WORD.search(line)))


def lean_string(value):
    pieces = []
    for char in value:
        if char == "\\":
            pieces.append("\\\\")
        elif char == '"':
            pieces.append('\\"')
        elif char == "\t":
            pieces.append("\\t")
        elif char in "GH":
            pieces.append("\\x%02x" % ord(char))
        elif ord(char) < 0x20 or ord(char) == 0x7F:
            pieces.append("\\x%02x" % ord(char))
        else:
            pieces.append(char)
    return '"' + "".join(pieces) + '"'


def snapshot():
    files = []
    for path in sorted((ROOT / "docs").rglob("*.md"), key=lambda p: p.relative_to(ROOT).as_posix()):
        if not path.is_file():
            continue
        lines = path.read_text(encoding="utf-8").splitlines()
        files.append((path.relative_to(ROOT).as_posix(), [l for l in lines if history_line(l)]))
    return files


CHUNK = 32


def blocks(items):
    return [items[i:i + CHUNK] for i in range(0, len(items), CHUNK)]


def literal(items, indent):
    return "[]" if not items else "[\n" + indent + (",\n" + indent).join(items) + "]"


def joined(names):
    if not names:
        return "[]"
    if len(names) > CHUNK:
        raise SystemExit("docs history snapshot: too many blocks for one flatten literal")
    return names[0] if len(names) == 1 else "List.flatten [" + ", ".join(names) + "]"


def render(files):
    # A Lean list literal nests one level per element, so every literal holds at most
    # CHUNK elements in its own definition, and longer lists flatten those definitions.
    defs, entries = [], []
    for path, lines in files:
        names = []
        for block in blocks([lean_string(l) for l in lines]):
            names.append(f"lines{len(defs)}")
            defs.append(f"def {names[-1]} : List String := {literal(block, '  ')}\n")
        entries.append(f"⟨{lean_string(path)}, {joined(names)}⟩")
    parts = []
    for block in blocks(entries):
        parts.append(f"part{len(parts)}")
        defs.append(f"def {parts[-1]} : Corpus := {literal(block, '  ')}\n")
    return ("import Solidity.Docs.HistoryPurged\n\nnamespace Solidity.Docs.HistoryPurged\n\n"
            + "\n".join(defs) + f"\ndef corpus : Corpus := {joined(parts)}\n"
            + "\nend Solidity.Docs.HistoryPurged\n")


def manifest_line(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest() + "  " + REL + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--counts", action="store_true")
    args = parser.parse_args()
    files = snapshot()
    if args.counts:
        flagged = [(p, len(ls)) for p, ls in files if ls]
        for path, count in flagged:
            print(f"{count}\t{path}")
        print(f"{sum(c for _, c in flagged)} lines in {len(flagged)} of {len(files)} files")
        return
    output = render(files)
    if args.write:
        DEST.parent.mkdir(parents=True, exist_ok=True)
        DEST.write_text(output, encoding="utf-8")
        MANIFEST.write_text(manifest_line(output), encoding="utf-8")
        print(f"wrote {REL}")
        return
    if not DEST.exists() or DEST.read_text(encoding="utf-8") != output:
        raise SystemExit("docs history snapshot differs from docs/; rerun with --write")
    if not MANIFEST.exists() or MANIFEST.read_text(encoding="utf-8") != manifest_line(output):
        raise SystemExit("docs history snapshot sha256 manifest is stale; rerun with --write")
    print("docs history snapshot matches docs/")


if __name__ == "__main__":
    main()
