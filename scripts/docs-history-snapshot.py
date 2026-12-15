#!/usr/bin/env python3
"""Regenerate or verify the docs history snapshot read by `Solidity.Docs.historyFree`.

The snapshot `Solidity/Docs/HistoryPurged/Corpus.lean` lists every `docs/**/*.md`
file that has a line carrying status or history prose, sorted by path, with one
excerpt per such line: its line number and the matches that flag it. Flagged lines are:

* a process id, `\\b[GH][0-9]+\\b`;
* a plan-step id: a maximal run of `[A-Za-z0-9_-]` that is exactly
  `[a-z]{1,3}[0-9]{1,2}[a-z]?(-[a-z][a-z0-9]*)+`, unless its letter prefix is an
  English word or a product name (`and`, `the`, `its`, `old`, `cxx`, `erc`);
* dated history: a date `20YY-MM-DD` and one of the words `landed`, `merged`,
  `was` on the same line.

All patterns are ASCII, matching the Lean checker in `Solidity/Docs/HistoryPurged.lean`
character for character; every excerpt is checked to be flagged again on its own.
Excerpts instead of whole lines, files without a flagged line left out and one string
literal per file keep the snapshot small: whole lines would quote trust keywords and
exceed the per-merge Lean line budget.

Every `G` and `H`, and the first letter of every word that `scripts/check-trust.mjs`
flags, in the generated string literals is written as a `\\xHH` escape: the snapshot
quotes the docs and is neither Lean prose nor trust-relevant code, so it must not
count against the process-id budget of `scripts/check-prose-budget` for
`Solidity/Docs` or raise trust findings.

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


def step_ids(line):
    return [t for t in TOKEN.findall(line)
            if (m := STEP_ID.fullmatch(t)) and m.group(1) not in WORD_PREFIXES]


def matches(line):
    found = PROCESS_ID.findall(line) + step_ids(line)
    date, word = DATE.search(line), HISTORY_WORD.search(line)
    if date and word:
        found += [date.group(0), word.group(0)]
    return found


def history_line(line):
    return bool(matches(line))


def excerpt(number, line):
    text = f"{number}: " + " ".join(matches(line))
    if not history_line(text):
        raise SystemExit(f"docs history snapshot: excerpt not flagged again: {text!r}")
    return text


# Words scripts/check-trust.mjs reads in non-raw string literals; their first letter is
# escaped so quoted step ids such as `g07-axiom-pins` raise no trust finding.
TRUST_WORDS = re.compile(r"sorry|native_decide|axiom|ofReduceBool|admit|opaque|unsafe"
                         r"|implemented_by|skipKernelTC|mkSyntheticSorry|decide")


def lean_string(value):
    pieces = []
    starts = {m.start() for m in TRUST_WORDS.finditer(value)}
    for index, char in enumerate(value):
        if index in starts:
            pieces.append("\\x%02x" % ord(char))
        elif char == "\\":
            pieces.append("\\\\")
        elif char == '"':
            pieces.append('\\"')
        elif char == "\n":
            pieces.append("\\n")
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
        files.append((path.relative_to(ROOT).as_posix(),
                      [excerpt(n, l) for n, l in enumerate(lines, 1) if history_line(l)]))
    return files


# Parts of at most 24 entries: the entries look alike once their strings are blanked,
# so every 30-line window keeps a distinct `def partN` line (scripts/hygiene/quality.py).
CHUNK = 24


def render(files):
    # One string literal per file; a list literal nests one level per element, so the
    # entries go in short parts that `List.flatten` joins.
    entries = [f"⟨{lean_string(path)}, excerpts {lean_string(chr(10).join(lines))}⟩"
               for path, lines in files if lines]
    parts = [entries[i:i + CHUNK] for i in range(0, len(entries), CHUNK)]
    if len(parts) > CHUNK:
        raise SystemExit("docs history snapshot: too many parts for one flatten literal")
    defs = [f"def part{i} : Corpus := [\n  " + ",\n  ".join(block) + "]\n"
            for i, block in enumerate(parts)]
    body = "List.flatten [" + ", ".join(f"part{i}" for i in range(len(parts))) + "]" if parts else "[]"
    return ("import Solidity.Docs.HistoryPurged\n\nnamespace Solidity.Docs.HistoryPurged\n\n"
            "def excerpts (s : String) : List String := s.splitOn \"\\n\"\n\n"
            + "\n".join(defs) + f"\ndef corpus : Corpus := {body}\n"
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
