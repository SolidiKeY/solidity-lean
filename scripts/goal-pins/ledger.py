"""Check committed goal-pin manifests and every transition in a trusted Git range.

CLI: ledger.py --repo REPO --base BASE --head HEAD --ledger REPO_RELATIVE_JSON

JSON mirrors GoalPinsSpec.Manifest:
{"sourceRevision": "immutable decision revision", "records": [
  {"pin": {"goal": "Solidity.Goals.example", "digest": [32 byte integers],
           "decisionId": "H42"}, "recordId": "H42", "sourceDocument": "decisions"}]}
Only these keys are accepted. Each tree's manifest must match its pins exactly.
Source metadata is required and retained, but is NOT authenticated here. Downstream
CI must independently verify immutable human approval, recomputation and registry
coverage. Passing this script is neither goalPinsCorrect nor approval evidence.

The source parser accepts header imports of qualified ASCII modules or the bare
standard roots Init/Lean/Std, plain nested comments, top-level module doc comments
and the delivered #goal_pin
command (qualified ASCII goal names, decimal byte literals and fuel). Other Lean commands/literal forms fail
closed. Deletions bind
the removed triple; replacements bind the new triple. Merge deltas are checked
against every parent. All range trees are checked, including ledger-only edits.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path, PurePosixPath

from trailers import DECISION, PIN_PATH, TrailerError, commit_id, git, pin_changes


class LedgerError(ValueError):
    """Malformed input or disagreement; no acceptance can be established."""


# Deliberately bounded subset of Lean identifiers; unsupported syntax is rejected.
NAME = r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*"
NAT = r"[0-9]+"
# Lean Parser.whitespace rejects tabs/isolated CR; file input normalizes CRLF.
SOURCE_WHITESPACE = " \n"
PIN = re.compile(r'#goal_pin[ \n]+(' + NAME + r')[ \n]+"([^"\\]*)"[ \n]+gp_bytes[ \n]+'
                 r'(' + NAT + r'(?:[ \n]+' + NAT + r')*)[ \n]+end[ \n]+gp_fuel[ \n]+(' + NAT + r')')
IMPORT = re.compile(r"import[ ]+(" + NAME + r")[ ]*(?:\n|$)")
BARE_MODULES = frozenset(("Init", "Lean", "Std"))


@dataclass(frozen=True)
class Pin:
    goal: str
    digest: tuple[int, ...]
    decision: str


def make_pin(goal, digest, decision):
    if not isinstance(goal, str) or '.' not in goal or re.fullmatch(NAME, goal) is None:
        raise LedgerError("invalid or unsupported goal name")
    if not isinstance(digest, list) or len(digest) != 32 or any(
            type(n) is not int or not 0 <= n <= 255 for n in digest):
        raise LedgerError("digest must contain exactly 32 byte integers")
    if not isinstance(decision, str) or DECISION.fullmatch(decision) is None:
        raise LedgerError("decision must be a canonical H-number")
    return Pin(goal, tuple(digest), decision)


def block_end(source: str, start: int) -> int:
    """Find the end of a nested Lean block comment or documentation token."""
    end, depth = start + 2, 1
    while depth and end < len(source):
        if source.startswith('/-', end):
            depth += 1
            end += 2
        elif source.startswith('-/', end):
            depth -= 1
            end += 2
        else:
            end += 1
    if depth:
        raise LedgerError("unterminated block comment")
    return end


def uncomment(source: str) -> str:
    """Blank comments without treating comment markers inside strings as syntax."""
    out = list(source)
    i = 0
    while i < len(source):
        if source.startswith('--', i):
            end = source.find('\n', i)
            end = len(source) if end < 0 else end
        elif source.startswith('/-', i):
            end = block_end(source, i)
            # /-! and /-- are tokens, not whitespace. Retain them so a doc
            # command inserted inside a pin cannot disappear during parsing.
            if source.startswith(('/-!', '/--'), i):
                i = end
                continue
        elif source[i] == '"':
            i += 1
            while i < len(source) and source[i] != '"':
                i += 2 if source[i] == "\\" else 1
            if i == len(source):
                raise LedgerError("unterminated string")
            i += 1
            continue
        else:
            i += 1
            continue
        for j in range(i, end):
            if out[j] != '\n':
                out[j] = ' '
        i = end
    return ''.join(out)


def parse_pins(source: str) -> dict[str, Pin]:
    text = uncomment(source.replace("\r\n", "\n"))
    pins = {}
    header = True
    pos = 0
    while pos < len(text):
        if text[pos] in SOURCE_WHITESPACE:
            pos += 1
            continue
        if text.startswith('/-!', pos):
            header = False
            pos = block_end(text, pos)
            continue
        match = IMPORT.match(text, pos)
        if match:
            if not header:
                raise LedgerError("imports must precede pin and module-doc commands")
            module = match.group(1)
            if "." not in module and module not in BARE_MODULES:
                raise LedgerError("unsupported unqualified import module")
            pos = match.end()
            continue
        match = PIN.match(text, pos)
        if not match or (match.end() < len(text) and text[match.end()] not in SOURCE_WHITESPACE):
            raise LedgerError(f"malformed or unsupported pin source at offset {pos}")
        header = False
        goal, decision, numbers, _fuel = match.groups()
        pin = make_pin(goal, [int(n) for n in numbers.split()], decision)
        if goal in pins:
            raise LedgerError(f"duplicate pin: {goal}")
        pins[goal] = pin
        pos = match.end()
    return pins


def keys(value, expected):
    if not isinstance(value, dict) or set(value) != set(expected):
        raise LedgerError(f"expected exactly keys {expected}")


def nonempty(value):
    if not isinstance(value, str) or not value.strip():
        raise LedgerError("sourceRevision/sourceDocument must be nonempty strings")
    return value


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise LedgerError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def parse_manifest(source: str) -> tuple[str, dict[str, tuple[Pin, str]]]:
    try:
        data = json.loads(source, object_pairs_hook=unique_object)
    except (ValueError, RecursionError) as exc:
        raise LedgerError(f"malformed manifest: {exc}") from exc
    keys(data, ('sourceRevision', 'records'))
    revision = nonempty(data['sourceRevision'])
    if not isinstance(data['records'], list):
        raise LedgerError("records must be a list")
    records = {}
    for row in data['records']:
        keys(row, ('pin', 'recordId', 'sourceDocument'))
        raw = row['pin']
        keys(raw, ('goal', 'digest', 'decisionId'))
        pin = make_pin(raw['goal'], raw['digest'], raw['decisionId'])
        if row['recordId'] != pin.decision:
            raise LedgerError("recordId disagrees with pin decisionId")
        if pin.goal in records:
            raise LedgerError(f"duplicate manifest record: {pin.goal}")
        records[pin.goal] = (pin, nonempty(row['sourceDocument']))
    return revision, records


def read_file(repo: Path, commit: str, path: str) -> str | None:
    entries = git(repo, 'ls-tree', '-z', commit, '--', path).split(b'\0')
    entries = [e for e in entries if e]
    if not entries:
        return None
    if len(entries) != 1:
        raise LedgerError(f"ambiguous tree path: {path}")
    meta, name = entries[0].split(b'\t', 1)
    if name.decode() != path or meta.split()[:2] != [b'100644', b'blob']:
        raise LedgerError(f"expected regular non-executable file: {path}")
    return git(repo, 'cat-file', 'blob', meta.split()[2].decode()).decode('utf-8', 'strict')


def check(repo: Path, base: str, head: str, ledger: str) -> int:
    """Return number of checked pin-changing commits, or reject.

    Callers must supply trusted base/head references and the intended ledger path.
    No working-tree content or final-tree-only shortcut participates.
    """
    path = PurePosixPath(ledger)
    if not ledger or path.is_absolute() or '..' in path.parts or str(path) != ledger:
        raise LedgerError("ledger must be a canonical repository-relative path")
    if ledger == PIN_PATH:
        raise LedgerError("ledger and pin paths must differ")
    # The unchanged reader rejects shallow/grafted histories and disables replace
    # objects for all Git operations, including commit resolution and ancestry.
    # Freeze symbolic references once: trailer inspection and tree validation
    # must describe the same immutable range even if a branch moves mid-check.
    before, after = commit_id(repo, base), commit_id(repo, head)
    changes = pin_changes(repo, before, after)
    cache = {}
    validated = set()

    def snapshot(commit, validate=True):
        if commit not in cache:
            source = read_file(repo, commit, PIN_PATH)
            pins = parse_pins(source) if source is not None else {}
            cache[commit] = pins
        pins = cache[commit]
        if validate and commit not in validated:
            manifest = read_file(repo, commit, ledger)
            if manifest is None:
                if pins:
                    raise LedgerError(f"{commit}: missing ledger")
            else:
                _revision, records = parse_manifest(manifest)
                if {g: r[0] for g, r in records.items()} != pins:
                    raise LedgerError(f"{commit}: manifest disagrees with pins (missing, extra or mismatched record)")
            validated.add(commit)
        return pins

    # The trusted base and parents outside the range predate this CI obligation.
    # Parse their pins for deltas, but do not require retroactive publication.
    snapshot(before, validate=False)
    for commit in git(repo, 'rev-list', '--reverse', after, '--not', before).decode().splitlines():
        snapshot(commit)
    snapshot(after)
    for commit, decision in changes:
        current = snapshot(commit)
        parents = git(repo, 'show', '-s', '--format=%P', commit).decode().split()
        changed = set()
        for parent in parents or [None]:
            previous = snapshot(parent, validate=False) if parent else {}
            for goal in previous.keys() | current.keys():
                if previous.get(goal) != current.get(goal):
                    changed.add(current[goal] if goal in current else previous[goal])
        if any(pin.decision != decision for pin in changed):
            raise LedgerError(f"{commit}: Goal-Change {decision} does not bind every changed triple")
    return len(changes)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', required=True, type=Path)
    parser.add_argument('--base', required=True)
    parser.add_argument('--head', required=True)
    parser.add_argument('--ledger', required=True)
    args = parser.parse_args(argv)
    try:
        count = check(args.repo, args.base, args.head, args.ledger)
    except (LedgerError, TrailerError, UnicodeError, OSError, ValueError) as exc:
        print(f"goal-pin ledger rejected: {exc}", file=sys.stderr)
        return 1
    print(f"goal-pin ledger: checked {count} pin-changing commits; approval provenance remains external")
    return 0


if __name__ == '__main__':
    sys.exit(main())
