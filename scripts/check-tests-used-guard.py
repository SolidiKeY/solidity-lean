#!/usr/bin/env python3
"""Guard the tests census at the checked-out commit; never prune or run tests.

Usage (from any directory in the repository):
  python3 scripts/check-tests-used-guard.py [--base REV]
  python3 scripts/check-tests-used-guard.py --self-test

Rebuilds the census by running scripts/check-tests-used.py --ref HEAD --write in
the checkout with this interpreter and reads the written inventory (--check needs
a committed inventory measured at the same commit, so it cannot serve here). The
committed scripts/tests-inventory.json is restored afterwards, byte for byte.

Exits 1, listing at most 40 paths, when
  (a) any record has class evidence or orphan, or
  (b) with --base, a census-universe path (tests/, scripts/h55/, scripts/h62/)
      added between the merge base of REV and HEAD has a class other than keep
      or regenerable (null included).
Other null-class paths and analysis_gaps are warnings with their count and do
not fail: a drifted audited pin turns reviewed routes off until the next
re-audit. Exits 2 when the census itself cannot be rebuilt (for example an
interpreter it refuses); its message is printed.
"""
from __future__ import annotations

import argparse
import collections
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
CENSUS = 'scripts/check-tests-used.py'
OUTPUT = 'scripts/tests-inventory.json'
UNIVERSE = ('tests/', 'scripts/h55/', 'scripts/h62/')
PASSING = ('keep', 'regenerable')
FORBIDDEN = ('evidence', 'orphan')
LIMIT = 40
# Files the census loads unconditionally beside itself (self-test copies them).
CENSUS_FILES = ('check-tests-used.py', 'check-tests-used-ci.py', 'check-tests-used-lake.py')


class CensusError(Exception):
    pass


def git(root, *args):
    p = subprocess.run(['git', '-C', str(root), *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode:
        raise CensusError(f'git {args[0]}: {p.stderr.decode(errors="replace").strip()}')
    return p.stdout.decode('utf-8', 'surrogateescape')


def rebuild(root):
    """Run the census --write at HEAD and return the inventory; restore the file."""
    head = git(root, 'rev-parse', '--verify', 'HEAD^{commit}').strip()
    target = Path(root) / OUTPUT
    original = target.read_bytes() if target.exists() else None
    try:
        if original is not None: target.unlink()
        p = subprocess.run([sys.executable, '-B', CENSUS, '--ref', 'HEAD', '--write'], cwd=root,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if not target.exists():
            raise CensusError(f'census exited {p.returncode} without writing {OUTPUT}: '
                              + (p.stderr.strip() or p.stdout.strip()))
        data = json.loads(target.read_bytes())
    finally:
        if original is None: target.unlink(missing_ok=True)
        else: target.write_bytes(original)
    if data.get('measured_revision') != head or not isinstance(data.get('records'), list):
        raise CensusError('written inventory is not a measurement of HEAD ' + head)
    return head, data


def added_paths(root, base):
    merge = git(root, 'merge-base', base, 'HEAD').strip()
    out = git(root, 'diff', '--name-only', '--no-renames', '--diff-filter=A', '-z', merge, 'HEAD', '--', *UNIVERSE)
    return merge, sorted(p for p in out.split('\0') if p)


def show(title, items, stream):
    print(f'{title}: {len(items)}', file=stream)
    for item in items[:LIMIT]: print('  ' + item, file=stream)
    if len(items) > LIMIT: print(f'  ... and {len(items) - LIMIT} more', file=stream)


def area(path):
    return next((u.rstrip('/') for u in UNIVERSE if path.startswith(u)), path.split('/', 1)[0])


def guard(root, base=None, out=sys.stdout, err=sys.stderr):
    """Return 0 (pass), 1 (guard failure) or 2 (census could not be rebuilt)."""
    try:
        head, data = rebuild(root)
        merge, added = added_paths(root, base) if base is not None else (None, [])
    except (CensusError, OSError, ValueError) as e:
        print('tests-census-guard: ' + str(e), file=err)
        return 2
    rows = {r['path']: r.get('class') for r in data['records']}
    counts = collections.defaultdict(collections.Counter)
    for p, c in rows.items(): counts[area(p)][c or 'null'] += 1
    print(f'census at {head}: ' + json.dumps({a: dict(sorted(c.items())) for a, c in sorted(counts.items())},
                                               sort_keys=True), file=out)
    added_set = set(added)
    failing = sorted(f'{p} [{rows.get(p) or "null"}' + (', added]' if p in added_set else ']')
                     for p in set(added) | set(rows)
                     if rows.get(p) in FORBIDDEN or (p in added_set and rows.get(p) not in PASSING))
    nulls = sorted(p for p, c in rows.items() if c is None and p not in added_set)
    gaps = [str(g) for g in data.get('analysis_gaps') or []]
    if nulls: show('warning: unresolved (null-class) paths, not failing', nulls, err)
    if gaps: show('warning: analysis gaps, not failing', gaps, err)
    if failing:
        show('FAIL: evidence or orphan records' + (f', or paths added since {merge} that are not keep or regenerable'
                                                   if base is not None else ''), failing, err)
        return 1
    print('tests-census-guard: pass', file=out)
    return 0


def self_test():
    import io
    here = Path(__file__).resolve().parent
    receipt = {'command': ['archived-runner'], 'exit': 7, 'elapsed_seconds': 0.25,
               'resource_stop': False, 'peak_group_rss_bytes': 1024}
    listing = io.StringIO()
    show('cap', [f'p{i}' for i in range(LIMIT + 5)], listing)
    if listing.getvalue().count('\n') != LIMIT + 2 or '... and 5 more' not in listing.getvalue():
        raise AssertionError('listing is not capped at 40 paths')
    with tempfile.TemporaryDirectory(prefix='tests-census-guard-') as directory:
        root = Path(directory)
        def run(*args): git(root, *args)
        def write(path, text):
            (root / path).parent.mkdir(parents=True, exist_ok=True); (root / path).write_text(text)
        def commit(message):
            run('add', '-A'); run('-c', 'user.name=guard', '-c', 'user.email=guard@invalid',
                                  'commit', '-q', '--no-gpg-sign', '-m', message)
            return git(root, 'rev-parse', 'HEAD').strip()
        def check(expect, base=None, need=(), absent=()):
            out, err = io.StringIO(), io.StringIO()
            status = guard(root, base, out, err)
            text = out.getvalue() + err.getvalue()
            if status != expect or any(s not in text for s in need) or any(s in text for s in absent):
                raise AssertionError(f'guard(base={base}) = {status}, expected {expect}:\n{text}')
            if git(root, 'status', '--porcelain'): raise AssertionError('guard left the checkout dirty')
        run('init', '-q', '-b', 'main')
        (root / 'scripts').mkdir()
        for name in CENSUS_FILES: shutil.copy(here / name, root / 'scripts' / name)
        write('.github/workflows/ci.yml', 'jobs:\n  t:\n    steps:\n      - run: python3 tests/run.py\n')
        write('tests/run.py', 'print("ok")\n')
        write(OUTPUT, '{}\n')  # stands for a committed inventory; must survive untouched
        clean = commit('clean')
        check(0, need=('pass', '"tests": {"keep": 1}'), absent=('warning', 'FAIL'))
        check(0, base=clean, need=('pass',))
        write('tests/legacy.txt', 'unreferenced\n')
        old = commit('pre-existing unreferenced file')
        check(0, base=old, need=('warning: unresolved (null-class) paths, not failing: 1', 'tests/legacy.txt'),
              absent=('FAIL',))
        write('tests/new.txt', 'unreferenced\n')
        commit('added unreferenced file')
        check(1, base=old, need=('FAIL: evidence or orphan records, or paths added since', 'tests/new.txt [null, added]'))
        check(0, need=('warning', 'tests/new.txt'), absent=('FAIL',))  # without --base it only warns
        run('reset', '-q', '--hard', old)
        write('tests/receipt.json', json.dumps(receipt) + '\n')
        commit('added receipt')
        check(1, need=('FAIL: evidence or orphan records: 1', 'tests/receipt.json [evidence]'))
        check(1, base=old, need=('records, or paths added since', 'tests/receipt.json [evidence, added]'))
        run('reset', '-q', '--hard', clean)
        (root / 'scripts' / CENSUS_FILES[0]).write_text('import sys\nsys.exit("refused")\n')
        commit('broken census')
        check(2, need=('without writing', 'refused'))
    print('tests-census-guard self-test: pass')
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--base', metavar='REV', help='also fail on universe paths added since merge-base(REV, HEAD) '
                                                      'unless they are keep or regenerable')
    parser.add_argument('--self-test', action='store_true', help='check the guard on a throwaway repository')
    args = parser.parse_args()
    if args.self_test:
        if args.base is not None: parser.error('--self-test takes no --base')
        return self_test()
    try: root = git(Path.cwd(), 'rev-parse', '--show-toplevel').strip()
    except CensusError as e:
        print('tests-census-guard: ' + str(e), file=sys.stderr); return 2
    return guard(root, args.base)


if __name__ == '__main__':
    sys.exit(main())
