#!/usr/bin/env python3
"""Tests census over routes v2: the frozen v1 routes without absent Lean modules.

Usage (from any directory in the repository, same options as check-tests-used.py):
  python3 scripts/tests-inventory.py --ref REV --write --entry-refs
  python3 scripts/tests-inventory.py --ref REV --check --entry-refs
  python3 scripts/tests-inventory.py --ref REV --routes

Routes v1 (check-tests-used-routes.json) stays unchanged: other catalogs pin its
digest. V2 is computed, not stored: v1 minus each read target that is a .lean
file absent from REV, in reads measured at another revision (the census gives
those no credit; reads measured at REV itself stay, so it still refuses them). --routes only reports what v2 drops, and fails if a
remaining entry still names an absent Lean module of Solidity/.
"""
import argparse
import importlib.util
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROUTES = HERE / 'check-tests-used-routes.json'
MODULE = re.compile(r'(?<![\w./-])Solidity/[\w./-]+\.lean(?![\w.-])')
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('tests_used_v1', HERE / 'check-tests-used.py')
v1 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v1)


def routes_v2(catalog, tree, ref):
    """CATALOG without read targets absent from TREE (Lean files, not measured at REF), and their number."""
    reads, dropped = [], 0
    for group in catalog['reads']:
        targets = [t for t in group['targets'] 
                   if t['path'] in tree or not t['path'].endswith('.lean') or group['input_revision'] == ref]
        dropped += len(group['targets']) - len(targets)
        if targets: reads.append({**group, 'targets': targets})
    result = {**catalog, 'reads': reads}
    absent = sorted(set(MODULE.findall(json.dumps(result))) - set(tree))
    if absent: raise ValueError('routes v2 still names absent Lean modules: ' + ', '.join(absent[:8]))
    return result, dropped


def main():
    build = v1.inventory
    def inventory(repo, catalog=None):
        return build(repo, routes_v2(json.loads(ROUTES.read_bytes()), repo.tree, repo.ref)[0] if catalog is None else catalog)
    if '--routes' not in sys.argv[1:]:
        v1.inventory = inventory
        return v1.main()
    parser = argparse.ArgumentParser(description='Report what routes v2 drops.')
    parser.add_argument('--routes', action='store_true')
    parser.add_argument('--ref', default='origin/master')
    args = parser.parse_args()
    try:
        ref = v1.git(Path.cwd(), 'rev-parse', '--verify', args.ref + '^{commit}').decode().strip()
        listed = v1.git(Path.cwd(), 'ls-tree', '-r', '-z', '--full-tree', '--name-only', ref)
        _, dropped = routes_v2(json.loads(ROUTES.read_bytes()), set(listed.decode('utf-8', 'surrogateescape').split('\0')), ref)
    except ValueError as error:
        print('tests-inventory: ' + str(error), file=sys.stderr); return 1
    print(f'routes v2: {dropped} read targets dropped (absent Lean files); no entry names an absent Lean module of Solidity/')
    return 0


if __name__ == '__main__':
    sys.exit(main())
