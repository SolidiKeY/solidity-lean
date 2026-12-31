#!/usr/bin/env python3
"""Compare the surface elaborator with production over every imported contract.

For each closed constant of type `Contract` in the built modules under
Solidity/{Examples,TestSuite,Corpus} and what they import, each function whose
body holds a loop, or a jump other than a final `return`, is elaborated both
ways (`compareContract`, Solidity/Examples/Semantics/Surface/ElabCompare.lean).
The report groups the verdicts; `--all` prints one line per function. Read-
only: the generated Lean file goes to a temporary directory. A module that
is not built, or imports one that is not, is left out and counted
(scripts/ci/restore-lake-artifacts.py).
Not covered: loops written directly in a `sol[C]{ ... }` block, whose raw
statements the environment does not keep, and loops in modifiers.

Exit 0 = no run differs (one-sided refusals and contracts that do not evaluate
are only reported), 1 = one does, 2 = Lean failed.
"""
import argparse, collections, functools, pathlib, re, subprocess, sys, tempfile

LEAN = '''{imports}
open Lean Elab Command Solidity in
run_cmd liftTermElabM do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n ci =>
    if ci.type.isConstOf ``Contract && !((privateToUserName? n).getD n).isInternal && !ci.isUnsafe then acc.push n else acc
  for (n, i) in (names.qsort Name.lt).zipIdx do
    if i % {shards} != {shard} then continue
    match env.evalConst Contract (← getOptions) n with
    | .error e => IO.println s!"!\\t{{n}}\\t\\tnot evaluated: {{e}}"
    | .ok C =>
      IO.println s!"!\\t{{n}}\\t\\tread"
      for (f, v) in Examples.SurfaceElab.compareContract C do
        IO.println s!"=\\t{{n}}\\t{{f}}\\t{{v.replace "\\n" " "}}"
'''

def run(root, modules, shards):
    """The output of each shard over the contracts of `modules`, and whether one failed."""
    imports = '\n'.join(f'import {m}' for m in [*modules, 'Solidity.Examples.Semantics.Surface.ElabCompare'])
    with tempfile.TemporaryDirectory() as tmp:
        jobs = []
        for shard in range(shards):
            file = pathlib.Path(tmp) / f'Shard{shard}.lean'
            file.write_text(LEAN.format(imports=imports, shards=shards, shard=shard))
            jobs.append(subprocess.Popen(['lake', 'env', 'lean', '--tstack=131072', str(file)], cwd=root,
                                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True))
        outs = [j.communicate()[0] for j in jobs]
    return outs, any(j.returncode for j in jobs)

def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('--all', action='store_true', help='print every function')
    ap.add_argument('--shards', type=int, default=3)
    ap.add_argument('--module', action='append', help='modules to read instead of the examples')
    args = ap.parse_args()
    root = pathlib.Path(__file__).resolve().parents[4]
    olean = root / '.lake/build/lib/lean'
    sources = [p.relative_to(root).with_suffix('') for d in ('Examples', 'TestSuite', 'Corpus')
               for p in sorted((root / 'Solidity' / d).rglob('*.lean'))]
    @functools.cache
    def closure(module):
        """The module and every Solidity module it imports; None if one of them is not built."""
        path = pathlib.Path(*module.split('.'))
        if not (olean / path).with_suffix('.olean').exists():
            return None
        parts = [closure(m) for m in re.findall(r'^import (Solidity\.\S+)', (root / path).with_suffix('.lean').read_text(), re.M)]
        return None if None in parts else frozenset({module}).union(*parts)
    built = [m for m in ('.'.join(p.parts) for p in sources) if closure(m)]
    print(f'example modules: {len(built)} of {len(sources)} built')
    modules = args.module or built
    modules = [m for m in modules if not m.endswith('.ElabCompare')]
    lines = {}
    while modules:
        # Modules that declare one name twice cannot be imported together: the one Lean
        # rejects, with its importers, waits for the next batch.
        later = []
        while True:
            outs, failed = run(root, modules, args.shards)
            clash = failed and re.search(r'import (\S+) failed, environment already contains', outs[0])
            moved = [m for m in modules if clash and clash[1] in (closure(m) or ())]
            if not moved or len(moved) == len(modules):
                break
            later += moved
            modules = [m for m in modules if m not in moved]
        if failed:
            print('\n'.join(o[-2000:] for o in outs), file=sys.stderr)
            return 2
        lines.update((l, l.split('\t', 3)) for o in outs for l in o.splitlines() if l[:2] in ('!\t', '=\t'))
        print(f'batch: {len(modules)} modules, {len(later)} left for clashing names')
        modules = later
    groups, seen = collections.defaultdict(list), collections.Counter()
    for kind, name, fn, verdict in lines.values():
        if kind == '!':
            seen['read' if verdict == 'read' else 'not evaluated'] += 1
            continue
        if args.all:
            print(f'{name}.{fn}: {verdict}')
        # a group is the verdict without its counts, or its first refusal words
        m = re.match(r'(?:runs agree|no run ends): (\d+) end, (\d+) halt', verdict)
        if m:
            key = ('runs agree, some end normally' if int(m[1]) else
                   'inconclusive: no run ends' if int(m[2]) else 'inconclusive: every run out of fuel')
        else:
            key = verdict if len(verdict) < 160 else verdict[:160] + '…'
        groups[key].append(f'{name}.{fn}')
    print(f'contracts: {dict(seen)}; functions compared: {sum(map(len, groups.values()))}')
    for key, fs in sorted(groups.items(), key=lambda g: -len(g[1])):
        print(f'{len(fs):5}  {key}  [{", ".join(fs[:2])}{", …" if len(fs) > 2 else ""}]')
    return 1 if any(k.startswith('RUNS DIFFER') for k in groups) else 0

if __name__ == '__main__':
    sys.exit(main())
