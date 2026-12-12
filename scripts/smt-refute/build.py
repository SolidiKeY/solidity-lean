#!/usr/bin/env python3
"""Build the optional SMT refuter executable without a shared Lake target.
Usage (under the writer lock): python3 scripts/smt-refute/build.py OUT_DIR
Prints the executable's path. Lean/Lake must be on PATH. The executable needs
`z3` on PATH (or `--z3 CMD`) at run time; without it every row stays as the
direct check reports it.
"""
import json, os, pathlib, shutil, subprocess, sys
root = pathlib.Path(__file__).resolve().parents[2]
if len(sys.argv) != 2:
    raise SystemExit(__doc__)
out = pathlib.Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, LEAN_NUM_THREADS='1')
lean = shutil.which('lean')
if not lean:
    raise SystemExit('lean must be on PATH')
bin_dir = pathlib.Path(lean).resolve().parent
lake, leanc = str(bin_dir / 'lake'), str(bin_dir / 'leanc')
def run(args):
    return subprocess.check_output(args, cwd=root, env=env, text=True)
driver = root / 'scripts/smt-refute/Driver.lean'
run([lake, '--quiet', 'build', 'Solidity.Tools.SmtRefute.Run'])
modules = sorted(json.loads(run([lake, '--quiet', 'setup-file', str(driver)]))['importArts'])
if 'Solidity.Tools.SmtRefute.Run' not in modules:
    raise SystemExit('missing refuter import closure')
objects = [json.loads(line) for line in
           run([lake, '--json', 'query', *[f'+{m}:o' for m in modules]]).splitlines() if line.strip()]
if len(objects) != len(modules) or any(not pathlib.Path(p).is_file() for p in objects):
    raise SystemExit('invalid object closure from Lake')
source_c = out / 'Driver.c'
run([lake, 'lean', str(driver), '--', '--tstack=131072', '-c', str(source_c)])
subprocess.run([leanc, '-O3', '-o', str(out / 'smtrefute'), str(source_c), *objects],
               cwd=root, env=env, check=True)
print(out / 'smtrefute')
