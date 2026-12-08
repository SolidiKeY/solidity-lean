# Retained CPython 3.12.14 Decimal replay

See [pre-gate provisioning](cpython-3.12.14-pre-gate.md#retained-r1207-decimal-and-lord-howe-selections)
for the preserved predecessor results and parent obligations.

This recipe selects only the existing
`test.test_decimal.CFormatTest.test_wide_char_separator_decimal_point` and
`test.test_decimal.PyFormatTest.test_wide_char_separator_decimal_point` methods. Repetition verifies the handoff, adds no coverage, and does not discharge
H7503/H7505, parent full-suite/optional-module obligations, workflow equivalence,
actual-host rollout, integration or final acceptance. All recorded timezone
failures, optimization-gated GDB skips, unknown-frame skips and CONNECT failures
remain unchanged. H4692 standard limits apply; no separate unoptimized build,
proxy bypass, mismatched symbols, system installation or host rollout is allowed.

Use a trusted host Python 3 for orchestration, Linux `/proc`, `flock`-compatible
locks, and the retained optimized installation. Supply absolute paths for its
`bin/python3.12`, the retained compiled locale tree and its original
`compiled-final-manifest.json`, plus the original Decimal `preservation.json`.
The latter binds 1,801 installed source files, including the normal runner and
test inputs; these are checked before and after execution. The locale manifest digest binds all 1,248 files;
`ps_AF` must provide U+066B and U+066C. Retrieve these verified inputs through
the operator's private archival channel; do not regenerate a manifest from new
inputs and call it historical evidence. The executable hash binds the optimized
build; a version string alone is insufficient. Verify the retained source,
installed library and extension preservation manifests before and after the
run, using their original trusted digests and relocated roots; missing manifests
are UNVERIFIABLE, never reconstructed historical evidence.

Save the following as `supervise.py` in a fresh task-owned tools directory.
It is the exact retained Decimal supervisor recovered from the predecessor
archive, with no changed guard, deadline, grace, admission or cleanup behavior.
It refuses existing receipts/logs, disables core dumps, admits at 12 GiB free
memory and disk, polls memory every 0.5 seconds, and owns a new process session.
Normal leader exit also triggers cleanup of remaining original-group members;
SIGINT gets 30 seconds, then SIGKILL, followed by a five-second leader reap.
Exceptions are recorded. These sampled guards are not hard 16 GiB enforcement.
An uncatchable supervisor kill cannot run its cleanup. Keep the supervisor alive
until its final receipt; do not detach it or terminate it to reclaim a VM. On Ctrl-C, wait for the
cleanup receipt; do not interrupt a second time.

```python
import json,os,signal,subprocess,sys,time,resource,shutil
from pathlib import Path
root=Path(__file__).parent
name,cwd,deadline,*cmd=sys.argv[1:]; deadline=float(deadline)
out=root/'evidence'/name; logpath=out.with_suffix('.log'); receipt=out.with_suffix('.json')
for f in (logpath,receipt):
 if f.exists() or f.is_symlink(): raise SystemExit('refuse existing evidence '+str(f))
def available():
 return int(next(l.split()[1] for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:')))*1024
def members(pgid):
 found=[]
 for statfile in Path('/proc').glob('[0-9]*/stat'):
  try:
   data=statfile.read_text(); rest=data[data.rfind(')')+2:].split()
   if int(rest[2])==pgid and rest[0]!='Z':found.append(int(statfile.parent.name))
  except (FileNotFoundError,ProcessLookupError):pass
 return found
def send(pgid,sig):
 try:os.killpg(pgid,sig)
 except ProcessLookupError:pass
minimum=available(); threshold=12*1024**3
if minimum<threshold or shutil.disk_usage(root).free<threshold: raise SystemExit('resource admission refused')
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
start=time.monotonic(); reason=None; p=None; error=None; survivors=[]; cleanup=False
with receipt.open('x') as record, logpath.open('x') as log:
 try:
  p=subprocess.Popen(cmd,cwd=cwd,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
  while p.poll() is None:
   m=available(); minimum=min(minimum,m)
   if m<threshold or time.monotonic()-start>deadline:
    reason='memory' if m<threshold else 'deadline';break
   time.sleep(.5)
 except BaseException as exc:
  error=repr(exc); reason='supervisor_exception'
 finally:
  if p is not None:
   if members(p.pid):
    cleanup=True; send(p.pid,signal.SIGINT); grace=time.monotonic()+30
    while members(p.pid) and time.monotonic()<grace:
     p.poll(); time.sleep(.2)
    if members(p.pid):send(p.pid,signal.SIGKILL)
   try:p.wait(timeout=5)
   except subprocess.TimeoutExpired:reason=reason or 'leader_cleanup_failed'
   survivors=members(p.pid)
   if survivors:reason=reason or 'group_cleanup_failed'
  result={'command':cmd,'cwd':cwd,'exit':None if p is None else p.returncode,'seconds':time.monotonic()-start,'minimum_available_bytes':minimum,'stop_reason':reason,'exception':error,'pid':None if p is None else p.pid,'deadline_seconds':deadline,'cleanup_signalled':cleanup,'live_group_survivors':survivors}
  json.dump(result,record,indent=2);record.write('\n');record.flush();print(json.dumps(result),flush=True)
sys.exit(1 if reason else result['exit'])
```

Save this companion as `replay.py` alongside it. The candidate digest is checked
before executing it or any test; then locale bytes, version, both Decimal module
identities and locale values are checked. The extra prerequisite probe is
supervised separately; the regression flags, assertions, selection, resource
policy and 1,800-second outer deadline are unchanged. The retained wrapper
inherited its environment and added only `LOCPATH` and `TMPDIR`; this recipe
does the same, with `-E` on the candidate and child-local additions. Record the
non-secret inherited environment privately; do not replace it with an invented
historical environment. No `-u` resource option is added.

```python
import fcntl, hashlib, json, os, shutil, subprocess, sys
from pathlib import Path

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

py, locales, manifest, output, temporary, lock, preservation = map(Path, sys.argv[1:])
require(all(p.is_absolute() for p in (py, locales, manifest, output, temporary, lock, preservation)),
        'all inputs must be absolute paths')
# Before executing the candidate, probing locales, or creating output:
require(py.is_file() and sha(py) ==
        'b963c71b2f62e08baded1fedd615db24e41061a8f8f3d57841ea4e731431d3da',
        'incorrect retained interpreter identity; no tests executed')
require(not output.exists() and not output.is_symlink(), 'refuse existing output')
require(not temporary.exists() and not temporary.is_symlink(), 'refuse existing tempdir')
# Resolve aliases before testing separation; leave the candidate hash pinned.
py, locales, manifest, output, temporary, lock, preservation = (
    p.resolve() for p in (py, locales, manifest, output, temporary, lock, preservation))
require(sha(manifest) ==
        '8d3fa611dacbb6ffaf1f5c48315d3a8aec35ef3d367657a9715e652aa89b36f4',
        'incorrect retained locale manifest')
rows = json.loads(manifest.read_text())
require(len(rows) == 1248, 'expected 1248 retained locale files')
for rel, digest in rows.items():
    part = Path(rel)
    require(not part.is_absolute() and '..' not in part.parts, 'unsafe locale member')
    require(sha(locales / part) == digest, 'locale identity mismatch: ' + rel)
require(sha(preservation) ==
        'ee63bb70b4bf6e4b19390a07e113671d802cb105b4f3e6736bc82d3d003405b0',
        'incorrect retained preservation receipt')
installed = json.loads(preservation.read_text())['installed_source_sha256']
require(len(installed) == 1801, 'expected 1801 installed source files')
def verify_inputs():
    require(sha(py) == 'b963c71b2f62e08baded1fedd615db24e41061a8f8f3d57841ea4e731431d3da',
            'interpreter changed')
    for rel, digest in installed.items():
        part = Path(rel)
        require(not part.is_absolute() and '..' not in part.parts, 'unsafe source member')
        require(sha(py.parent.parent / 'lib/python3.12' / part) == digest,
                'installed source mismatch: ' + rel)
    for rel, digest in rows.items():
        require(sha(locales / rel) == digest, 'locale changed: ' + rel)
verify_inputs()
require(not output.exists() and not output.is_symlink(), 'refuse existing output')
require(not temporary.exists() and not temporary.is_symlink(), 'refuse existing tempdir')
require(output != temporary and output not in temporary.parents and
        temporary not in output.parents, 'output and tempdir must be disjoint')
require(not any(p == q or p in q.parents or q in p.parents
                for p in (output, temporary)
                for q in (py.parent.parent, locales, manifest, preservation, Path(__file__).resolve().parent)),
        'scratch must be disjoint from retained inputs')
# The operator must also ensure no other heavy check runs on this VM.
with lock.open('a') as held:
    fcntl.flock(held, fcntl.LOCK_EX | fcntl.LOCK_NB)
    output.mkdir(mode=0o700)
    (output / 'evidence').mkdir()
    temporary.mkdir(mode=0o700)
    shutil.copyfile(Path(__file__).with_name('supervise.py'), output / 'supervise.py')
    env = dict(os.environ, LOCPATH=str(locales) + ':/usr/lib/locale', TMPDIR=str(temporary))
    # Preserve inherited non-Python environment, as in the retained wrapper.
    # The regression runner retains -E; do not enable optional resources.
    probe = r'''
import hashlib,json,locale,platform,sys,_decimal,_pydecimal
from pathlib import Path
assert platform.python_implementation() == 'CPython'
assert sys.version_info[:3] == (3,12,14)
assert sys.version == '3.12.14 (main, Dec  7 2026, 05:58:13) [GCC 14.2.0]'
expected = [('native',_decimal,'5287a048f3812aa11142b1370e60623160b12e8541976a07d72a8114267202e8'),
            ('python',_pydecimal,'87a3372df4c4269adcdac5725e04675d306abcfa8d65e8dda59c1846e3d202ac')]
for label, module, digest in expected:
    assert hashlib.sha256(Path(module.__file__).read_bytes()).hexdigest() == digest, label
old = locale.setlocale(locale.LC_ALL)
try:
    locale.setlocale(locale.LC_ALL,'ps_AF')
    c = locale.localeconv()
    assert c['decimal_point'] == '\u066b' and c['thousands_sep'] == '\u066c'
finally:
    locale.setlocale(locale.LC_ALL,old)
print(json.dumps({'version':sys.version,'executable':sys.executable,'prefix':sys.prefix,
                  'modules':{label:module.__file__ for label,module,_ in expected},
                  'decimal_point':c['decimal_point'],'thousands_sep':c['thousands_sep']}))
'''
    def supervised(arguments):
        # Unlike subprocess.run's exception cleanup, never kill the supervisor
        # while it is cleaning its separately owned regression process group.
        child = subprocess.Popen(arguments, env=env)
        while True:
            try:
                code = child.wait()
                break
            except KeyboardInterrupt:
                print('Waiting for supervisor cleanup; do not interrupt again.', file=sys.stderr)
        if code:
            raise subprocess.CalledProcessError(code, arguments)

    # Run the prerequisite probe under the same retained supervisor too.
    supervise = [sys.executable, '-I', str(output / 'supervise.py')]
    try:
        supervised(supervise + ['prerequisite', str(output), '1800', str(py), '-E', '-c', probe])
        selectors = output / 'evidence/decimal.selectors'
        selectors.write_text(''.join('test.test_decimal.' + c +
            '.test_wide_char_separator_decimal_point\n' for c in ('CFormatTest','PyFormatTest')))
        command = [str(py), '-E', '-Wd', '-m', 'test', '-j1', '-v', '--timeout=1200',
                   '--randseed=4189813857', '--tempdir=' + str(temporary),
                   '--junit-xml=' + str(output / 'evidence/decimal.xml'),
                   '--matchfile=' + str(selectors), 'test_decimal']
        (output / 'evidence/command.json').write_text(json.dumps({
            'argv':command,'cwd':str(output),
            'environment_additions':{k:env[k] for k in ('LOCPATH','TMPDIR')}}, indent=2)+'\n')
        supervised(supervise + ['decimal-run', str(output), '1800'] + command)
    finally:
        verify_inputs()
        # Never recursively delete an unexpected temporary tree.
        if temporary.exists() and not any(temporary.iterdir()):
            temporary.rmdir()
```

In one fresh shell, set these operator-supplied parameters (none names a shared
factory output). The parent directories must already be owned by this task;
choose a short temporary pathname. Do not use retained receipt directories.
Acquire the repository's existing writer lock, as the script does, and confirm
no concurrent heavy check, including checks outside that lock, before launch.
Do not change parent resource limits or enable swap. The lock parent must exist.

```sh
set -eu
: "${TOOLS:?fresh task-owned tools directory containing the two scripts}"
: "${PY:?retained optimized installation bin/python3.12}"
: "${LOCALES:?retained compiled locale tree}"
: "${MANIFEST:?original compiled-final-manifest.json}"
: "${OUT:?fresh task-owned output path}"
: "${TEMP:?fresh short task-owned temporary path}"
: "${WRITER_LOCK:?repository writer lock path}"
: "${PRESERVATION:?original Decimal preservation.json}"
python3 -I "$TOOLS/replay.py" "$PY" "$LOCALES" "$MANIFEST" "$OUT" "$TEMP" "$WRITER_LOCK" "$PRESERVATION"
```

Retain the exact invocation, input identities, prerequisite log, command JSON,
verbose regression log, XML and both supervisor receipts privately. A zero
runner exit is not by itself two passes: inspect the two selected IDs and
report failures, errors, skips and environment changes verbatim. Check both
receipts for stop reasons, exceptions and live-group survivors. Separately scan
`/proc` for live processes owned by this task whose executable or argument paths
match its installation/output/temp roots, including descendants that escaped
the original group; verify PID start identities before signalling only owned
processes. Do not kill unrelated users' or factory processes. Any survivors or
uninspected escaped descendants leave cleanup unverified. Archive before cleanup.
The script removes only an empty owned temporary directory; otherwise inspect
and preserve it. After ownership, preservation and process checks, remove only
this run's output/tools and empty tempdir. Keep retained inputs and predecessor
receipts. Parent environment additions disappear with the children.

For the negative control use a real different executable and fresh output/temp
parameters; run the same command with `PY` replaced by that executable. Expect
`incorrect retained interpreter identity; no tests executed`, exit 1, with no
new output/temp directory, selectors, regression log or XML. Do not change the
pinned hash to make the control pass. This is a local recipe identity refusal,
not the authoritative workflow different-patch negative observation.

The positive recipe exercise is **UNVERIFIABLE** on a VM without the retained
installation, source/build tree and complete compiled locale tree. The recovered
Decimal bundle contains the original 1,248-row manifest but only 12 compiled
`ps_AF` files. In that case do not execute the selection with substitute inputs:
leave both method outcomes, the prerequisite module/locale probe, full-tree
identity/preservation checks and regression-owned process cleanup unexecuted.
A successful wrong-interpreter refusal proves only pre-execution identity
checking; it supplies no new Decimal passes or skips and does not replace the
historical two passes. Preserve missing-evidence gaps as nonblocking and report
them in the private handoff.

## Tested-handoff observations

The documented Python blocks compile, and the supervisor matches the recovered
retained bytes exactly. The identity-negative command is the same recipe call
with fresh owned negative-output/temp parameters and a different executable:

```sh
python3 -I "$TOOLS/replay.py" "$WRONG_PY" "$LOCALES" "$MANIFEST" \
  "$NEG_OUT" "$NEG_TEMP" "$WRITER_LOCK" "$PRESERVATION"
```

The separately inventoried refused candidate reported
`3.12.14 (main, Aug 25 2026, 14:00:49) [Clang 22.1.3 ]`, SHA-256
`fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7`.
The recipe returned exit 1 with
`incorrect retained interpreter identity; no tests executed`, before executing
that candidate, probing locale inputs or creating output/temp directories.
Neither negative directory existed afterward; no selectors, regression log,
XML or regression process was created. This same-version different-build
refusal is not the authoritative workflow different-patch negative observation.

The retained optimized interpreter, source/build tree and complete locale tree
were unavailable on this delivery VM. Both selected methods therefore remain
**UNEXECUTED**, with no new passes, failures, errors, skips or environment-change
observations. The positive prerequisite probe, 1,248-file locale validation,
4,577-file source preservation, 1,801-file installed-source preservation, both
original interpreter and thirteen-extension preservation, regression XML
accounting and post-regression process-ownership cleanup are **UNVERIFIABLE**
and unexecuted. The recovered locale manifest's digest and 1,248-row count were
verified; its Decimal archive bundle supplied only twelve compiled `ps_AF`
files. No historical input was reconstructed to fill the missing tree.

Only task-owned orchestration scratch was created; the identity-negative run
created no test output/temp tree or owned regression group needing cleanup.
Retain private commands, identities, reviews and receipts for audit; never
publish their private paths or raw evidence here. No new test coverage,
workflow equivalence, 16 GiB host enforcement or host rollout is established.
The earlier two Decimal passes and all parent failures, skips and gaps remain
unchanged. Missing historical evidence remains nonblocking and UNVERIFIABLE.
