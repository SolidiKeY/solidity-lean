# CPython 3.12.14 pre-gate provisioning

This partial provisioning handoff prepares the H6660/H7113 prerequisite for
`x3b-tests-guard-rest`. Factory operators own application and verification on the
actual pre-gate host. Provisioning and patch-control observations below describe
the predecessor cloud rehearsal preserved at
`cd057e2363377976d39ea886042f0f40cbce0863`. The separately identified source-tree
regression rehearsal is from the continuation VM. **Workflow equivalence remains
unverified**, as required by H7503/H7505. Reusing these instructions requires
the original archive or a fresh verified upstream download; a pre-existing
interpreter that prints 3.12.14 does not establish source provenance.

## Official artifact and integrity

The [official release page](https://www.python.org/downloads/release/python-31214/)
identifies CPython 3.12.14 as a source-only security release dated August 12,
2026. The chosen artifact is
[Python-3.12.14.tar.xz](https://www.python.org/ftp/python/3.12.14/Python-3.12.14.tar.xz):
20,820,300 bytes, with upstream SHA-256
`5c8462af5790baf43a321a1559dbe0db06d1be4300fb85fb53c40060668e548a`.

Direct cloud access returned HTTP 403 (`CONNECT tunnel failed`). Under
H7543/H7547, the factory fetched and delivered the archive. Before extraction,
the predecessor lane independently ran local `sha256sum` on the delivered bytes, checked
the size, and checked a user-owned staging copy against the upstream digest.
Run the following blocks in the same fresh shell; `set -eu` stops before
extraction or installation if an integrity check or guard fails:

```sh
set -eu
archive=/workspace/scratch/cpython-31214-source/Python-3.12.14.tar.xz
printf '%s  %s\n' \
  5c8462af5790baf43a321a1559dbe0db06d1be4300fb85fb53c40060668e548a \
  "$archive" | sha256sum --check --strict
test "$(stat -c %s "$archive")" = 20820300
```

Both local checks matched; the staging check printed `OK`. This establishes
byte integrity against the recorded upstream HTTPS release metadata. It is not
independent signer verification. The linked
[Sigstore metadata](https://www.python.org/ftp/python/3.12.14/Python-3.12.14.tar.xz.sigstore)
and [GPG signature](https://www.python.org/ftp/python/3.12.14/Python-3.12.14.tar.xz.asc)
were not verified. Archive availability alone establishes neither an installed
runtime nor workflow or host acceptance.

## User-owned source installation

Assumed: use a serial source build without PGO because the cloud rehearsal
needs a bounded version/provisioning check, not a performance comparison.
The compiler was GCC 14.2.0; GNU Make was 4.4.1. No system Python, packages,
startup files, services, checker, gate implementation, or workflow was changed.
Use fresh owned paths: these guards intentionally refuse an existing prefix,
including a dangling symlink, or an existing extracted source directory.

After the integrity check above, these commands ran in the predecessor cloud VM:

```sh
work=/workspace/scratch/cpython-31214-source
prefix=/workspace/scratch/cpython-31214-rehearsal/source-3.12.14
test ! -e "$prefix"
test ! -L "$prefix"
test ! -e "$work/Python-3.12.14"
test ! -L "$work/Python-3.12.14"
tar -xf "$archive" -C "$work"
cd "$work/Python-3.12.14"
./configure --prefix="$prefix" --with-ensurepip=no
make -j1
make -j1 altinstall COMPILEALL_OPTS=-j1
```

`configure`, `make`, and `altinstall` each exited 0. `COMPILEALL_OPTS=-j1`
overrides the install recipe's default parallel bytecode compilation. The
installed interpreter reported `CPython 3.12.14`, executable
`$prefix/bin/python3.12`, and `sys.prefix` equal to the owned prefix. Its
standard-library path was `$prefix/lib/python3.12`. The build is from the
verified source bytes; binary reproducibility was not tested.

The broad import smoke check **failed** on `ModuleNotFoundError: _sqlite3`.
The build reported `_sqlite3` disabled and twelve optional modules missing:
`_bz2`, `_ctypes`, `_ctypes_test`, `_curses`, `_curses_panel`, `_dbm`, `_gdbm`,
`_lzma`, `_tkinter`, `_uuid`, `nis`, and `readline`. An independent per-module
probe confirmed their unavailability. This is not a full-featured Python or a
host-compatibility result. No system dependency installation was attempted.

Separate core imports passed: `ast`, `json`, `hashlib`, `ssl`, `venv`, `pathlib`,
`subprocess`, `tempfile`, `zlib`, and `sysconfig`. Creating a venv with the
installed source interpreter also passed. For reuse, the following ownership
guards have been added to refuse an existing destination before that command:

```sh
test ! -e /workspace/scratch/cpython-31214-rehearsal/source-venv
test ! -L /workspace/scratch/cpython-31214-rehearsal/source-venv
"$prefix/bin/python3.12" -I -m venv --copies --without-pip \
  /workspace/scratch/cpython-31214-rehearsal/source-venv
```

Its interpreter reported 3.12.14 and `sys.base_prefix` equal to the source
installation prefix. This venv shares that installed standard library; it is
not a second independent source installation. That predecessor did not run
the CPython regression suite; the distinct continuation run is described below.

## Continuation source-tree regression rehearsal

The pre-existing cloud interpreter was unsuitable for this source rehearsal:
it reported 3.12.14 built with Clang 22.1.3, but `test` resolved to an unrelated
`site-packages/test/__init__.py` and `python3 -I -m test --help` exited 1 for
missing `test.__main__`. A version string and an importable `test` package do
not establish source provenance or an applicable regression installation.

Under H7543/H7759, the factory delivered the original archive to the documented
staging path. Independent local size and SHA-256 checks matched the values
above before extraction. Using the same fresh-path guards, configure command,
and `make -j1` command above, the continuation built a new source-tree
interpreter; it did not repeat `altinstall` into the configured prefix.
Configuration took 24.145 seconds and compilation 220.227 seconds, both exit 0.
An initial timing-wrapper attempt exited 127 because `/usr/bin/time` was absent,
before configure ran; Bash's built-in `time` measured the successful commands.
No system dependency installation was performed.

The tested executable was
`/workspace/scratch/cpython-31214-source/Python-3.12.14/python`, reporting
`3.12.14 (main, Dec 6 2026, 08:37:08) [GCC 14.2.0]`, SHA-256
`a75f59e16eb3f3817185ee0681ddea4c88935cc0f487bc434ea5a7080d39ebe6`.
Its configure arguments were
`--prefix=/workspace/scratch/cpython-31214-rehearsal/source-3.12.14 --with-ensurepip=no`.
All 4,577 archive regular files matched the extracted source before and after
testing. The executable hash also remained unchanged through investigation.
These checks establish this rehearsal's source/build identity, not independent
signer verification, reproducible binaries, or equivalence to the host build.

### Normal runner and observed results

From the build tree, the normal runner discovered 492 groups. The following
command ran with no test-name filters, exclusions, fail-fast, or automatic
failure reruns. The temporary directory was freshly created after refusing an
existing path or symlink; logs and XML were retained outside the public branch.
For reuse, choose fresh owned output paths so earlier evidence is not overwritten.

```sh
cd /workspace/scratch/cpython-31214-source/Python-3.12.14
./python -E -m test --list-tests
ulimit -c 0
timeout --signal=INT --kill-after=30s 3600s \
  ./python -E -Wd -m test -j1 -v -u all --timeout=1200 \
  --tempdir=/workspace/scratch/cpython-31214-r1206-2/test-tmp \
  --junit-xml=/workspace/scratch/cpython-31214-r1206-2/rehearsal-evidence/regression.xml
```

The runner selected random seed `4189813857`. It exited **2 (FAILURE)** after
1,508.542 measured seconds (runner display: 25 minutes 8 seconds):

| Group outcome | Count |
| --- | ---: |
| Passed according to the runner | 449 |
| Failed | 6 |
| Skipped | 36 |
| Resource denied (`test_zipfile64`) | 1 |
| Timed out or interrupted | 0 |
| Discovered groups without an outcome | 0 |

The runner reported `run=491/492` test files: the resource-denied group was not
run. All 492 groups were accounted for, **not all covered successfully**. Its
case totals were 41,140 run, 11 failure records and 1,665 skips; XML summary
attributes additionally recorded 19 errors. A passed group can contain skipped
cases, including groups where every case was skipped.

The verbose log is necessary for complete accounting: XML child elements omit
four failed redirect subtests and 103 skip records (10 setup skips, 92 additional
skipped subtests, and one empty-reason skip). The verbose skip ledger contains
1,667 statuses: 1,665 parent-runner skips plus two nested `_test_eintr.py` skips.
Keep both the original verbose log and XML, rather than deriving coverage from
XML child counts alone. Their complete failure/skip inventories are in the
private handoff, not committed run artifacts.

Top-level compilation used `make -j1`, and the runner used one worker with no
independent heavy work alongside it. Upstream tests themselves exercise
concurrency: the freeze test's helper selects parallel `make` jobs for a
temporary auxiliary build. One regression worker does not make every internal
child operation serial. No systemd scope on the cloud VM (H232); the actual
host's 16 GiB/no-swap enforcement remains untested. Neither the per-group
20-minute timeout nor the one-hour outer bound fired.

### Failures and unchanged-interpreter investigation

| Failed group | Observed failure records/errors |
| --- | --- |
| `test_robotparser` | Three assertions failed in `test_basic`, `test_can_fetch`, and `test_read_404`; both tested HTTP endpoints returned 403 in follow-up probes. |
| `test_site` | `test_license_exists_at_url` errored on a CONNECT tunnel 403 for the Python license URL. |
| `test_urllib` | Two host-control/header-injection tests failed because the expected `InvalidURL` was not raised; the guarded comparison below demonstrates proxy-environment influence without replacing this failure. |
| `test_urllib2` | Four `test_redirect_encoding` subtests and `test_redirect_no_path` failed: mocked requests used absolute URLs where relative request targets were expected. |
| `test_urllib2net` | Eight errors from HTTP 403 responses. |
| `test_urllibnet` | Ten HTTP 403 errors and `test_getcode` failed with `403 != 404`. |

All six groups failed again with the same executable, assertions and resource
selection. The follow-up normal-runner invocation was:

```sh
./python -E -Wd -m test -j1 -v -u all --timeout=1200 \
  --randseed=4189813857 \
  --tempdir=/workspace/scratch/cpython-31214-r1206-2/test-tmp \
  --junit-xml=/workspace/scratch/cpython-31214-r1206-2/rehearsal-evidence/rerun.xml \
  test_robotparser test_site test_urllib test_urllib2 test_urllib2net test_urllibnet
```

This rerun had a 600-second outer SIGINT timeout with a 30-second kill grace;
it exited 2 after 38.039 seconds, with 303 cases, 11 failures, 19 errors and
15 skips. It does not replace the primary result. Same-interpreter probes with
the inherited network environment confirmed GET 403 for
`http://www.pythontest.net/elsewhere/robots.txt` and
`http://www.pythontest.net/i-robot.txt`, and CONNECT 403 for HEAD
`https://www.python.org/psf/license/`. These are observed response failures;
network restrictions were not bypassed or changed.

A focused comparison used four unchanged test methods: the two host-validation
methods from `test_urllib` and the two redirect methods from `test_urllib2`.
Fresh child processes differed only in retaining or clearing environment keys
ending in `_proxy` (case-insensitive). Additional guards rejected any DNS or
socket connection attempt before it could occur. The exact diagnostic script,
saved as a fresh task-owned `proxy-comparison.py`, was:

```python
import json, os, sys, unittest
from contextlib import ExitStack
from unittest import mock
mode=sys.argv[1]
assert mode in ('inherited','cleared')
if mode=='cleared':
    for name in list(os.environ):
        if name.lower().endswith('_proxy'):
            del os.environ[name]
targets=('socket.create_connection','socket.socket.connect','socket.socket.connect_ex','socket.getaddrinfo')
with ExitStack() as stack:
    guards={name:stack.enter_context(mock.patch(name,side_effect=AssertionError('unexpected network operation'))) for name in targets}
    suite=unittest.defaultTestLoader.loadTestsFromNames([
        'test.test_urllib.urlopen_HttpTests.test_url_host_with_control_char_rejected',
        'test.test_urllib.urlopen_HttpTests.test_url_host_with_newline_header_injection_rejected',
        'test.test_urllib2.HandlerTests.test_redirect_encoding',
        'test.test_urllib2.HandlerTests.test_redirect_no_path',
    ])
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    calls={name:guard.call_count for name,guard in guards.items()}
print(json.dumps({'mode':mode,'tests':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),'guard_calls':calls},sort_keys=True),flush=True)
sys.exit(0 if result.wasSuccessful() and not any(calls.values()) else 1)
```

The observed invocations used the same build-tree executable:

```sh
for variant in inherited cleared; do
  if ./python -E -Wd \
    /workspace/scratch/cpython-31214-r1206-2/guarded-diagnostic-evidence/proxy-comparison.py \
    "$variant"; then status=0; else status=$?; fi
  printf '%s exit=%s\n' "$variant" "$status"
done
```

The inherited variant exited 1 with seven failure records across four methods;
the cleared variant exited 0 with all four methods passing. Every network guard
had zero calls in both variants. This supports proxy-environment influence on
the local mocked/host-validation failures without allowing direct external
connections. Test sources and assertions were unchanged, and the extra guards
made unexpected networking an error. This diagnostic is **not** a passing rerun
of either complete group or the suite: all six primary groups remain failed in
the inherited environment. The earlier two fully mocked redirect methods also
passed independently with proxy variables cleared; neither diagnostic replaces
the normal-runner results or establishes workflow equivalence.

### Skipped and unavailable coverage

The 36 skipped groups and the resource-denied group were:

| Reason | Groups |
| --- | --- |
| Unavailable optional modules | `test_bz2`, `test_ctypes`, `test_curses`, `test_dbm_gnu`, `test_dbm_ndbm`, `test_idle`, `test_lzma`, `test_nis`, `test_readline`, `test_sqlite3`, `test_stable_abi_ctypes`, `test_tcl`, `test_tix`, `test_tkinter`, `test_ttk`, `test_ttk_textonly`, `test_turtle`, `test_zoneinfo` |
| GDB unavailable | `test.test_gdb.test_backtrace`, `test.test_gdb.test_cfunction`, `test.test_gdb.test_cfunction_full`, `test.test_gdb.test_misc`, `test.test_gdb.test_pretty_print` |
| Platform unavailable | `test.test_asyncio.test_windows_events`, `test.test_asyncio.test_windows_utils`, `test_devpoll`, `test_kqueue`, `test_launcher`, `test_msilib`, `test_startfile`, `test_winapi`, `test_winconsoleio`, `test_winreg`, `test_winsound`, `test_wmi` |
| No usable `/dev/tty` | `test_ioctl` |
| Extra-large-file resource denied | `test_zipfile64` |

Per-module probes confirmed all thirteen predecessor optional-module gaps remain.
`_sqlite3` is labeled disabled because SQLite metadata and `sqlite3.h` were
unavailable, not because the configure command deliberately excluded it.
Other configure failures involved libffi (`_ctypes`, `_ctypes_test`), bzip2/lzma
headers, curses/panel headers, DBM/GDBM/Berkeley DB headers, Tcl/Tk, UUID, readline,
and libnsl (`nis`). These describe inputs unavailable to configure, not proof
that every corresponding runtime library is absent from the machine.

`-u all` does not enable `tzdata` or `extralargefile`. No `-M` full-size big-memory
run was performed; ordinary big-memory dry-run cases do not establish that
coverage. Other case skips include platform, build-mode, locale, missing-module,
and flag-dependent cases (including `-E`). The failed groups, skipped cases,
resource-denied work and optional modules remain coverage obligations; the
complete successful regression-suite obligation is still open. No workflow
control, workflow equivalence, original tested handoff, host rollout or resource
enforcement obligation is discharged by this source-tree run.

Retain the source build for further investigation. After recording final
identity and results, verify no rehearsal process remains before removing only
this task's temporary directories. The build-tree executable had no live
processes at the post-test check. Preserve the delivered archive separately
before deleting its containing staging tree, and retain private logs/XML and
their checksums. The rollback rules below still apply; never remove the
pre-existing cloud interpreter or system libraries.

## Additional coverage of the frozen source-tree build (v1)

These separate runs use the same `a75f59e16eb3f3817185ee0681ddea4c88935cc0f487bc434ea5a7080d39ebe6`
executable and unchanged source/assertions as the preceding regression rehearsal.
They supplement, rather than replace, its six failed groups and original skip
accounting. The preceding statement about no `-M` run describes that primary
run; the following later selections exercise some full-size cases.

| Selection | Exit | Cases reported | Skipped | Elapsed seconds |
|---|---:|---:|---:|---:|
| `test_zipfile64`, explicitly enable `extralargefile` | 0 | 4 | 0 | 174.431 |
| `test_builtin`, omit interpreter `-E` | 0 | 130 | 3 | 1.229 |
| `test_bytes`, interpreter `-bb` | 0 | 292 | 5 | 2.252 |
| `test_bigmem`, `-M 2.5G` | 0 | 165 | 142 | 116.245 |
| `test_bigmem`, `-M 4G` | 0 | 165 | 79 | 599.082 |
| `test_ioctl`, `-j1` inside an owned PTY | 0 | 0 | whole group | 0.257 |
| `test_ioctl`, `--single-process` inside an owned PTY | 0 | 5 | 0 | 0.147 |

Case totals include skips and overlapping reruns; do not sum them as distinct
coverage. None of these runs timed out or was interrupted. The zero-case ioctl
run still could not open `/dev/tty`; only the single-process run exercised its
five cases. Omitting `-E` exercised four previously skipped `test_envar_*`
breakpoint cases; `-bb` exercised the previously skipped BytesWarning comparison.
The remaining skips retain their upstream conditions.

To reproduce, use a fresh owned output/temporary directory and the retained v1
source root. Disable core dumps, export `TMPDIR` to that directory, require at
least 12 GiB free disk before the large-file selection, and run sequentially:

```sh
cd /workspace/scratch/cpython-31214-source/Python-3.12.14
out=/workspace/scratch/cpython-31214-r1206-2/additional-coverage
# Prepare a fresh owned out/tmp; do not overwrite preserved evidence.
export TMPDIR="$out/tmp"
ulimit -c 0
timeout --signal=INT --kill-after=30s 1500s ./python -E -Wd -m test -j1 -v -u all,extralargefile --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$out/zip64.xml" test_zipfile64
timeout --signal=INT --kill-after=30s 1500s ./python -Wd -m test -j1 -v -u all --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$out/builtin.xml" test_builtin
timeout --signal=INT --kill-after=30s 1500s ./python -E -bb -m test -j1 -v -u all --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$out/bytes.xml" test_bytes
# Inside a newly allocated task-owned controlling PTY:
timeout --foreground --signal=INT --kill-after=30s 1500s ./python -E -Wd -m test --single-process -v -u all --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$out/ioctl-single.xml" test_ioctl
```

Each big-memory run used the normal argv below, replacing `BUDGET` with
`2.5G` and then `4G` and using distinct XML outputs. This is the command
captured by the supervisor, not a standalone reproduction command:

```sh
./python -E -Wd -m test -j1 -v -u all -M BUDGET --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$out/bigmem-BUDGET.xml" test_bigmem
```

A private supervisor started only that command in a new process session,
required `MemAvailable >= 12 GiB` before launch, sampled it every 0.5 seconds,
and would send SIGINT to its owned process group on lower availability or a
1,500-second deadline, followed by SIGKILL after 30 seconds if still running.
The retained supervisor invocations were:

```sh
python3 "$out/bigmem-watch.py" --min-available-gib 12 --deadline-seconds 1500
python3 "$out/bigmem-watch-4g.py" --min-available-gib 12 --deadline-seconds 1500
```

Retrieve those scripts from the private evidence handoff (or implement and
review an equivalent guard) before repeating this memory-intensive selection.
Neither stop condition fired. Minimum sampled available memory was
15,483,535,360 bytes for `2.5G` and 12,981,882,880 bytes for `4G`.
This polling guard is not a hard memory cap or continuous headroom guarantee;
`-M` selects tests by upstream memory estimates. No larger selection was run.
The 79 skips in the `4G` selection and other unexecuted high-memory cases remain
open, as do all unresolved optional modules and the successful full-suite
obligation. These selections establish no workflow or actual-host acceptance.

Retain logs, XML, command records, memory samples and checksums outside the
public branch. After verifying no owned rehearsal processes remain, remove only
this task's temporary files; preserve the frozen build and delivered archive
for the independently identified additive v2 rehearsal. No v1 file or statement
is replaced by that authorized separate build.

## Exact local resolution and actual-patch negative control

`altinstall` supplies `python3.12`. For this diagnostic only, a private alias
was added inside the new owned prefix; there are no global executable links:

```sh
test ! -e "$prefix/bin/python3"
test ! -L "$prefix/bin/python3"
ln -s python3.12 "$prefix/bin/python3"
rehearsal=/workspace/scratch/cpython-31214-rehearsal
uv python install 3.12.13 --install-dir "$rehearsal/managed" --no-bin --no-progress
```

The negative-control install exited 0. It is an actual 3.12.13 binary from
[Astral python-build-standalone](https://github.com/astral-sh/python-build-standalone),
not an official python.org binary installer or a claimed source build.
The same diagnostic, with the version assertion unchanged, ran under each PATH:

```sh
probe="import platform,sys; print(platform.python_implementation(),platform.python_version()); print(sys.executable); print(sys.prefix); assert platform.python_implementation() == 'CPython' and sys.version_info[:3] == (3,12,14), 'expected exact CPython 3.12.14'"
for patch in 14 13; do
  if [ "$patch" = 14 ]; then
    bin="$prefix/bin"
  else
    bin="$rehearsal/managed/cpython-3.12.13-linux-x86_64-gnu/bin"
  fi
  if PATH="$bin:/usr/bin:/bin" python3 -I -c "$probe"; then
    status=0
  else
    status=$?
  fi
  printf 'patch=%s exit=%s\n' "$patch" "$status"
  case "$patch:$status" in 14:0|13:1) ;; *) exit 1 ;; esac
done
```

The source-built positive printed `CPython 3.12.14` and its owned executable
and prefix, then exited 0. The actual 3.12.13 negative printed its different
version and owned prefix, raised `AssertionError: expected exact CPython
3.12.14`, and exited 1. This verifies exact local resolution by this diagnostic;
it is not evidence that the actual workflow rejects another patch release.
The shell records the expected failure safely even under `set -e`.

## Missing workflow evidence and host differences

H7543/H7547 confirm that H7503/H7505 are authoritative: command evidence is
unavailable to this lane; record the gap and leave workflow equivalence
**unverified**. The superseded H7234/H7501 command-publication attempt was not
replayed. No verbatim workflow command was reconstructed or claimed.

The exact missing evidence is the unchanged workflow command, its non-secret
interpreter-resolution environment/install-prefix/PATH contract, and observed
positive and actual different-patch behavior when running it. The diagnostic
above must not be presented as that command. Operators must establish that
contract before adapting a prefix or adding a user-owned command alias.

The predecessor cloud was Linux x86_64, about 18,007 MiB RAM, no swap. No systemd scope on
the cloud VM (H232); heavy work ran serially. The actual host's 16 GiB/no-swap
resource enforcement was not exercised. Compiler, libraries, optional modules,
ABI, service environment persistence, and required host PATH remain operator
verification obligations. No real host, private deployment data, or credentials
were used. These external checks confer no census, Lean proof, runtime-gate,
or real-host acceptance credit; no gate or refusal was weakened.

## Rollback

PATH changes in the diagnostic are command-local. The parent shell retains its
original resolution; check it with `command -v python3`. If an operator instead
exports PATH, save and restore its previous value, then run `hash -r` before
checking resolution. Stop only processes started for this rehearsal.

After inspecting ownership and contents, remove only this task's
`/workspace/scratch/cpython-31214-rehearsal/source-venv`, then
`/workspace/scratch/cpython-31214-rehearsal/source-3.12.14`, and the owned
`/workspace/scratch/cpython-31214-source` staging/build directory. The private
alias disappears with its prefix. Remove the task-owned managed control
prefixes only after checking that no other installation uses them; never
remove global uv storage or the pre-existing cloud interpreter. Retain the
factory-delivered original archive and evidence separately. No system packages,
services, shell startup files, or workflows need reverting. Actual-host
application and rollback remain the factory operator's responsibility.
