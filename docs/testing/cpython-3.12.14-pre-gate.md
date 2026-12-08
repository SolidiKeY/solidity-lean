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

## Additive optional-module build (v2)

R11 permits this separately identified build alongside frozen v1. V1's body,
source, executable and results remain intact. V2 is a source-tree rehearsal,
not an application to the real host or an assertion of workflow equivalence.
It uses the same factory-delivered archive and its recorded SHA256, with the
original Python signer-verification limitation unchanged.

The initial overlay contained development archives but omitted already-installed
runtime archives. Configure exited 0 in 27.436 seconds but lacked `_tkinter`
after static Tcl/Tk link errors; `make -j1` then exited 2 after 188.004 seconds
because static `libbz2.a` could not link into a shared module. Preserve this
attempt separately; it has no successful regression result. A fresh overlay
with matching shared-runtime archives and a fresh source extraction produced
v2: configure exit 0 in 28.080 seconds and `make -j1` exit 0 in 236.644 seconds.
No system package installation or source/assertion modification was performed.

V2's executable is
`/workspace/scratch/cpython-31214-r1206-2/optional-build-final/Python-3.12.14/python`,
reporting `3.12.14 (main, Dec 6 2026, 10:10:12) [GCC 14.2.0]`, SHA256
`6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`.
The build checked 111 modules: 31 built-in, 79 shared, one not applicable to
Linux, zero disabled, missing, or failed on import. All thirteen modules absent
from v1 import in v2. Import availability does not establish their test coverage.
The overlay supplements host libraries; this is not a hermetic build. Preserve
extension hashes and resolved-library identities as well as the executable hash.

### Reproducing the isolated build

Use fresh, task-owned staging and retain the original failed attempt. The private
handoff contains the exact APT configuration, pinned package list, archive size/
SHA256 manifest, source/build scripts and logs. APT's lists, cache, archives and
logs were redirected into owned staging; only the installed-package status and
Debian archive keyring were read from system paths. The configured mirror attempt
returned HTTP 403 (despite APT exit 0), so it supplied no usable metadata. The
already-permitted public Debian trixie, trixie-updates and trixie-security sources
were used with the Debian keyring, normal validity checks and
`/usr/bin/apt-get --error-on=any update` (exit 0). No network policy was changed.
An extra `gpgv` invocation was unavailable; independent `gpgv` verification is not
claimed. APT-authenticated dependency metadata is separate from Python source
signer verification.

With `APT_CONFIG` pointing to the retained task-owned `apt-public.conf`, the
complete final build archive selection is reproducible with:

```sh
# In a fresh owned archive directory; download/extract only, never apt install.
/usr/bin/apt-get download \
  libbz2-1.0=1.0.8-6 libbz2-dev=1.0.8-6 libdb-dev=5.3.4 \
  libdb5.3-dev=5.3.28+dfsg2-9 libdb5.3t64=5.3.28+dfsg2-9 libffi-dev=3.4.8-2 \
  libffi8=3.4.8-2 libfontconfig-dev=2.15.0-2.3 libfontconfig1-dev=2.15.0-2.3 \
  libfreetype-dev=2.13.3+dfsg-1+deb13u2 libfreetype6=2.13.3+dfsg-1+deb13u2 libgdbm-compat-dev=1.24-2 \
  libgdbm-compat4t64=1.24-2 libgdbm-dev=1.24-2 libgdbm6t64=1.24-2 \
  liblzma-dev=5.8.1-1+deb13u2 liblzma5=5.8.1-1+deb13u2 libncurses-dev=6.5+20250216-2 \
  libncurses6=6.5+20250216-2 libncursesw6=6.5+20250216-2 libnsl-dev=1.3.0-3+b3 \
  libnsl2=1.3.0-3+b3 libpng-dev=1.6.48-1+deb13u6 libpng16-16t64=1.6.48-1+deb13u6 \
  libreadline-dev=8.2-6 libreadline8t64=8.2-6 libsqlite3-0=3.46.1-7+deb13u2 \
  libsqlite3-dev=3.46.1-7+deb13u2 libtcl8.6=8.6.16+dfsg-1 libtinfo6=6.5+20250216-2 \
  libtirpc-dev=1.3.6+ds-1 libtirpc3t64=1.3.6+ds-1 libtk8.6=8.6.16-1 \
  libuuid1=2.41.5-0+deb13u1 libx11-dev=2:1.8.12-1 libxau-dev=1:1.0.11-1 \
  libxcb1-dev=1.17.0-2+b1 libxdmcp-dev=1:1.1.5-1 libxext-dev=2:1.3.4-1+b3 \
  libxft-dev=2.3.6-1+b4 libxrender-dev=1:0.9.12-1 libxss-dev=1:1.2.3-1+b3 \
  tcl-dev=8.6.16 tcl8.6-dev=8.6.16+dfsg-1 tk-dev=8.6.16 \
  tk8.6-dev=8.6.16-1 tk8.6=8.6.16-1 tk=8.6.16 \
  uuid-dev=2.41.5-0+deb13u1 x11proto-core-dev=2024.1-1 x11proto-dev=2024.1-1 \
  xorg-sgml-doctools=1:1.11-1.1 xtrans-dev=1.4.0-1 xz-utils=5.8.1-1+deb13u2
```

Extract those archives with `dpkg-deb -x` into a fresh owned `root-final`;
this runs no package installation scripts. All 54 build/dependency archives
matched sizes and SHA256 values in authenticated metadata. Then, from a fresh
extraction of the verified Python archive, reproduce the actual configuration:

```sh
root=/workspace/scratch/cpython-31214-r1206-2
deps="$root/optional-deps/root-final"
(
export CPPFLAGS="-I$deps/usr/include -I$deps/usr/include/x86_64-linux-gnu"
export LDFLAGS="-L$deps/usr/lib/x86_64-linux-gnu -Wl,-rpath,$deps/usr/lib/x86_64-linux-gnu"
export PKG_CONFIG_PATH="$deps/usr/lib/x86_64-linux-gnu/pkgconfig:$deps/usr/share/pkgconfig"
export PKG_CONFIG_SYSROOT_DIR="$deps"
./configure --prefix="$root/optional-prefix" --with-ensurepip=no
make -j1
)
```

The subshell keeps build flags out of the later test environment, as in the
actual build script. Run build and tests sequentially with core dumps disabled. No main-interpreter
`install` or `altinstall` was run. The normal upstream freeze test may build and
install an auxiliary interpreter only inside its owned temporary prefix.

### Test commands and resource controls

From the v2 source directory, with `out="$root/v2-evidence"` and a fresh
owned `TMPDIR`, the targeted command used the same executable and unchanged
assertions (the observed targeted temporary path was `"$out/tmp"`):

```sh
timeout --signal=INT --kill-after=30s 1800s ./python -E -Wd -m test -j1 -v -u all --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$out/optional-corrected.xml" test_bz2 test_ctypes test_curses test_dbm_gnu test_dbm_ndbm test_lzma test_sqlite3 test_tkinter test_ttk test_ttk_textonly test_uuid test_nis test_readline
```

Its outer timeout was 1,800 seconds (SIGINT, then 30 seconds to SIGKILL), core
dumps disabled. An initial invocation mistakenly named nonexistent
`test_ttk_guionly`: exit 2 in 5.488 seconds, one uncaught module-not-found group,
1,431 cases and 112 skips. It is an invocation error, not evidence of an
interpreter regression. The corrected selection exited 0 in 5.080 seconds:
11 groups OK, two GUI groups resource-denied without a display, 1,431 cases and
112 skips. The 112 XML skip records reconcile exactly with the runner total.
NIS imported but its sole case skipped because the local domain was not set;
its group being reported OK does not establish NIS service coverage.

The full-discovery run's inner argv was:

```sh
./python -E -Wd -m test -j1 -v -u all,extralargefile --timeout=1200 --tempdir=/workspace/scratch/v2-eejtc4az --junit-xml="$out/regression.xml"
```

This is the supervised inner command, **not** a standalone guarded launch.
Retrieve the retained `v2-evidence/full-watch.py` and its checked dependencies
from the private handoff before running `python3 "$out/full-watch.py"`, or review
an equivalent supervisor. It creates a fresh short owned temporary directory;
the path above is the observed run, not a path to overwrite. It requires 12 GiB
available memory and free disk before starting, samples available memory every
0.5 seconds, and interrupts its owned process group below 12 GiB or after
3,600 seconds, allowing 30 seconds before escalation. Polling is not a hard cap
or continuous reserve guarantee, and disk is checked only at launch.

The supervisor starts an owned Xvfb with dynamic display allocation, a private
mode-0600 cookie authority file and `-nolisten tcp`. GUI support archives were
`xvfb=2:21.1.16-1.3+deb13u4` and `xfonts-base=1:1.0.5+nmu1`, downloaded and
extracted separately (both matched authenticated metadata). It prepends an owned
`make` wrapper to command-local PATH and explicitly sets
`CPYTHON_REHEARSAL_SERIAL_MAKE=1`. The wrapper's behavior is off by default:

```sh
if [ "${CPYTHON_REHEARSAL_SERIAL_MAKE:-0}" = 1 ]; then
    exec /usr/bin/make "$@" -j1 COMPILEALL_OPTS=-j1
fi
exec /usr/bin/make "$@"
```

This preserves original targets and assertions while serializing the freeze
helper's requested parallel build and installation bytecode compilation.
Intentional concurrency inside regression tests remains intact. This is a
resource-controlled rehearsal environment, not default-environment equivalence
or the unavailable actual workflow environment.

An earlier full-discovery attempt used an excessively long owned `TMPDIR`.
It exited 2 after 111.725 seconds following manual SIGINT: 32 completed groups
(27 passed, three failed, two skipped), 2,595 cases, nine errors and 18 skips.
Six errors explicitly reported `AF_UNIX path too long`; three manager-start
errors reported EOF. `test.test_concurrent_futures.test_deadlock` was interrupted,
and 459 groups were unstarted. Thus 460 groups lacked completed outcomes;
they were not 460 wholly unstarted groups. Regrtest logged killing its active
worker after SIGINT; the supervisor itself did not escalate. Retain the complete
partial ledger. Restarting with a shorter owned path preserved interpreter and
assertion identity; all three previously failing groups passed in the restart.

### Full-run outcome and follow-up boundaries

The restarted full discovery (seed `2499567394`) exited 2 after 1,966.696
seconds: **492/492 groups accounted for, 467 passed, seven failed, 18 skipped**;
44,716 cases, 11 failure records, 20 errors and 1,439 skips. No group was omitted,
timed out or interrupted in this restart. No supervisor stop condition fired;
minimum sampled available memory was 16,654,376,960 bytes. This is completion of
a failing invocation, not successful full-suite acceptance.

The failed groups were `test_robotparser`, `test_site`, `test_tools`,
`test_urllib`, `test_urllib2`, `test_urllib2net` and `test_urllibnet`.
The six network-related groups retain the preceding v1 failure signatures;
`test_tools` adds one auxiliary-build error. Its fresh nested configure did not
inherit `PKG_CONFIG_SYSROOT_DIR`; compilation then failed with `uuid.h: No such
file or directory`. The actual process record confirms
`/usr/bin/make -j3 -j1 COMPILEALL_OPTS=-j1`, so the serial override was active.
Do not remove this failure from the full-run result when interpreting a rerun.

Both `test_tkinter` and `test_ttk` ran and passed with the owned display;
`test_zipfile64` ran and passed with `extralargefile`. Other optional groups
include their actual skips, particularly the entirely skipped NIS case. The
18 whole-group skips comprise platform-dependent groups, five unavailable-GDB
groups, and `test_ioctl` without a controlling terminal. Preserve the full
private skip ledger rather than treating those groups as passing coverage.

A separate owned PTY with `TERM=xterm-256color`, a fresh short `TMPDIR` and the
same v2 binary ran:

```sh
timeout --foreground --signal=INT --kill-after=30s 1500s ./python -E -Wd -m test --single-process -v -u all --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$out/tty.xml" test_curses test_ioctl
```

It exited 0 in 0.598 seconds: 84 cases, zero skips. This exercises the ten curses
cases skipped without terminal/color/mouse support and the five ioctl cases;
it is a separate mode, not a rewrite of the full-run skip count.

A direct `unittest` comparison of the unchanged `TestFork` class with long and
short top-level temporary directories passed all four cases in both variants.
It did **not** reproduce the EOF errors: regrtest adds another worker temporary
directory and overrides `TMPDIR`, `TEMP` and `TMP` for that worker. Retain this
non-reproduction alongside the worker-level comparison; do not infer a cause
from a test environment that lacks the failing directory nesting.

The full-run XML contains 1,337 skip child nodes, while the runner reports
1,439: the difference is nine setup skips (dtrace five, nntplib two,
ossaudiodev one, xml_etree_c one), 92 additional skipped subtests (`_locale`
59, `strptime` 26, `urllib2net` one, `xml_etree` three, `xml_etree_c` three),
and one empty-reason `test_selectors` skip. XML also omits four failed redirect
subtests from its child nodes, although its root correctly reports all 11
failures and 20 errors. Nested `_test_eintr` subprocess skips are separate from
parent totals. Keep both representations and their reconciliation.

Selected optional-module results within that full run (cases / skips, not
additional cases to add to its total):

| Groups | Cases / skips |
|---|---|
| `test_bz2`; `test_ctypes` | 102 / 1; 524 / 80 |
| `test_curses` | 79 / 10 (separate PTY coverage above) |
| `test_dbm_gnu`; `test_dbm_ndbm` | 18 / 0; 15 / 0 |
| `test_lzma`; `test_sqlite3` | 121 / 1; 474 / 5 |
| `test_tkinter`; `test_ttk`; `test_ttk_textonly` | 779 / 9; 338 / 20; 13 / 0 |
| `test_tcl`; `test_tix` | 48 / 4; 1 / 1 |
| `test_nis`; `test_readline`; `test_uuid` | 1 / 1; 12 / 0; 72 / 14 |
| `test_idle`; `test_turtle`; `test_zoneinfo` | 623 / 4; 34 / 0; 187 / 26 |

Remaining conditions include no NIS domain, unavailable Tix and `tzdata`,
Tk-version conditions, platform/build-mode requirements, missing external
utilities and deliberate without-extension variants, plus high-memory and
upstream-disabled cases. The full skip ledger identifies their qualified tests
and reasons. Successful module imports, overlapping reruns, or group-level OK
verdicts do not discharge these skipped-case obligations.

The normal-worker comparison selected the same four unchanged `TestFork` cases:

```sh
timeout --signal=INT --kill-after=30s 120s ./python -E -Wd -m test -j1 -v -u all --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$out/worker-tmpdir-MODE.xml" --match '*TestFork*' test.test_asyncio.test_unix_events
```

Using the original long top-level path produced exit 2 with three EOF errors;
a fresh short path produced exit 0 with all four cases passing. This supports
the worker-directory diagnosis without replacing the interrupted attempt or
altering any assertion. The direct-unit comparison above remains a separate
non-reproduction, not an omitted failure investigation.

For the auxiliary-build failure, the unchanged tools group was rerun with the
original dependency sysroot restored only in that command's environment:

```sh
PKG_CONFIG_SYSROOT_DIR="$deps" CPYTHON_REHEARSAL_SERIAL_MAKE=1 PATH="$out/serial-bin:$PATH" timeout --signal=INT --kill-after=30s 1500s ./python -E -Wd -m test -j1 -v -u all,extralargefile --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$out/tools.xml" test_tools
```

With a fresh short `TMPDIR`, it exited 0 in 355.014 seconds: 50 cases, no skips.
The wrapper recorded the auxiliary install and final frozen-app build as well.
The full run still has seven failures; this focused result does not retroactively
turn it into a six-failure run or establish a successful whole-suite result.

Same-v2 URL observations in the inherited network environment returned HTTP 403
for both robot-parser URLs and CONNECT 403 for the Python license URL. No proxy
or network-policy bypass was used. The existing diagnostic distinction remains:
these observations investigate failures but are not the missing workflow controls.

### Retention, rollback and unfinished acceptance

Post-test checks compare every one of the archive's 4,577 regular files in v1,
the incomplete first v2 attempt and final v2; all remain unchanged. V1 and v2
executable hashes remain those recorded above, and all thirteen inspected v2
extension hashes match their pre-test values. Keep both identities and every
failed/interrupted observation; never substitute v2 results for v1 results.

Before cleanup, verify no owned interpreter, test worker or virtual-display
process remains. The supervisor removes its display authority file on normal
exit; startup failures before its cleanup handler can leave that file or its
owned temporary directory, so inspect those paths explicitly. Remove only
confirmed task-owned temporary directories. Do not remove shared display sockets,
system libraries, the original delivered archive or the frozen v1 build.

Retain the archive, both build attempts, extracted dependency archives/overlays,
private logs/XML, scripts, hashes and source comparisons until review. Rollback
of v2 consists of stopping only its owned processes and, after checking ownership
and retained evidence, removing this task's `optional-build`,
`optional-build-final`, `optional-deps` and empty `optional-prefix` directories.
No system package installation, shell startup file, service or workflow needs
reverting. Keep files over 50 MB on the VM with their recorded paths and hashes.

The complete successful regression suite, all remaining skipped/optional coverage,
Python artifact-integrity/signer limitations, original tested handoff,
H7503/H7505 exact-command positive and different-patch negative observations and
resolution environment, workflow equivalence, and factory-owned real-host rollout
and 16 GiB enforcement remain unfinished. No systemd scope was available on the
cloud VM (H232); observed no-swap/headroom conditions are not host enforcement.
These are external CPython test observations, not Lean proof or runtime-gate
acceptance. All parent obligations, `budget_root`, `recut_kept` and predecessor
evidence remain preserved; missing historical evidence remains UNVERIFIABLE.

## Additional Tix and debugger coverage with frozen v2

This separate selection retains v2's executable SHA256
`6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`,
all 4,577 archive source files and the thirteen inspected extension hashes.
It does not replace the preceding full-run failures or skips.

Nine packages were downloaded using the same isolated APT configuration and
checked against authenticated package SHA256 metadata, then extracted into the
new task-owned `coverage-extra/overlay`; no system packages were installed:

```sh
/usr/bin/apt-get download gdb=16.3-1 tix=8.4.3-14 libbabeltrace1=1.5.11-4+b2 libdebuginfod-common=0.192-4 libdebuginfod1t64=0.192-4 libdw1t64=0.192-4 libipt2=2.1.2-1 libsource-highlight-common=3.1.9-4.3 libsource-highlight4t64=3.1.9-4.3+b1
```

Run that command in a fresh owned archive directory with `APT_CONFIG` pointing
to the previously described owned configuration. The private handoff retains
package bytes, pins, hashes and the exact wrappers. GDB is Debian 16.3-1; its
embedded Python reports 3.13.5. That embedded debugger runtime is distinct from
the unchanged CPython 3.12.14 executable being tested.

A command-local wrapper selects the extracted GDB data directory and adds only
its owned library directory to `LD_LIBRARY_PATH`. Tix's packaged index names
`/usr/lib`, so a separate owned `tix-loader/pkgIndex.tcl` contains:

```tcl
package ifneeded Tix 8.4.3 [list load /workspace/scratch/cpython-31214-r1206-2/coverage-extra/overlay/usr/lib/libTix8.4.3.so.1 Tix]
```

The original package index remains unchanged. `TCLLIBPATH` selects that loader;
`TIX_LIBRARY` selects the extracted `usr/share/tcltk/tcl8.6/Tix8.4.3` scripts.
These are explicit dependency-resolution settings, not a workflow environment.
The normal runner's supervised inner command was:

```sh
./python -E -Wd -m test -j1 -v -u all,extralargefile --timeout=1200 --tempdir=/workspace/scratch/v2extra-h2dutwl4 --junit-xml="$out/regression.xml" test_tix test.test_gdb.test_backtrace test.test_gdb.test_cfunction test.test_gdb.test_cfunction_full test.test_gdb.test_misc test.test_gdb.test_pretty_print
```

This block is not a standalone guarded launch. Retrieve the retained
`coverage-extra/run-selected.py` and checked overlay from the private handoff,
then invoke `python3 "$out/run-selected.py"` with `out` naming that owned
coverage directory, or review an equivalent supervisor. It creates a fresh
short temporary path and authenticated owned Xvfb, requires 12 GiB available
memory/free disk at launch, samples memory every 0.5 seconds and interrupts
below 12 GiB or after 1,800 seconds, with a 30-second escalation grace.
As before, polling is not a hard cap or continuous reserve guarantee.

The selection exited 0 in 15.534 seconds: six group outcomes, 58 cases,
34 skips, zero failures/errors, and no timeout/interruption/guard stop.
Minimum sampled available memory was 17,669,849,088 bytes. Counts are:

| Group | Cases / skips |
|---|---:|
| `test_tix` | 1 / 0 |
| GDB `test_backtrace` | 5 / 5 |
| GDB `test_cfunction`; `test_cfunction_full` | 6 / 6 each |
| GDB `test_misc` | 13 / 11 |
| GDB `test_pretty_print` | 27 / 6 |

All 34 skip nodes reconcile with the XML and runner summary: 28 explicitly
require a non-optimized Python build, and six report `' ?? ()' found in gdb
output`. A same-v2 raw `id(42)` backtrace locates an unresolved frame in the
host `libc.so.6`. Its installed revision is `2.41-12+deb13u4`, Build ID
`5e5b51f4c39af9ac589408c1dc432ba390a273cc`; the authenticated index offers
debug package `2.41-12+deb13u5`, not matching debug metadata for that revision.
No runtime replacement, source change or assertion change was made. These
34 cases remain untested; group-level OK does not close them. Tix's single
availability case is now exercised, not a claim about all widget behavior.

The supervisor removed its display authority and the empty owned temporary
path was removed after the run. Retain the checked archives, overlay, scripts,
logs and skip ledger until review. After checking for owned live processes,
rollback removes only `coverage-extra`; never remove system libraries or shared
display sockets. V1, v2, the seven-failure full-run result, remaining optional,
resource/platform/debug coverage and every original workflow, signer, tested-
handoff and factory host acceptance obligation remain preserved and unfinished.

## Frozen-v2 timezone package and environment-dependent coverage

A separate owned venv copied the unchanged v2 executable (same SHA-256
`6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`).
It reported the same CPython 3.12.14 build, resolved its standard library and
extensions from the frozen source build, and used only its own site-packages.
Its prefix differs deliberately from the source build; this is a dependency
coverage rehearsal, not workflow-resolution equivalence. No system package,
source, assertion, v1/v2 executable or extension was changed.

The pinned optional wheel was `tzdata-2026.6-py2.py3-none-any.whl`, SHA-256
`0a10eec6e13ef16b627fabed9a5f2ba61a62b1c67f327305f4e7e412a70b4aec`,
obtained from the URL in the public PyPI JSON metadata and checked against its
SHA-256 before extraction. It reports IANA `2026f`. This is HTTPS metadata/byte
integrity, not independent signer verification. Reproduce in fresh owned paths:

```sh
extra=/workspace/scratch/cpython-31214-r1206-2/zoneinfo-extra
source=/workspace/scratch/cpython-31214-r1206-2/optional-build-final/Python-3.12.14
test ! -e "$extra/venv" && test ! -L "$extra/venv"
"$source/python" -I -m venv --copies --without-pip "$extra/venv"
curl --fail --location --max-time 60 https://pypi.org/pypi/tzdata/2026.6/json \
  -o "$extra/pypi.json"
# Download the wheel URL from that JSON and verify the pinned digest above.
# Leave this fresh venv package-free: the supervisor extracts only AFTER baseline.
```

The retained `run-zoneinfo.py` runs the following normal runner first without
and then with the wheel; it records each command, XML, verbose log and exit.
Never rerun its baseline against the retained, already populated venv; use a
fresh owned directory and package-free venv.
Retrieve it from the private checkpoint evidence or review an equivalent
supervisor before reuse. This inner command is not a standalone guarded launch:

```sh
cd "$source"
"$extra/venv/bin/python" -E -Wd -m test -j1 -v -u all,extralargefile \
  --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$xml" test_zoneinfo
```

Both launches used fresh short owned temporary paths and no core dumps. The
supervisor checked 12 GiB available memory and free disk once before the pair;
each launch then used 0.5-second memory polling,
1,800-second outer deadline and owned-process-group SIGINT/30-second/SIGKILL
cleanup. These sampled controls do not establish hard 16 GiB enforcement.
Neither run timed out, was interrupted or triggered the guard. Without the
package: exit 0 in 1.002 seconds, 187 cases, 26 skips, no failures/errors.
With it: **exit 2** in 1.001 seconds, 187 cases, no skips/errors and **26 failure
records**. Minimum sampled available memory was respectively 17,835,216,896 and
17,818,484,736 bytes. All selected cases completed; no selected remainder exists.

The 26 failures are subtest records across six methods: in each of the C and
pure-Python implementations, `test_folds_and_gaps` has five records,
`test_folds_from_utc` three, and `test_unambiguous` five. They concern only
America/Santiago, Australia/Sydney and Europe/Dublin historical data. XML root
counts record all 26, but XML contains no failure child nodes for these subtests;
the verbose failure ledger is required. Do not equate 26 records with 26 failing
methods or treat the former 26 skips as now passing.

The unchanged tests explicitly compare the package against frozen `2020a` data.
A same-interpreter `ZoneInfo.from_file` comparison of fixture and package bytes
reproduced Santiago's 1889 offset difference (-16966 versus -16965 seconds),
Dublin's 1880 difference (-1500 versus -1521 seconds), and Sydney's 1917 fold
(AEST/+10 versus AEDT/+11 at 01:00, fold=1). Both implementations failed the same
conditions. This supports a data-version mismatch; it does not waive failures,
prove all timezone behavior, or justify replacing fixtures/package versions to
obtain a pass. The complete failure inventory and comparison script are retained.

A separate selection used the original v2 executable, without `-E`, with
command-local `TZ=EST5EDT` and `PYTHONWARNDEFAULTENCODING=1`:

```sh
TZ=EST5EDT PYTHONWARNDEFAULTENCODING=1 ./python -Wd -X warn_default_encoding \
  -m test -j1 -v -u all --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*TestBreakpoint.test_envar_*' \
  --match '*TestSSLDebug.test_keylog_env' \
  --match '*BasicSocketTests.test_cert_time_to_seconds_timezone' \
  --match '*StrptimeTests.test_bad_timezone' \
  --match '*TestPath.test_encoding_warnings' \
  test_builtin test_ssl test_strptime test_zipfile
```

The same supervisor controls applied. The initial attempt using only parent
`-X warn_default_encoding` exited 0 in 1.001 seconds with ten cases and one skip:
the worker's ZIP encoding-warning condition was not enabled. The inherited
environment flag then exercised all ten cases, no skips/failures/errors, exit 0
in 1.508 seconds; minimum sampled available memory 17,797,189,632 bytes. The glob
selected six breakpoint cases, not four; some overlap earlier successful cases.
The selected SSL cases use contexts/timestamps without external connections.
Both observations remain distinct; neither rewrites a full-suite result.

Afterward, v1/v2 hashes, all 4,577 archive source files and thirteen v2 extension
hashes still matched. Empty owned temporary directories were removed. Retain the
venv, wheel and private scripts/logs until review; rollback, after checking for
owned live processes, removes only this checkpoint's `zoneinfo-extra` directory.
There is no global installation or shell configuration to undo. The new timezone
failures, prior full-run failures, other skipped/optional coverage, complete
successful suite, original tested handoff, signer limitations, H7503/H7505 exact
workflow controls/equivalence and factory host rollout/16 GiB enforcement remain
unfinished. All parent obligations and frozen predecessor evidence are preserved.

## Frozen-v2 locale coverage with isolated locale data

This continuation used the unchanged v2 executable and test sources, adding only
command-local locale resolution. The `locales_2.41-12+deb13u5_all.deb` source-data
package (3,929,736 bytes, SHA-256
`b80a4fa51108cf50410d28341bad4c95f43b776103a1f154317b610a4523a3c8`)
was downloaded with the native `/usr/bin/apt-get` and the earlier owned APT
configuration, checked against its authenticated index digest, then extracted
with `dpkg-deb -x` into owned staging. No package scripts or system installation
ran. The existing compiler was `localedef` from GLIBC `2.41-12+deb13u4`; the newer
package supplies locale source data, not a replacement libc/runtime.

An initial invocation incorrectly passed absolute compressed `.gz` charmaps to
`localedef`, which parsed them as raw bytes and produced syntax errors. The shell
exited 4; the original tool output was truncated and a complete original log is
unavailable. No locale from that attempt was used. Corrected commands first
decompressed the authenticated charmaps, then compiled into a fresh directory:

```sh
extra=/workspace/scratch/cpython-31214-r1206-2/locale-extra
mkdir "$extra/charmaps" "$extra/compiled-corrected"
gzip -dc "$extra/overlay/usr/share/i18n/charmaps/EUC-JP.gz" > "$extra/charmaps/EUC-JP"
gzip -dc "$extra/overlay/usr/share/i18n/charmaps/ISO-8859-1.gz" > "$extra/charmaps/ISO-8859-1"
I18NPATH="$extra/overlay/usr/share/i18n" /usr/bin/localedef --no-archive \
  -i ja_JP -f "$extra/charmaps/EUC-JP" "$extra/compiled-corrected/ja_JP"
I18NPATH="$extra/overlay/usr/share/i18n" /usr/bin/localedef --no-archive \
  -i es_UY -f "$extra/charmaps/ISO-8859-1" "$extra/compiled-corrected/es_UY"
```

Both corrected compilations exited 0 (0.463/0.576 seconds). A further 33 exact
names/encodings from the package's `SUPPORTED` list compiled serially without
errors into `compiled-expanded`. Four encoding-qualified spellings then used
matching definitions/charmaps in `compiled-qualified`: `fr_FR.ISO8859-15@euro`
uses `fr_FR@euro`/ISO-8859-15; `ko_KR.eucKR` uses `ko_KR`/EUC-KR;
`lzh_TW.UTF-8` and `bn_IN.UTF-8` use their corresponding UTF-8 definitions.
No different encoding was aliased to satisfy a test. Exact commands, package
metadata and all compiled-file hashes are retained privately.

The retained `run-locales.py`, `run-expanded.py` and `run-qualified.py` use the
same serial supervisor: 12 GiB available-memory/free-disk admission, 0.5-second
memory polling, 1,800-second outer deadline, no core dumps, fresh short temporary
paths and owned-process-group SIGINT/30-second/SIGKILL cleanup. Admission occurs
once per supervisor invocation. The following is the inner final command, not
a standalone guarded launch; retrieve the supervisor or review an equivalent:

```sh
cd /workspace/scratch/cpython-31214-r1206-2/optional-build-final/Python-3.12.14
LOCPATH="$extra/compiled-qualified:/usr/lib/locale" LC_ALL=fr_FR.utf8 TZ=EST5EDT \
  ./python -E -Wd -m test -j1 -v -u all --timeout=1200 \
  --tempdir="$TMPDIR" --junit-xml="$xml" test__locale test_strptime
```

Each normal-runner selection completed both groups, 62 cases, zero failures or
errors, exit 0. The first two-locale run had 86 skipped subtests (1.001 seconds);
the expanded run had 13 (1.001 seconds); the final run had six (1.003 seconds).
Skips can exceed case counts because one case contains many locale subtests.
The final six comprise `no_NO` and `sr_YU` in each of `test_alt_digits_nl_langinfo`
and `test_era_nl_langinfo`, plus absent `ALT_DIGITS` for `ar_AE.UTF-8` and
`bn_IN.UTF-8`. The two unsupported names were not invented or substituted.
XML retains only one skip child per affected method; the verbose ledger is
required to reconcile all subtest skips. No selected group remains unexecuted.

Separately, with command-local `LC_ALL=fr_FR.utf8`, the same serial runner selected
`--match '*BasicSocketTests.test_cert_time_to_seconds_locale' test_ssl`.
It passed its one case without skips in 0.503 seconds, exit 0. This case converts
certificate timestamps without an external connection. No run timed out, was
interrupted or triggered the guard. Minimum sampled available memory across
these runs was 17,518,419,968 bytes; this is not hard host memory enforcement.

V1/v2 binaries, all 4,577 source files and thirteen v2 extension hashes remained
unchanged. Empty owned temporary paths were removed; no owned interpreter was
left running. Retain the package, locale trees and evidence until review.
Rollback, after checking ownership/live processes, removes only this checkpoint's
`locale-extra` staging; command-local `LOCPATH`, `LC_ALL` and `TZ` require no
system rollback. Prior timezone/full-suite failures, these six skips and all
other optional/debug/platform gaps, successful complete suite, original tested
handoff, signer limitations, exact workflow controls/equivalence and factory
host rollout/16 GiB enforcement remain unfinished. Parent obligations, budgets
and predecessor evidence remain preserved.

## Frozen-v2 terminal and UUID discovery coverage

An owned controlling PTY exercised ten terminal-dependent cases on the unchanged
v2 executable. The retained `run-pty.py` uses `pty.fork()`, sets the child terminal
to 24 rows by 80 columns, and drains its master descriptor into a private log.
The normal regression runner is serial `--single-process`, so tests inherit
terminal descriptors rather than a worker's redirected streams. No test source,
assertion or interpreter setting was patched to override a skip.

The initial run included `--junit-xml`: exit 0 in 0.700 seconds, ten cases with
four skips. CPython's normal JUnit path enables output capture in
`test.libregrtest.single._run_suite`, replacing `sys.stdout` with a buffered
stream. Thus three builtin input cases and one UTF-8 device-encoding case still
reported non-terminal streams. The subsequent `run-plain-pty.py` omitted only
the JUnit option, keeping the complete verbose PTY transcript. It exited 0 in
1.239 seconds with **all ten cases passing, no skips/failures/errors** across
five groups. This separate mode does not rewrite the earlier skipped run.

Retrieve the retained supervisor or review an equivalent before reuse. This is
its inner command, not a standalone resource/PTY setup:

```sh
./python -E -Wd -m test --single-process -v -u all --timeout=1200 \
  --tempdir="$TMPDIR" \
  --match '*PtyTests.test_input_tty*' \
  --match '*OtherFileTests.testStdin' \
  --match '*DeviceEncodingTests.test_device_encoding' \
  --match '*TermsizeTests.test_does_not_crash' \
  --match '*TermsizeTests.test_stty_match' \
  --match '*TestGetTerminalSize.test_stty_match' \
  --match '*UTF8ModeTests.test_device_encoding' \
  test_builtin test_file test_os test_shutil test_utf8_mode
```

The command runs from the frozen v2 build directory with command-local
`TERM=xterm-256color` and a fresh short `TMPDIR`. The supervisor disables core
dumps, requires 12 GiB available memory/free disk before launch, samples memory
with at most 0.5-second select waits, and enforces a 1,800-second outer deadline.
Guard/deadline cleanup signals only its owned process group: SIGINT, then SIGKILL
after 30 seconds; exceptional supervisor cleanup kills and reaps that group.
No timeout, interruption or guard stop occurred. These are sampled VM controls,
not hard 16 GiB host enforcement.

Two additional UUID cases used an owned extraction of
`net-tools_2.10-1.3_amd64.deb` (245,436 bytes, SHA-256
`e136d38b98f14c2aa1e8fc1c6d2846de6be665a2abebf227fc31984e34d93139`).
The native `/usr/bin/apt-get` downloaded the pinned version using the earlier
owned APT configuration; bytes matched the authenticated index digest before
`dpkg-deb -x`. No system package installation or interface configuration ran.
Only the extracted `usr/sbin` was prepended to the test command's PATH:

```sh
PATH="$extra/overlay/usr/sbin:$PATH" ./python -E -Wd -m test -j1 -v -u all \
  --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*test_ifconfig_getnode' test_uuid
```

Here `$extra` is the owned `terminal-extra` directory. The normal worker selected
`TestInternalsWithExtModule.test_ifconfig_getnode` and its without-extension
counterpart. Both passed without skips/failures/errors, exit 0 in 0.506 seconds.
Upstream invokes `ifconfig` only to read interface listings; any discovered
interface details remain private. Its retained `run-uuid.py` uses the same
12 GiB admission/polling and owned-process cleanup policy. Minimum sampled
available memory across the three runs was 17,780,011,008 bytes. All selected
groups completed; there is no interrupted or unexecuted selected remainder.

The v1/v2 hashes, 4,577 source files and thirteen v2 extension hashes remained
unchanged. PTY descriptors/children were closed/reaped, empty owned temporary
paths removed, and no owned interpreter remained running. Retain the package,
extracted tool and evidence until review; rollback removes only `terminal-extra`
after checking ownership/live processes. Command-local PATH/TERM require no
system rollback. Prior full-suite/timezone failures, all other skipped or
optional/debug/platform coverage, successful complete suite, original tested
handoff, signer limitations, exact workflow controls/equivalence and factory
host rollout/16 GiB enforcement remain open. Parent budgets, acceptance
obligations and predecessor evidence are preserved.

## Frozen-v2 NumPy pickle and C-shell activation coverage

A fresh owned venv copied the unchanged v2 executable, SHA-256
`6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`,
using `-I -m venv --copies --without-pip`. It retained the same CPython 3.12.14
build and source-tree standard library/extensions, with a separate prefix and
site-packages. No system Python or package installation was changed.

The pinned wheel was
`numpy-2.5.5-cp312-cp312-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl`,
15,720,599 bytes, SHA-256
`704d819265e5d1064d932968e9ee85fff2103ccc78c05b878c06943ba27b8507`.
The public PyPI JSON supplied its download URL and digest; bytes were verified
before extracting safe relative wheel members into the owned venv. This is
HTTPS metadata/byte integrity, not independent signer verification or a NumPy
source-build claim. An actual import reported NumPy 2.5.5 from that venv, and
private identity records include its extension and bundled-library hashes.

The retained `run-numpy.py` first selected the six cases in a fresh package-free
venv, then extracted the wheel and repeated the same selection. Do not replay
its baseline using the retained, populated venv: create a fresh owned directory
and package-free venv. The normal serial runner command was:

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  "$extra/venv/bin/python" -E -Wd -m test -j1 -v -u all,extralargefile \
  --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*test_buffers_numpy' test_pickle test_pickletools
```

Here `$extra` is the owned `numpy-extra` directory, and the working directory is
the frozen v2 source build. This inner command is not a standalone guarded
launch: retrieve the retained supervisor or review an equivalent. Before the
pair it requires 12 GiB available memory/free disk; each run uses 0.5-second
memory polling, a fresh short temporary path, no core dumps, a 1,800-second
outer deadline and owned-process-group SIGINT/30-second/SIGKILL cleanup.
Command-local numerical-library thread limits are one.

The baseline exited 0 in 1.001 seconds: six cases, all six skipped for absent
NumPy. With the wheel, both groups completed all six cases without skips,
failures or errors, exit 0 in 1.504 seconds. These are the five pickle classes
`CDumpPickle_LoadPickle`, `CPicklerTests`, `DumpPickle_CLoadPickle`,
`InMemoryPickleTests`, `PyPicklerTests`, plus pickletools' `OptimizedPickleTests`.
Their unchanged assertions exercise small contiguous/non-contiguous arrays,
in-band/out-of-band buffers, copy and zero-copy behavior. This is CPython's
optional NumPy interoperability coverage, not NumPy's own regression suite.

A separate missing-shell case used the authenticated Debian package
`tcsh_6.24.13-2_amd64.deb`, 453,936 bytes, SHA-256
`30234574fb7fa86cd25c28ae990f34b1109deccdbc78ccf477543dd48e79cb91`.
The native `/usr/bin/apt-get` downloaded the pinned version through the earlier
owned configuration; its digest matched the authenticated index before
`dpkg-deb -x` into `$extra/overlay`. Only command-local PATH changed:

```sh
PATH="$extra/overlay/usr/bin:$PATH" ./python -E -Wd -m test -j1 -v -u all \
  --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*BasicTest.test_special_chars_csh' test_venv
```

The retained `run-tcsh.py` applies the same admission/polling/cleanup policy to
this normal serial selection on the original v2 executable. Its one case passed
without skips/failures/errors, exit 0 in 1.002 seconds. The test creates and
activates a temporary venv with shell-special characters, checks quoting and
deactivates it; it does not install pip or change the system shell. No network
operation occurs in the selected NumPy or shell test methods.

All selected groups completed; no timeout, interruption or guard stop occurred.
Minimum sampled available memory across these runs was 17,749,913,600 bytes.
This is not hard 16 GiB enforcement. V1/v2 hashes, all 4,577 source files and
thirteen v2 extension hashes remained unchanged. Empty owned temporary paths
were removed and no owned interpreter/shell remained running. Retain the venv,
wheel, extracted shell and evidence until review; rollback removes only this
checkpoint's `numpy-extra` after ownership/live-process checks. Earlier failed
full-suite/timezone results, remaining skips/optional/debug/platform coverage,
successful complete suite, original tested handoff, signer limitations, exact
workflow controls/equivalence and factory rollout/16 GiB enforcement remain open.
All parent obligations, budgets and predecessor evidence are preserved.

## Frozen-v2 property and fake-filesystem coverage

A fresh owned, package-free venv copied the unchanged v2 executable (same
SHA-256 `6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`)
with `-I -m venv --copies --without-pip`. It uses the frozen source-tree library
and extensions with separate site-packages. Four compatible pure-Python wheels
were downloaded from public PyPI metadata URLs and verified before extraction:

| Package / version | Wheel SHA-256 |
|---|---|
| Hypothesis 6.111.2 | `055e8228958e22178d6077e455fd86a72044d02dac130dbf9c8b31e161b9809c` |
| attrs 26.1.0 | `c647aa4a12dfbad9333ca4e71fe62ddc36f4e63b2d260a37a8b83d2f043ac309` |
| sortedcontainers 2.4.0 | `a163dcaede0f1c021485e957a39245190e74249897e2ae4b2aa38595db237ee0` |
| pyfakefs 6.3.2 | `20b9889981459dde1fe1548b0e6c298a72c373951f9bd81a3c397ddda8591c55` |

Hypothesis follows the frozen source's `Tools/requirements-hypothesis.txt` pin,
not the latest version discovered during metadata lookup. Its required attrs
and sortedcontainers dependencies satisfy metadata constraints; the
`exceptiongroup` requirement applies only below Python 3.11. No optional extras
were selected. Actual imports resolved all four packages from this venv and
confirmed that neither Hypothesis nor pyfakefs fallback stubs remained active.
This establishes metadata/byte integrity, not independent package signatures.

The retained `run-properties.py` first runs a fresh package-free baseline, then
extracts safe relative wheel members and repeats the identical selection. Never
reuse its populated venv as a baseline. Its inner normal-runner command is:

```sh
CI=1 HYPOTHESIS_STORAGE_DIRECTORY="$extra/hypothesis-state" \
  "$extra/venv/bin/python" -E -Wd -m test -j1 -v -u all,extralargefile \
  --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*NextafterTests.*' \
  --match '*InaccessibleSysPath.test_discovery' \
  test_math_property test_importlib
```

Here `$extra` is owned `property-extra`; the working directory is the frozen v2
build. Retrieve the retained supervisor or review an equivalent: this block is
not a standalone guarded launch. Before the pair, it requires 12 GiB available
memory/free disk. Each run disables core dumps, uses a fresh short temporary
path, polls memory every 0.5 seconds, and has a 1,800-second outer deadline with
owned-process-group SIGINT/30-second/SIGKILL cleanup.

Command-local `CI=1` selects the source's existing CI behavior and avoids its
non-CI GitHub artifact-database replay. It does not claim workflow equivalence.
The unchanged helper loads `slow-is-ok`: `deadline=None`, health checks
`too_slow` and `differing_executors` suppressed. Other observed settings remain
`max_examples=100`, `derandomize=False`, and all six default phases. No example
limit, strategy, assertion or exclusion was changed. The owned example-database
location was configured, but no state directory was created in this successful
run. Remote historical examples were not replayed; generated examples are
stochastic, and the runner's case count is not an example count or exhaustive
proof.

The baseline completed both groups: three cases, all three skipped, exit 0 in
1.004 seconds. With dependencies: **three cases passed, no skips/failures/errors**,
exit 0 in 2.002 seconds. The math cases test `nextafter` repeated-step agreement
and composition using their unchanged declared strategies. The import case
uses pyfakefs to create an inaccessible fake directory and checks distribution
discovery; it does not create `/access-denied` on the real filesystem. Separate
serial workers isolate the two groups. No group remained unexecuted or was
interrupted, and no timeout or guard stop occurred. Minimum sampled available
memory was 17,693,036,544 bytes, not a hard host memory guarantee.

V1/v2 hashes, all 4,577 source files and thirteen v2 extension hashes remained
unchanged. Empty owned temporary paths were removed and no owned interpreter
remained running. Retain the venv, wheels, metadata and private records until
review; rollback removes only `property-extra` after ownership/live-process
checks. No system packages or persistent environment settings need reverting.
Earlier full-suite/timezone failures, other remaining coverage, successful
complete suite, original tested handoff, signer limitations, exact workflow
controls/equivalence and factory rollout/16 GiB enforcement remain open. Parent
obligations, budgets and predecessor evidence are preserved.

## Frozen-v2 optional ZIP complexity attempt

A fresh owned venv copied the unchanged v2 executable and retained its source-
tree library/extensions. Public PyPI metadata supplied the following pinned
artifacts; each download matched its recorded SHA-256 before use:

| Package / version | Artifact SHA-256 |
|---|---|
| big_O 0.11.0 (source tarball) | `e7eb227fac0cdd5a2349e00be26247175ae3e131c5141837d90096cb458db3db` |
| NumPy 2.5.5 (same CPython 3.12 Linux wheel as above) | `704d819265e5d1064d932968e9ee85fff2103ccc78c05b878c06943ba27b8507` |
| pytest 9.2.0 | `07acdcf88ec174f907dc01af70bf52d49b014bbab03faeeade31c96b18c2e588` |
| iniconfig 2.3.1 | `9121e2c1fdb355232495be3194c8dfe87ccc2d5dee45947b78e68f499790d7a7` |
| packaging 26.4 | `81383611a09c1bc0b08b76e0fd5829d7c6824c65b27a6aee339da133f4233ea2` |
| pluggy 1.7.0 | `7dd7b0d8832ba3cb632c306926ded123429211b83641b35dc5c41ad2d34f9bec` |
| Pygments 2.21.0 | `2363c69b61c4a97c838da3b130dcd6468f4848992b21a82f2a63ec34377137d9` |

big_O's unmodified source was extracted with the data-safe tar filter and exposed
through a `.pth` file only in this venv. Its setup script was inspected, not
executed; it requires NumPy. Other packages came from compatible wheels, with
pytest's applicable runtime dependencies above. No retry plugin or optional
pytest extras were installed. Actual imports/version records are retained.
This is metadata/byte integrity, not independent signatures or a reproducible
NumPy build. No system package or interpreter installation changed.

The retained `run-complexity.py` runs a package-free baseline, then adds the
verified dependencies and source-path entry before the single enabled attempt.
Never reuse the populated venv for a baseline. Its inner normal runner command is:

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  "$extra/venv/bin/python" -E -Wd -m test -j1 -v -u all,extralargefile \
  --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$xml" \
  test.test_zipfile._path.test_complexity
```

Here `$extra` is owned `complexity-extra`; run from the frozen v2 build directory.
Retrieve the supervisor or review an equivalent; this command alone does not
supply its guards. Admission before the pair requires 12 GiB available memory
and free disk. Each run has 0.5-second memory polling, a fresh short temporary
path, no core dumps, a 1,800-second outer deadline and owned-process-group
SIGINT/30-second/SIGKILL cleanup. Numerical-library thread settings are one.

The baseline exited 0 in 0.501 seconds with the whole module skipped for missing
`big_o`: **zero executed cases**, not five passing/skipped cases. With dependencies,
the one enabled attempt exited **2** in 1.502 seconds: five cases, four passes,
one failure, no skips/errors. `test_implied_dirs_performance` failed its unchanged
`assert best <= big_o.complexities.Linear`; the regex, glob-depth, glob-width and
combined-width/depth cases passed. No retry was performed based on the four
`pytest.mark.flaky` annotations; these are metadata under this unittest runner.
The original fit/model and raw times were not captured by that assertion and
cannot be reconstructed from its traceback. The runner also reported changed
`warnings.filters`; an isolated import probe reproduced NumPy's added filters.
That warning and the failure remain recorded, not suppressed or reclassified.

One separate diagnostic called the same implied-directory operation with
`return_raw_data=True`, preserving bounds 1..1000 and big_O defaults of ten
measurement points, one repeat and one timing. It took 0.146 seconds and selected
`Linear`; raw points/times and residuals are retained. This was not a regression
rerun or an assertion verdict and does not replace the failed attempt. Its
prelaunch 12 GiB memory check and 1,200-second timeout/30-second kill grace were
separate from the regression polling supervisor. The differing observation
supports timing sensitivity, but does not establish why the original fit failed
or prove an asymptotic bound. No sample count, threshold, strategy, source or
assertion was changed to obtain a pass.

All selected groups completed; no timeout, interruption or guard stop occurred.
Minimum sampled available memory in the paired runs was 17,699,663,872 bytes.
This is not hard 16 GiB enforcement. V1/v2 hashes, all 4,577 source files and
thirteen v2 extension hashes remained unchanged; big_O source files also still
matched the archive. Empty owned temporary paths were removed and no owned
interpreter remained running. Retain the venv, source, artifacts and private
logs until review; rollback removes only `complexity-extra` after ownership and
live-process checks. The new complexity failure, previous full-suite/timezone
failures, remaining coverage, successful complete suite, original tested
handoff, signer limitations, exact workflow controls/equivalence and factory
rollout/16 GiB enforcement remain open. Parent budgets, acceptance obligations
and predecessor evidence remain preserved.

## Encoding and local socket coverage on frozen v2

This supplement retains the v2 executable SHA256
`6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`
and `3.12.14 (main, Dec 6 2026, 10:10:12) [GCC 14.2.0]` identity.
It uses the original source-tree executable, unchanged tests, and the previously
prepared locale data. No package, interpreter, system locale or source is changed.

From the v2 build directory, the supervised inner commands are:

```sh
LOCPATH="$qualified_locales:/usr/lib/locale" LC_ALL=fr_FR.utf8 PYTHONUTF8=1 \
  ./python -Wd -bb -m test -j1 -v -u all,extralargefile \
  --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$encoding_xml" \
  --match '*SysModuleTest.test_ioencoding_nonascii' \
  --match '*AssortedBytesTest.test_compare' \
  --match '*LocaleCoercionTests.test_PYTHONCOERCECLOCALE_set_to_one' \
  test_sys test_bytes test_c_locale_coercion
LOCPATH="$qualified_locales:/usr/lib/locale" LC_ALL=fr_FR.utf8 PYTHONUTF8=1 \
  ./python -E -Wd -m test --single-process -v -u all,extralargefile \
  --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$socket_xml" \
  --match '*TestUnixDomain.testStrAddr' \
  --match '*TestUnixDomain.testBytesAddr' \
  --match '*TestUnixDomain.testSurrogateescapeBind' \
  --match '*TestUnixDomain.testUnencodableAddr' test_socket
```

`$qualified_locales` is the owned `locale-extra/compiled-qualified` directory
from the locale supplement. Each invocation gets its own fresh short owned
`$TMPDIR`; XML paths are private evidence destinations. The archived
`run-encoding.py` supplies the unchanged 12 GiB available-memory/free-disk
admission, 0.5-second memory polling, disabled core dumps, 1,800-second outer
deadline and owned-process-group SIGINT/30-second/SIGKILL cleanup. Retrieve it
or review an equivalent before executing; the inner commands alone do not
supply those guards. No systemd scope or hard memory enforcement is claimed.

The first invocation omits `-E` deliberately: inherited `PYTHONUTF8=1` makes
filesystem and preferred encodings match for the non-ASCII subprocess test.
`-bb` exercises bytes-warning coverage previously measured only on v1, while
`fr_FR.utf8` satisfies the coercion test's non-C/non-coercion-target prerequisite.
All three selected cases passed, no skips/errors/failures, exit 0 in 1.002 seconds.
The second invocation keeps `-E` and uses the normal runner's single-process
mode so its short temporary pathname is retained for AF_UNIX binds. All four
selected local socket cases passed, no skips/errors/failures, exit 0 in 0.501
seconds. These are local pathname operations, not network acceptance tests.

All four selected groups completed; no timeout, interruption or guard stop
occurred. Minimum sampled available memory was 17,715,785,728 bytes. Preservation
checks passed for v1/v2 executable hashes, all 4,577 source files and thirteen
v2 extension hashes. Empty owned temporary directories were removed. Retain
private logs and supervisor in owned `encoding-extra` until review; rollback
removes only that directory after checking ownership and live processes, and
leaves the shared retained rehearsal and locale evidence intact.

These seven selected passes supplement existing ledgers; they do not rewrite
the full-suite failures/skips or establish a successful complete suite. The ZIP
complexity failure, timezone-data mismatch, remaining optional/platform/debug
coverage, original tested handoff, signer limitations, H7503/H7505 exact-command
controls and resolution environment, workflow equivalence, actual-host rollout
and factory 16 GiB enforcement remain open. All parent acceptance obligations,
budgets and predecessor evidence remain preserved.

## Full-size length and optional-module selections on frozen v2

These runs retain the v2 executable SHA256
`6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`
and `3.12.14 (main, Dec 6 2026, 10:10:12) [GCC 14.2.0]` identity,
with unchanged source and assertions. They exercise selected `dry_run=False`
cases omitted by the ordinary memory budget; `-M` is a test selection threshold,
not an allocation limit or enforcement mechanism.

From the frozen v2 build directory, the supervised inner commands are:

```sh
./python -E -Wd -m test -j1 -v -M 2.5G --timeout=1200 \
  --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*ArrayTestCase.test_large_array' \
  --match '*MiscTests.test_length_overflow' \
  --match '*FileTests.test_large_read' test_ctypes test_xml_etree_c test_os
./python -E -Wd -m test -j1 -v -M 4G --timeout=1200 \
  --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*FunctionTests.test_func_return_too_large_blob' test_sqlite3
./python -E -Wd -m test -j1 -v -M 4G --timeout=1200 \
  --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*TclTest.test_huge_string_builtins' test_tcl
./python -E -Wd -m test -j1 -v -M 4G --timeout=1200 \
  --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*LargeValuesTestCase.test_bytes' \
  --match '*LargeValuesTestCase.test_str' \
  --match '*LargeValuesTestCase.test_bytearray' test_marshal
```

Each invocation uses a fresh short owned `$TMPDIR` and distinct private `$xml`.
No `-u` resources are enabled; all completed selected cases nevertheless execute
without resource skips. The private `length-extra/run-*.py` supervisors require
12 GiB available memory and free disk at admission, poll available memory every
0.5 seconds, disable core dumps and impose a 1,800-second outer deadline with
owned-process-group SIGINT/30-second/SIGKILL cleanup. Retrieve them or review
an equivalent before running; the inner commands alone do not supply guards.

| Selection | Exit | Completed cases | Outcome | Seconds | Minimum sampled available bytes |
|---|---:|---:|---|---:|---:|
| ctypes / ElementTree / OS length cases | 0 | 3 | Passed, no skips/errors/failures | 7.009 | 15,574,458,368 |
| SQLite callback large blob | 0 | 1 | Passed, no skips/errors/failures | 7.006 | 15,650,725,888 |
| Tcl huge-string builtins | 130 | 0 | Interrupted by available-memory guard | 17.795 | 12,589,400,064 |
| marshal bytes / str / bytearray | 0 | 3 | Passed, no skips/errors/failures | 9.018 | 15,700,344,832 |

The ctypes case constructs a type with length `2**31`, not an instance of that
size. ElementTree allocates `2**31+100` bytes and checks `OverflowError` from
`parser.feed`. The OS case requests `INT_MAX+10` bytes from a four-byte file
and checks the short result; it does not demonstrate a multi-gigabyte file read.
SQLite 3.46.1 checks callback blobs of `2**31-1` and `2**31` bytes against
`DataError`. Marshal checks individual `2**31`-length values against `ValueError`;
these are full-size checks, not reduced dry runs.

The Tcl decorator estimates exactly 4 GiB (`size=2**31`, `memuse=2`). Its actual
run crossed the 12 GiB available-memory stop: the supervisor sent SIGINT, and
the runner reported `INTERRUPTED`, zero completed cases and `test_tcl` omitted.
No XML was produced for that interrupted group. Its assertions are not credited
as passing, and it was not retried with weaker limits. The sample does not
establish peak RSS, which Tcl operation was active, or hard memory enforcement.
There was no timeout. The later marshal selection kept the same guard and
completed; other near-limit or larger allocations were left unexecuted.

In particular, full-size binascii/zlib checksum buffers above 4 GiB, hashlib
large buffers with possible additional copies, the remaining Tcl cases, larger
SQLite text/blob cases, and bz2/lzma full-size cases remain uncovered here.
This is seven completed cases across five groups plus one interrupted group,
not a completed or passing full suite. Existing full-suite, timezone-data and
ZIP complexity failures remain unchanged.

Post-run preservation checks passed for both executable hashes, all 4,577 v2
source files and thirteen extension hashes. Empty owned temporary directories
were removed, including the interrupted run's directory. Keep private logs,
JSON, completed-run XML and supervisors in owned `length-extra` until review;
rollback removes only that directory after ownership/live-process checks, and
retains prior rehearsal artifacts. No source, installation or assertion changed.
Successful complete-suite coverage, original tested handoff, artifact-integrity
and signer limitations, H7503/H7505 exact-command controls and environment,
workflow equivalence, actual-host rollout and factory 16 GiB enforcement remain
open. No systemd scope or runtime PASS is claimed; parent budgets, acceptance
obligations and predecessor evidence remain preserved.

## Bounded full-size `test_bigmem` coverage on frozen v2

This supplement retains executable SHA256
`6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`
and `3.12.14 (main, Dec 6 2026, 10:10:12) [GCC 14.2.0]`, with unchanged
source/assertions. Earlier full-size bigmem observations belonged to v1; these
are separate v2 observations, not substitutions for either full-suite ledger.

From the v2 build directory, the supervised inner commands are:

```sh
./python -E -Wd -m test -j1 -v -M 2.5G --timeout=1200 \
  --tempdir="$TMPDIR" --junit-xml="$xml" test_bigmem
./python -E -Wd -m test -j1 -v -M 3.1G --timeout=1200 \
  --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*BytearrayTest.test_concat' --match '*BytearrayTest.test_repeat' \
  --match '*BytesTest.test_concat' --match '*BytesTest.test_repeat' \
  --match '*StrTest.test_concat' --match '*StrTest.test_repeat' test_bigmem
```

Each invocation has its own short owned `$TMPDIR` and private XML destination.
The archived `bigmem-v2-extra/run-bigmem.py` and `run-concat-repeat.py` supply
12 GiB available-memory/free-disk admission, 0.5-second memory polling, disabled
core dumps, a 1,800-second outer deadline and owned-process-group
SIGINT/30-second/SIGKILL cleanup. Retrieve them or review an equivalent first;
the inner commands alone do not supply guards. No `-u` resources are enabled.

The first run exited 0 in 122.900 seconds: **165 reported cases, 23 passes and
142 memory skips**, no failures/errors. The enabled methods ran at their declared
sizes: `bigmemtest` skips methods whose `size * memuse` exceeds the selected
budget; it does not reduce their sizes to fit. Without `-M`, eligible default
dry runs instead receive size 5147. The 23 passes are `center`, `ljust`, `lstrip`,
`rjust`, `rstrip`, `strip`, `zfill` in each of BytearrayTest, BytesTest and
StrTest, plus `hash` in BytesTest and StrTest. Inherited methods in different
classes are distinct cases. Minimum sampled available memory was
15,001,800,704 bytes; no guard stop, timeout or interruption occurred.

Six skips were the three classes' `concat` and `repeat` methods. Their unchanged
decorators require `(1 GiB + 2) * 3`, slightly above exactly 3 GiB. Source review
found one original value and one doubled result, without another payload-sized
copy in these paths. The second run selected only those six with `-M 3.1G`,
keeping the same guard: six passes, no skips/errors/failures, exit 0 in 26.573
seconds. Minimum sampled available memory was 14,474,559,488 bytes. These are
observed passes, not a proof of peak allocation or hard memory containment.
No other case was enabled by that selection.

Together these runs provide **29 distinct full-size passing cases out of 165**;
136 remain unexecuted at full size in this v2 supplement. The initial 142 skips
remain in their original ledger, with the six later passes separately linked.
Their recorded rounded minimum-memory reasons and counts were:
`3.0G:6`, `4.0G:80`, `4.2G:6`, `4.3G:2`, `4.8G:1`, `7.2G:1`, `8.0G:1`,
`9.0G:1`, `10.0G:1`, `12.0G:3`, `16.0G:13`, `18.0G:5`, `20.0G:2`,
`24.0G:5`, `28.0G:3`, `30.0G:2`, `32.0G:2`, `36.0G:3`, `48.0G:4`,
`53.3G:1`. The private per-case ledger preserves exact names and skip text.
Rounded messages do not establish that a matching numeric budget will enable
a case. After the preceding Tcl guard interruption, cases requiring 4 GiB or
more remain deferred; that interruption was neither retried nor reclassified.

Both group invocations completed, and their empty owned temporary paths were
removed. Post-run checks preserved both executable hashes, all 4,577 source
files and thirteen v2 extension hashes. Retain supervisors, logs, XML and
accounting in owned `bigmem-v2-extra` until review; rollback removes only that
directory after ownership/live-process checks, preserving prior artifacts.
The original full-suite, timezone-data and ZIP complexity failures, residual
optional/platform/debug/memory coverage, successful complete suite, original
tested handoff, artifact-integrity/signer limitations, H7503/H7505 exact-command
controls and environment, workflow equivalence, actual-host rollout and factory
16 GiB enforcement remain open. No systemd scope, hard enforcement or runtime
PASS is claimed. Parent budgets, acceptance obligations and predecessors remain
preserved.

## Descriptor-limit and single-process coverage on frozen v2

This supplement retains executable SHA256
`6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`
and `3.12.14 (main, Dec 6 2026, 10:10:12) [GCC 14.2.0]`, with unchanged
source/assertions. The normal runner executes inside an owned child with only
its soft `RLIMIT_NOFILE` lowered. A separate probe observed parent limits
`(16384, 16384)` and child limits `(1024, 16384)`; the hard limit and parent
were not changed. This does not enforce a memory limit.

From the v2 build directory, the supervised inner commands are:

```sh
/usr/bin/prlimit --nofile=1024: -- ./python -E -Wd -m test -j1 -v \
  --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*FileTests.test_closerange' \
  --match '*TestInvalidFD.test_closerange' \
  --match '*ProcessTestCase.test_no_leaking' \
  --match '*ProcessTestCaseNoPoll.test_no_leaking' test_os test_subprocess
/usr/bin/prlimit --nofile=1024: -- ./python -E -Wd -m test --single-process -v \
  --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*FileTests.test_closerange' \
  --match '*TestInvalidFD.test_closerange' test_os
```

Each invocation has a fresh short owned `$TMPDIR` and distinct private XML path.
The archived `fd-extra/run-fd.py` and `run-closerange.py` retain 12 GiB
available-memory/free-disk admission, 0.5-second memory polling, disabled core
dumps, a 1,800-second outer deadline and owned-process-group
SIGINT/30-second/SIGKILL cleanup. Retrieve them or review an equivalent first;
the inner commands alone do not supply those guards. No `-u` resource is enabled.

The first invocation exited 0 in 1.509 seconds: four reported cases, **two
subprocess passes and two OS skips**, no failures/errors. The unchanged leak
tests open descriptors until `EMFILE`, close ten, and create fifteen subprocesses
to check for descriptor leaks. The lower child limit lets them reach that
prerequisite within their unchanged 1,026-open attempt bound. The OS cases still
skipped with `couldn't allocate two consecutive fds` and `Unable to acquire a
range of invalid file descriptors`; those results remain in the original ledger.

The separate single-process invocation avoids worker communication descriptors
and executes only the two unchanged OS cases. Both passed without skips,
failures or errors, exit 0 in 0.502 seconds. No descriptor numbers were forced,
no arbitrary inherited descriptors closed, and no test helper replaced. This
observation does not prove which specific descriptor caused the earlier skips.
Together these runs cover four distinct cases; do not sum all six reported
case records as distinct coverage.

No timeout, interruption or guard stop occurred. Minimum sampled available
memory was 17,684,692,992 bytes in the first run and 17,703,944,192 in the second.
Preservation checks passed for both executable hashes, all 4,577 source files
and thirteen v2 extensions. Empty owned temporary paths were removed. Retain
private logs, XML, limit probe and supervisors in owned `fd-extra` until review;
rollback removes only that directory after ownership/live-process checks and
preserves earlier rehearsal artifacts.

These passes do not rewrite earlier full-suite failures/skips, the Tcl guard
interruption, timezone-data mismatch or ZIP complexity failure. Remaining
optional/platform/debug/memory coverage, successful complete suite, original
tested handoff, artifact-integrity/signer limitations, H7503/H7505 exact-command
controls and resolution environment, workflow equivalence, actual-host rollout
and factory 16 GiB enforcement remain open. No systemd scope, hard memory
enforcement or runtime PASS is claimed. Parent budgets, acceptance obligations
and predecessor evidence remain preserved.

## Cached upstream fixture coverage on frozen v2

This supplement retains executable SHA256
`6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`
and `3.12.14 (main, Dec 6 2026, 10:10:12) [GCC 14.2.0]`. It supplies missing
test data through the normal cache; no source, assertion or helper is replaced.
It is cached-fixture coverage, not successful access to the original HTTP URLs.

Fixture provenance is the upstream `https://github.com/python/pythontestdotnet.git`
repository at commit `a226968296ab3054903aa4d0b453714310ebf3e7`, retrieved using
normal Git HTTPS with inherited proxy/trust settings. No network-policy or proxy
change was made. The private manifest records each original URL, repository
path, Git blob ID, byte size and SHA256. These identify the inspected repository
bytes; no signer verification or equality with current HTTP responses is claimed.
The original CPython artifact-integrity/signer limitations remain unchanged.

The 23 files (9,181,371 bytes total) comprise fourteen maps under `www/unicode/`:
`gb-18030-2000.xml`, `EUC-CN.TXT`, `CP936.TXT`, `BIG5HKSCS-2004.TXT`, `CP932.TXT`,
`EUC-JISX0213.TXT`, `EUC-JP.TXT`, `SHIFTJIS.TXT`, `SHIFT_JISX0213.TXT`,
`CP949.TXT`, `EUC-KR.TXT`, `JOHAB.TXT`, `BIG5.TXT`, `CP950.TXT`; eight vectors
under `www/hashlib/`: `blake2b.txt`, `blake2s.txt`, `sha3_224.txt`, `sha3_256.txt`,
`sha3_384.txt`, `sha3_512.txt`, `shake_128.txt`, `shake_256.txt`; and
`www/unicode/15.0.0/NormalizationTest.txt`. The unchanged normalization test
retains its Unicode-version check. No older normalization data was substituted.
`www/unicode/15.0.0/NamedSequences.txt` is absent at this commit; its previously
skipped case remains uncovered, without using another version's file.

`support.open_urlresource` checks `Lib/test/data/<URL basename>` before requiring
`urlfetch`. The task-owned v2 cache had none of the 23 target names. The staging
wrapper used exclusive creation to add only these verified files temporarily;
it did not overwrite existing entries or modify `support.TEST_DATA_DIR`. After
the supervised run, it checked their hashes and removed only those additions.
The private `fixtures.json`, `selectors.txt`, `stage-run.py`, `run-resources.py`
and cache copies preserve the exact reproduction inputs and cleanup procedure.

The normal runner's inner command, from the frozen v2 build directory, was:

```sh
./python -E -Wd -m test -j1 -v -u network,cpu --timeout=1200 \
  --tempdir="$TMPDIR" --junit-xml="$xml" --matchfile="$selectors" \
  test_codecmaps_cn test_codecmaps_hk test_codecmaps_jp \
  test_codecmaps_kr test_codecmaps_tw test_hashlib test_unicodedata
```

`$selectors` is the archived exact list of 51 previously skipped case IDs. It
selects the three map methods (`test_errorhandle`, `test_mapping_file`,
`test_mapping_supplemental`) for each of the fourteen map classes, the eight
hash-vector cases, and `NormalizationTest.test_normalization`. `network,cpu`
satisfy the existing normalization decorators; **`urlfetch` remains disabled**.
An absent cache entry therefore cannot trigger an `open_urlresource` download.
This does not certify external-host availability or the original workflow.

Retrieve the staging wrapper and supervisor or review an equivalent before
reproduction; the inner command alone does not stage data or supply guards.
The supervisor retains 12 GiB available-memory/free-disk admission, 0.5-second
memory polling, disabled core dumps, a 1,800-second outer deadline and
owned-process-group SIGINT/30-second/SIGKILL cleanup. Staging and execution held
the repository writer lock. Reproduce the outer launch as
`flock "$writer_lock" python3 "$extra/stage-run.py"`, where `$writer_lock` is
the repository-prescribed lock and `$extra` is owned `resource-extra`. Neither
Python script acquires that lock itself; the exact original launch command is
also archived. The short temporary path and XML are task-owned.

The run exited 0 in **5.011 seconds: 51 passes, no skips/errors/failures**, all
seven selected groups completed. Counts were CN 9, HK 3, JP 15, KR 9, TW 6,
hashlib 8, normalization 1. No timeout, interruption or guard stop occurred;
minimum sampled available memory was 17,641,549,824 bytes. All 23 added cache
files were removed, the owned test temporary path was removed, and preservation
checks passed for both executable hashes, all 4,577 source files and thirteen
v2 extensions. Retain the private repository snapshot, cache copies, hashes,
selectors and logs in owned `resource-extra` until review. Rollback removes only
that directory after ownership/live-process checks and confirming the manifest's
temporary cache additions are absent; preserve earlier rehearsal artifacts.

These results supplement, rather than rewrite, the original skip ledger. The
full-suite/network failures, timezone-data mismatch, ZIP complexity failure,
Tcl guard interruption, missing named-sequence data and remaining coverage stay
open, as do successful complete-suite acceptance, original tested handoff,
H7503/H7505 exact-command controls and resolution environment, workflow
equivalence, actual-host rollout and factory 16 GiB enforcement. No systemd
scope, hard memory enforcement or runtime PASS is claimed. Parent budgets,
acceptance obligations and predecessor evidence remain preserved.

## Unicode 15.0 named-sequence fixture on frozen v2

The preceding CPython fixture-repository pin lacks `15.0.0/NamedSequences.txt`.
A separate, later rehearsal uses the versioned Unicode upstream file, without
substituting an older version or changing the test's version check. V2 retains
SHA256 `6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`
and `3.12.14 (main, Dec 6 2026, 10:10:12) [GCC 14.2.0]`.

The fixture is from `https://github.com/unicode-org/unicodetools.git` commit
`dab2709cbea876ec702b6cb150921e8e611e4891`, path
`unicodetools/data/ucd/15.0.0/NamedSequences.txt`, retrieved from the corresponding
commit-pinned `raw.githubusercontent.com` URL using normal HTTPS with inherited
proxy/trust settings. Its first line is `# NamedSequences-15.0.0.txt`; it is
20,776 bytes with 461 non-comment data rows and SHA256
`1d5202155f14841973aa540b1625f4befbde185ac77ce5aceaaaa0501a68bd66`.
The private manifest records the exact URL/download command and a locally
computed Git blob ID. No signer verification or equality with the unavailable
original HTTP response is claimed; original integrity limitations remain open.

The normal download-cache name `Lib/test/data/NamedSequences.txt` was absent.
Under the repository writer lock, the staging wrapper exclusively created it
from the verified owned copy, executed the normal runner, then checked its hash
and removed that one addition. No existing file, helper or assertion was changed.
Reproduce the outer launch as
`flock "$writer_lock" python3 "$extra/stage-run.py"`, with the prescribed writer
lock and owned `named-extra`; neither Python script acquires the lock itself.
The exact launch and cleanup receipts are archived. The inner command, from the
frozen v2 build directory, was:

```sh
./python -E -Wd -m test -j1 -v --timeout=1200 \
  --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*UnicodeNamesTest.test_named_sequences_full' test_ucn
```

All optional resources, including `urlfetch`, remain disabled. The unchanged
helper reads the validated cache first; an absent or rejected cache cannot
trigger downloading. The selected case retains the header-version check and
checks every row's lookup, rejection in `\N{...}` syntax, and absence from the
Unicode 3.2 database. The result is **one passing case**, not 461 passing tests:
exit 0 in 0.501 seconds, no skips/errors/failures. This supplements the original
skip without establishing access to `www.pythontest.net`.

The retained supervisor still requires 12 GiB available memory/free disk,
polls memory every 0.5 seconds, disables core dumps, and applies a 1,800-second
outer deadline with owned-process-group SIGINT/30-second/SIGKILL cleanup.
Retrieve it or review an equivalent; the inner command alone lacks these guards.
No timeout, interruption or guard stop occurred; minimum sampled available
memory was 17,705,435,136 bytes. The cache addition and empty test temporary path
were removed. Both executable hashes, all 4,577 source files and thirteen v2
extension hashes remained unchanged. Retain `named-extra` privately until review;
rollback removes only that directory after ownership/live-process checks and
confirming its cache addition is absent, preserving earlier artifacts.

The fixture-based named-sequence case is now exercised. The original HTTP and
workflow observations, full-suite/network failures, timezone-data mismatch,
ZIP complexity failure, Tcl interruption and other remaining coverage remain
open, together with successful complete-suite acceptance, original tested
handoff, H7503/H7505 exact-command controls and resolution environment,
workflow equivalence, actual-host rollout and factory 16 GiB enforcement.
No systemd scope, hard memory enforcement or runtime PASS is claimed. Parent
budgets, acceptance obligations and predecessor evidence remain preserved.

## Staged installation and installed-path failures on frozen v2

This later user-owned provisioning rehearsal preserves the original v2 build
and its earlier outcomes. The configured prefix was an existing empty directory,
so it was left untouched. A fresh `DESTDIR` and an independent build copy were
used instead; this does not establish a working installation at the compiled-in
prefix or on the real host.

The copy was made with `shutil.copytree(..., symlinks=True, copy_function=shutil.copy2)`
after refusing an existing destination. Every original symlink resolved within
the build tree; its relative target was preserved in the copy. A post-run audit
confirmed that 7,085 copied regular files did not share inodes with originals.
This prevents `altinstall` dependencies on `all` from rebuilding the frozen tree.
The serial dry-run install plan was inspected before execution. The actual
command, from the owned build copy, was:

```sh
make -j1 altinstall DESTDIR="$extra/destdir" COMPILEALL_OPTS=-j1
```

The supervisor refused an existing `destdir`, including a symlink. The staged
installation prefix is `$extra/destdir$configured_prefix`, where the absolute
`$configured_prefix` is the unchanged value in the v2 Makefile. All installation
destinations were under that fresh owned root. `COMPILEALL_OPTS=-j1` remained
explicit; logged compileall commands use `-j1`. Configured `ENSUREPIP=no` kept
the ensurepip branch inactive. No system package or global alias was installed.

Installation exited 0 in **30.050 seconds**, reporting 111 modules: 31 built-in,
79 shared, one not applicable, zero disabled/missing/import failures. The source
copy and staged executable retained SHA256
`6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`
and `3.12.14 (main, Dec 6 2026, 10:10:12) [GCC 14.2.0]`. An isolated-mode probe
reported `sys.prefix == sys.base_prefix ==` the staged prefix,
`sysconfig.is_python_build() == False`, and the staged standard library.
All thirteen optional-extension imports succeeded and matched original v2
extension hashes. An additional audit matched 1,801 installed `.py` files to
their frozen `Lib/` counterparts, including the regression source. These import
checks are not full functional coverage of every optional module. The retained
owned dependency overlay is still required; this is not a self-contained host
package or a reproducible-build claim.

The normal runner then executed the two previously build-tree-skipped cases:

```sh
"$staged_prefix/bin/python3.12" -E -Wd -m test -j1 -v \
  --timeout=1200 --tempdir="$TMPDIR" --junit-xml="$xml" \
  --match '*ProcessTestCase.test_executable_without_cwd' \
  --match '*ProcessTestCaseNoPoll.test_executable_without_cwd' test_subprocess
```

**Both cases failed**, exit 2 in 1.003 seconds, with no skips/errors. Their
unchanged assertions expected child exit 47 but observed 1. With deliberately
nonexistent `argv[0]` (`somethingyoudonthave`), each child's path diagnostic
selected the compiled-in prefix rather than the relocated staged prefix, then
failed to import `encodings`. `PYTHONHOME` and `PYTHONPATH` were unset in those
diagnostics. The configured prefix remained empty. This records a limitation
of this staged-path rehearsal, not proof of failure at a correctly populated
compiled-in prefix. No `PYTHONHOME` workaround, forced build predicate, assertion
change, prefix overwrite or failing-test retry was used.

The existing-prefix refusal also applies to an owned empty directory. Do not
populate the compiled-in prefix temporarily, replace it, or remove it to make
the destination appear fresh. Additive versioning does not waive this guard.
Correctly populated compiled-prefix observations are therefore deferred; both
`DESTDIR` relocation failures above remain unwaived. This restriction does not
establish installation acceptance or discharge source-validation obligations.

A separate smoke check created a fresh owned venv successfully:

```sh
"$staged_prefix/bin/python3.12" -I -m venv --copies --without-pip "$extra/venv"
```

It exited 0 in 0.501 seconds. Its executable hash and thirteen extension hashes
matched v2; its distinct `sys.prefix` was the venv and `sys.base_prefix` the
staged installation, with the staged standard library. This demonstrates
ordinary venv creation/imports only; it does not waive the two path failures.

Run each archived supervisor (`run-install.py`, `run-installed-tests.py`,
`run-venv.py`) through `flock "$writer_lock" python3 "$extra/<script>"` with the
repository-prescribed lock; exact launches and identity probes are archived.
The unchanged guards require 12 GiB available memory/free disk, poll memory
every 0.5 seconds, disable core dumps and impose a 1,800-second outer deadline
with owned-process-group SIGINT/30-second/SIGKILL cleanup. Minimum sampled
available memory was respectively 17,616,744,448, 17,638,379,520 and
17,669,074,944 bytes. No timeout, interruption or guard stop occurred. Original
v1/v2 hashes, all 4,577 source files and thirteen v2 extension hashes remained
unchanged; the existing configured prefix remained empty. Empty owned test
temporary paths were removed.

Retain the build copy, staged installation, venv and private evidence in owned
`install-extra` until review. Rollback removes only that directory after checking
ownership and live processes; leave the frozen source, dependency overlay and
pre-existing empty configured prefix untouched. Static libraries over 50 MB stay
on the VM with paths, sizes and SHA256 in the private retained-artifact manifest.

The two new regression failures remain open alongside prior full-suite/network,
timezone-data and ZIP complexity failures, Tcl interruption and uncovered cases.
Successful complete-suite acceptance, original tested handoff, artifact-integrity
and signer limitations, H7503/H7505 exact-command controls and resolution
environment, workflow equivalence, real-host rollout and factory 16 GiB enforcement
remain unfinished. No systemd scope, hard enforcement or runtime PASS is claimed.
Parent budgets, acceptance obligations and predecessor evidence remain preserved.

## GLE library discovery on frozen v2

The full v2 run skipped `test.test_ctypes.test_find.Test_OpenGL_libs.test_gle`
because `lib_gle` was unavailable. A later isolated supplement downloaded Debian
`libgle3` and `libgle3-dev`, both `3.1.2-1+b2`, using the retained authenticated
APT metadata and native `/usr/bin/apt-get download`. Their 50,560-byte and
57,444-byte archives matched the package-index SHA256 values. `dpkg-deb -x`
extracted them into a fresh owned `gle-extra/overlay`; no installation scripts,
system changes or fabricated library links were used. The development package
supplies the authentic linker entry needed by library discovery. Existing system
GL/GLU and their dependencies remain external dependencies, recorded by `ldd`.

With `$extra` naming the owned `gle-extra` directory, the archived supervisor
prepends its `overlay/usr/lib/x86_64-linux-gnu` to command-local
`LD_LIBRARY_PATH`, preserving any inherited value, and executes:

```sh
"$v2/python" -E -Wd -m test -j1 -v --timeout=1200 \
  --tempdir="$TMPDIR" --junit-xml="$extra/gle.xml" \
  --match '*Test_OpenGL_libs.test_gle' test_ctypes
```

Launch it with `flock "$writer_lock" python3 "$extra/run-gle.py"` from
`/workspace`. The ordinary runner reported **one pass, no skips/errors/failures**,
exit 0 in **1.001 seconds** measured by the supervisor. All resource flags were
disabled. The unchanged test discovers and loads the library and resolves
`gleGetJoinStyle`; it does not call that function or validate graphics rendering.
The original full-run skip remains in its ledger rather than being rewritten.

The executable remains SHA256
`6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`,
CPython `3.12.14 (main, Dec 6 2026, 10:10:12) [GCC 14.2.0]`. Post-run preservation
checks matched v1/v2 binaries, all 4,577 source files and thirteen v2 extensions.
The original 12 GiB available-memory/free-disk admission, 0.5-second memory
sampling, disabled core dumps, 1,800-second outer deadline and owned-process-group
cleanup remained in force; minimum sampled available memory was 17,629,130,752
bytes, with no guard stop or timeout. The empty test temporary directory was
removed and the compiled prefix remained empty.

Retain the owned overlay and receipts until review. Rollback removes only
`gle-extra` after ownership and live-process checks; command-local library paths
require no system rollback. This is supplementary external-library test coverage,
not signer verification of the CPython archive or installation acceptance.
Both relocated-installation failures, all earlier failures/interruption and
remaining coverage, successful complete-suite validation, original tested
handoff, H7503/H7505 exact-command/environment controls, workflow equivalence,
actual-host rollout and factory 16 GiB enforcement remain open. No parent budget,
source assertion or existing-prefix refusal changes.

## Explicit datetime timezone-resource coverage on frozen v2

The regression runner excludes `tzdata` from `-u all`. Therefore the earlier
full run's `-u all,extralargefile` did not construct `ZoneInfoCompleteTest`'s
per-zone cases, even though its `test_datetime` group completed. Installing a
`tzdata` wheel for the separate `test_zoneinfo` module does not fill this gap.

This supplement used the unchanged test's `/usr/share/zoneinfo` root read-only.
Its `tzdata.zi` identified version **2026b** and `zone.tab` listed **418 zones**.
The private before/after manifest records size and SHA256 for both metadata files
and every referenced zone file; all remained identical. No timezone file was
installed, rewritten or substituted. This is measured system-data identity,
not independent signer verification or a claim that the data matches the
separate 2020a fixture used by `test_zoneinfo`.

From the frozen v2 build, the normal runner command was:

```sh
"$v2/python" -E -Wd -m test -j1 -v -u tzdata --timeout=1200 \
  --tempdir="$TMPDIR" --junit-xml="$extra/tzdata.xml" \
  --match '*ZoneInfoTest[[]*' test_datetime
```

Here `$extra` is the owned `tzresource-extra` directory. Launch its archived
supervisor with `flock "$writer_lock" python3 "$extra/run-tzdata.py"` from
`/workspace`. The quoted filter uses `[[]` to match the literal opening bracket
in dynamically generated class names. It selects only the previously disabled
per-zone tests, not the already exercised ordinary datetime cases.

The run exited 0 in **51.699 seconds** with **2,508 passes**, no skips, failures
or errors. The XML's unique case IDs exactly match 418 zones times three methods
(`test_folds`, `test_gaps`, `test_system_transitions`) times two implementations
(`Pure` and `Fast`): 1,254 cases each. No generated case was left unexecuted in
this selection. The tests retain their source-defined transition ranges and
platform conditions; in particular, system-transition checks stop at year 2037.
A pass does not imply exhaustive validation of every historical/future instant.

The same CPython 3.12.14 v2 executable retained SHA256
`6fab864e86b0e384261b110e53b7454ecd24be58642ddbc6119e53db3b0e2302`.
Post-run checks preserved both frozen binaries, all 4,577 source files and
thirteen v2 extension hashes. Serial execution and the original 12 GiB
available-memory/free-disk admission, 0.5-second polling, disabled core dumps,
1,800-second outer deadline and owned-process cleanup remained unchanged.
Minimum sampled available memory was **17,476,489,216 bytes**; no timeout,
interruption or guard stop occurred. The empty owned temporary directory was
removed and the refused compiled prefix remained empty.

Retain `tzresource-extra` and its private receipts until review; rollback removes
only this owned directory after ownership/live-process checks. System timezone
data needs no rollback because it was only read. These additional passes do not
waive the earlier `test_zoneinfo` data-assertion failures, installed-path failures,
other regression failures or Tcl interruption. Remaining optional/platform/memory
coverage, successful complete-suite validation, original tested handoff,
artifact-integrity/signer limitations, H7503/H7505 exact-command/environment
controls, workflow equivalence, actual-host rollout and factory 16 GiB enforcement
remain open. Parent budgets, assertions and prefix guards are unchanged.

## Fresh compiled-prefix continuation (r1207)

H7759/H8340 delivered the retained original archive to this VM. The lane
independently checked 20,820,300 bytes and the recorded SHA256 before extraction.
This verifies delivered-byte integrity against the retained handoff; Python
signer verification remains absent. Neither old v1/v2 build was retained on this
VM. The preinstalled Clang-built 3.12.14 resolved `test` to an unrelated package
and could not run `python3 -I -m test --help`; it was not used for this rehearsal.

The new owned root is `/workspace/scratch/cpython-r1207-run`. Its source,
dependency overlay and compiled-in `prefix` are separate from all predecessor
paths. Guards refused existing source/prefix paths or symlinks before extraction
and installation; no predecessor empty prefix was populated or removed. The
54 pinned dependency packages listed above were downloaded using native APT,
with configuration, authenticated lists, archives and logs under this owned root.
Each package version, size and SHA256 was checked against authenticated metadata
before `dpkg-deb -x`; no packages or scripts were installed into system paths.
An initial private verification script incorrectly assumed that APT's local
archive names omit version epochs. It exited 1 before extraction; the retained
correction identifies the downloaded package and checks its version and bytes.
This setup failure supplies no test coverage.

Using the earlier overlay build commands with `root` set to this new root,
`deps="$root/deps/overlay"`, and `--prefix="$root/prefix"`, configure exited 0
in 22.067 seconds and `make -j1` exited 0 in 207.328 seconds. The build reported
111 modules: 31 built-in, 79 shared, one inapplicable, none disabled, missing or
failing import. All thirteen optional extensions absent from v1 imported here.
This is import availability, not complete functional coverage.

The build and installed executable both report
`3.12.14 (main, Dec  7 2026, 05:58:13) [GCC 14.2.0]`, SHA256
`b963c71b2f62e08baded1fedd615db24e41061a8f8f3d57841ea4e731431d3da`.
`R1207_SHA256` below denotes this exact digest, never a different executable.
Durations here are supervisor wall times. The installation ran from
`$root/Python-3.12.14`, with the destination still absent:

```sh
cd "$root/Python-3.12.14"
test ! -e "$root/prefix"
test ! -L "$root/prefix"
make -j1 altinstall COMPILEALL_OPTS=-j1
```

It exited 0 in 27.595 seconds. The installed interpreter at
`$root/prefix/bin/python3.12` reports `sys.prefix == sys.base_prefix` equal to
that compiled-in prefix and `sysconfig.is_python_build() == False`. Its thirteen
extension hashes match the source build. An audit matched 1,801 installed Python
source files, including `test/`, against archive `Lib/` files; the generated
`_sysconfigdata__linux_x86_64-linux-gnu.py` and `config-3.12-x86_64-linux-gnu/python-config.py`
are separately identified, not counted as archive matches. The owned dependency
overlay remains required; no hermeticity or binary reproducibility is claimed.

The normal runner exercised the two cases that failed in the old relocated
`DESTDIR` installation:

```sh
"$root/prefix/bin/python3.12" -E -Wd -m test -j1 -v --timeout=1200 \
  --tempdir=/workspace/scratch/cp1207-t1 \
  --junit-xml="$root/evidence/installed-path.xml" \
  --match '*ProcessTestCase.test_executable_without_cwd' \
  --match '*ProcessTestCaseNoPoll.test_executable_without_cwd' test_subprocess
```

Both passed, no skips/errors/failures, exit 0 in 0.544 seconds. Their source and
assertions were unchanged. This establishes the two observations for the new,
correctly populated compiled-in prefix; it does not repair or waive either
frozen v2 relocation failure or prove actual-host installation acceptance.

### Installed-interpreter full regression run

The normal runner discovered 492 groups. From the owned root, it ran without
test-name filters, exclusions, fail-fast or automatic reruns:

```sh
"$root/prefix/bin/python3.12" -E -Wd -m test -j1 -v \
  -u all,extralargefile,tzdata --timeout=1200 --randseed=4189813857 \
  --tempdir=/workspace/scratch/cp1207-full \
  --junit-xml="$root/evidence/full.xml"
```

The enclosing `full.py` supervisor wrapper exclusively created the short
owned temporary directory and a mode-0600 cookie authority file. It launched
owned Xvfb with dynamically allocated display, `-nolisten tcp`, authenticated
access and owned fonts. The separately downloaded `xvfb` and `xfonts-base`
versions listed above matched authenticated package metadata. Command-local
`DISPLAY`, `XAUTHORITY`, `TMPDIR`, `PKG_CONFIG_SYSROOT_DIR="$root/deps/overlay"`,
`CPYTHON_REHEARSAL_SERIAL_MAKE=1` and `PATH="$root/serial-bin:$PATH"` supplied
the display, overlay sysroot and earlier opt-in serial-make wrapper. Retrieve
the archived wrapper and reviewed supervisor, or review an equivalent, before
reproduction: the inner command alone omits these guards and setup. The actual
outer launch was:

```sh
flock "$writer_lock" python3 "$root/supervise.py" full "$root" 3600 \
  python3 "$root/full.py"
```

The run exited **2 (FAILURE)** in **1,524.644 seconds**, with these distinct
group outcomes:

| Outcome | Groups |
|---|---:|
| Passed according to the runner | 466 |
| Failed | 6 |
| Skipped | 20 |
| Timed out, interrupted, resource denied, or unaccounted | 0 |

Every discovered group has one outcome; none remains unexecuted at the group
selection level. This does not establish successful coverage of skipped cases.
The runner reported 46,923 cases, 11 failure records and 1,508 skips; XML also
records 19 errors. Passed groups can include skipped cases or consist entirely
of skips. No `-M` full-size big-memory selection was performed.

The six failed groups retain these observed signatures:

| Group | Failure/error observations |
|---|---|
| `test_robotparser` | Three boolean assertions failed in `test_basic`, `test_can_fetch`, and `test_read_404`. Same-interpreter follow-up GET probes returned 403 for both public robots URLs used by the earlier investigation. |
| `test_site` | The Python license URL failed with tunnel HTTP 403. |
| `test_urllib` | Two expected `InvalidURL` exceptions were not raised. |
| `test_urllib2` | Four redirect-encoding subtests and the no-path test failed on absolute versus relative request targets. |
| `test_urllib2net` | Seven HTTP 403 errors and one HTTP 400 error in `test_urlwithfrag`. |
| `test_urllibnet` | Ten HTTP 403 errors and `test_getcode` failed with `403 != 404`. |

The already documented four-method proxy comparison was repeated using this
unchanged installed executable and the same socket/DNS guards. The inherited
variant exited 1 with seven failure records; the cleared variant exited 0 with
four passing methods. All guard call counts were zero. Network configuration
was not bypassed or changed for external connections. This supports environment
influence on those local assertions, not a passing rerun of either full group
or the suite. All six primary group failures remain unwaived.

The 20 whole-group skips comprise the twelve platform-dependent groups listed
in the earlier source-run table, `test_ioctl` without a controlling terminal,
the five GDB groups requiring a source build, and `test_asdl_parser` and
`test_clinic` unavailable in this installed layout. Other installed-layout skips
include embedding helpers, parser-generator source and the uninstalled
`test.bat`. In `test_tools`, `test_freeze`, `test_i18n`, `test_msgfmt`,
`test_reindent` and `test_sundry` were skipped for unavailable tool directories.
Thus the installed run does not establish that the predecessor auxiliary-build
failure was repaired. Debug/build-mode, terminal, locale, service and supplemental-package
conditions also remain: examples include NIS, Tix, NumPy, `big_o`, Hypothesis,
GLE and timezone-package data. These are distinct from the thirteen successful
extension imports. The installed run exercises the actual compiled-in prefix;
predecessor source-tree results are separate observations, not replacements
for these skips.

The private parent-case ledger accounts for all 1,508 skip records: 1,500 printed
statuses, minus two nested `_test_eintr.py` statuses, plus ten curses skips whose
verbose status output was suppressed but which XML records. XML contains only
1,406 skip children: it omits nine setup skips, 92 additional subtest skips and
one empty-reason skip. It has no aggregate skip-count attribute. XML's seven
failure children omit four redirect subtests, while its root correctly records
11 failures and 19 errors. Retain the verbose log, XML and reconciled ledgers;
neither file alone is a complete case-outcome inventory.


The reviewed private supervisor is launched through the repository writer lock:
`flock "$writer_lock" python3 "$root/supervise.py" NAME CWD DEADLINE COMMAND...`.
Each launch refuses existing log/receipt paths, disables core dumps, requires
12 GiB available memory and free disk, samples memory every 0.5 seconds, and
uses a fresh process group. A guard/deadline stop sends SIGINT, waits up to 30
seconds and escalates to SIGKILL for surviving group members. Exceptions and
cleanup outcomes are retained. The guard is sampled, not hard enforcement;
children creating separate process groups require the additional ownership
check. No systemd scope on the cloud VM (H232); factory 16 GiB enforcement
remains untested. Exact scripts, logs, manifests, XML and commands stay private.

The full run recorded minimum available memory of 16,780,255,232 bytes,
no guard stop, timeout or interruption, and no live original-group survivors.
Post-run audits matched all 4,577 archive source files, 1,801 installed source
files, both executable hashes and all thirteen extension hashes. The recorded
ownership check found no live owned executable/argument-path matches or live
original-session processes; this is not proof that arbitrary descendants could
never evade attribution. The authority file was removed, and both empty test
temporary directories were removed. The small follow-up probes also exited with
no recorded survivors or guard stops.

Retain the new build, installed prefix, dependency/GUI overlays and private
receipts until review. Rollback removes only this task's new root after inspecting
ownership, checking live processes and preserving evidence separately. Static
libraries over 50 MB stay on the VM with paths, sizes and SHA256 in the private
retained-artifact manifest. Preserve the delivered original archive outside this
root. Never remove predecessor paths, system libraries or the pre-existing
interpreter as part of this rollback.

All preceding failure/skip/interruption ledgers remain intact. Successful complete
regression validation, remaining optional/platform/build-mode/memory coverage,
original tested handoff, artifact-integrity/signer limitations, H7503/H7505 exact
workflow command and resolution controls, workflow equivalence, real-host
rollout and factory resource enforcement remain open. No parent budget,
`budget_root`, `recut_kept`, assertion or existing-prefix refusal is weakened.

## Source-layout and terminal supplement to r1207

These runs supplement the installed full run without rewriting its failures or
skip ledger. The retained source-tree executable and installed executable still
have SHA256 `R1207_SHA256`.
Their resolution probes distinguish source `Lib/test/` with
`sysconfig.is_python_build() == True` from installed `prefix/lib/python3.12/test/`
with that predicate false. No source assertion or predicate was changed.

With `root=/workspace/scratch/cpython-r1207-run` and a fresh owned
`extra=/workspace/scratch/cpython-r1207-source-supplement`, the source-mode
selection ran from `$root/Python-3.12.14`:

```sh
TMPDIR=/workspace/scratch/cp1207-src \
PKG_CONFIG_SYSROOT_DIR="$root/deps/overlay" \
CPYTHON_REHEARSAL_SERIAL_MAKE=1 PATH="$root/serial-bin:$PATH" \
"$root/Python-3.12.14/python" -E -Wd -m test -j1 -v -u all \
  --timeout=1200 --randseed=4189813857 \
  --tempdir=/workspace/scratch/cp1207-src \
  --junit-xml="$extra/evidence/source-layout.xml" \
  test_asdl_parser test_clinic test_embed test_peg_generator test_tools
```

This is the inner command. The archived launch uses the existing writer lock
and reviewed `supervise.py`, copied into the fresh supplement root, with a
1,800-second deadline, 12 GiB available-memory/free-disk admission, 0.5-second
memory polling, disabled core dumps and owned-group cleanup. The temporary
path was exclusively created. All five groups passed: **380 cases reported,
four skips, no failures or errors**, exit 0 in **310.259 seconds** of supervisor
wall time. No selected group was omitted or interrupted.

The four remaining `test_embed` skips were:

| Case | Upstream reason |
|---|---|
| `InitConfigTests.test_getpath_abspath_win32` | Specific to Windows. |
| `InitConfigTests.test_init_pybuilddir_win32` | `See test_init_pybuilddir`. |
| `InitConfigTests.test_init_read_set` | Since 3.11, path calculations no longer occur on read. |
| `MiscTests.test_no_memleak` | `-X showrefcount` requires a debug build. |

The normal freeze test copied the source into its owned output directory,
cleaned only that copy, and used separate auxiliary build/install paths.
A live process/ancestry receipt recorded `/usr/bin/make -j3 -j1 COMPILEALL_OPTS=-j1`,
confirming the opt-in serial override. That new auxiliary-build pass does not
waive the predecessor's recorded failure. Parser-generator tests used bundled
wheel archives in their own temporary venv; nothing was installed into the
retained interpreter prefix. The Windows-only regrtest `test.bat` case and
unavailable GDB coverage remain open; they were not relabeled as passes.

A separate owned PTY supplied a 24-row, 80-column controlling terminal with
`TERM=xterm-256color`. The unchanged installed interpreter ran:

```sh
"$root/prefix/bin/python3.12" -E -Wd -m test --single-process -v -u all \
  --timeout=1200 --randseed=4189813857 \
  --tempdir=/workspace/scratch/cp1207-tty \
  --junit-xml="$extra/evidence/terminal.xml" test_curses test_ioctl
```

Single-process mode preserves the controlling terminal for these tests. Both
groups passed: **84 cases, zero skips/failures/errors**, exit 0 in **1.128 seconds**
of outer-supervisor wall time. This selection includes previously exercised
cases; do not add its count to earlier totals as unique new coverage.
The original ten curses skips and whole-group ioctl skip remain in the full-run
ledger, with these separate observations providing supplemental coverage.

The archived `pty-run.py` reserves fresh output paths before forking. It records
the child's PID, process group, session and terminal attachment before exec,
and validates that report in the parent.
It drains output continuously, uses a 300-second inner deadline and a 10-second
child-group SIGINT grace before SIGKILL, followed by bounded reaping. Its shorter
cleanup grace leaves room within the outer supervisor's 30-second grace on a
memory stop. The outer deadline was 600 seconds. Launch both wrappers through
`flock "$writer_lock" python3 "$extra/supervise.py" ...`; the archived commands
retain all environment, directory and deadline arguments. No deadline, guard
stop, interruption, cleanup error or live group survivor was recorded.

Minimum sampled available memory was 17,482,784,768 bytes for the source selection
and 17,924,653,056 bytes for the PTY selection. Final checks preserved all 4,577
archive source files, 1,801 installed source files, both interpreter hashes,
thirteen extension hashes and the embedding helper hash. The ownership scan
found no live owned matches; the empty source/PTY temporary directories were
removed. Retain the supplement receipts until review; rollback removes only
this new supplement directory after ownership/process checks and evidence
preservation. The retained build, installed prefix, dependency overlays and
original archive are not part of that cleanup.

These passes do not establish a successful full-suite run or workflow equivalence.
All prior failure/interruption ledgers, unresolved optional/platform/debug/memory
coverage, source/signer limitations, H7503/H7505 exact-command/environment controls,
original tested handoff and factory host rollout/resource obligations remain.
No systemd scope, hard 16 GiB enforcement, Lean proof or runtime PASS is claimed;
parent budgets, `budget_root`, `recut_kept` and refusals are unchanged.

## Installed-prefix optional-package supplement

A separate fresh, copied, no-pip venv at
`/workspace/scratch/cpython-r1207-packages/venv` exercises package-dependent
cases against the retained `cpython-r1207-run/prefix` installation. Its executable
has the same `R1207_SHA256`
SHA256 and reports `3.12.14` (build above).
The standard library and thirteen extensions resolve to that installed prefix;
this is separate coverage from the predecessor source-layout venv.

Reuse the six pinned package versions and wheel digests documented in the
earlier NumPy, property and timezone sections: NumPy 2.5.5, Hypothesis 6.111.2, attrs 26.1.0, sortedcontainers 2.4.0,
pyfakefs 6.3.2 and tzdata 2026.6. Public PyPI version metadata supplied download
URLs and sizes; each downloaded wheel matched its previously pinned SHA256 and
metadata size. Exact filenames and URLs are retained in private `wheels.json`.
These checks do not add independent signer verification.
The archived downloader, safe wheel extractor, selection wrapper and inspection
script reproduce this supplement. The extractor rejects traversal, symlinks,
`.data` relocations and existing destination files before writing; no installer
or package build script ran, and no system installation changed.

For reproduction choose a fresh task-owned root and fresh temporary directories:

```sh
pkg=/workspace/scratch/cpython-r1207-packages
base=/workspace/scratch/cpython-r1207-run/prefix
# Refuse an existing root (including dangling symlinks); preserve old evidence.
test ! -e "$pkg" && test ! -L "$pkg" || exit 1
mkdir "$pkg"
mkdir "$pkg/evidence"
"$base/bin/python3.12" -I -m venv --copies --without-pip "$pkg/venv"
# First run the selection below without wheels, then verify/extract the six
# pinned wheels into this venv only and repeat with a distinct fresh tmp/XML.
phase=baseline-clean # use enabled for the second selection
tmp="/workspace/scratch/cp1207-pkg-$phase"
xml="$pkg/evidence/$phase.xml"
mkdir "$tmp" # must not already exist
cd "$pkg"
CI=1 HYPOTHESIS_STORAGE_DIRECTORY="$pkg/hypothesis-state" \
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 TMPDIR="$tmp" \
"$pkg/venv/bin/python" -E -Wd -m test -j1 -v -u all \
  --timeout=1200 --randseed=4189813857 --tempdir="$tmp" \
  --junit-xml="$xml" --match '*test_buffers_numpy' \
  --match '*NextafterTests.*' \
  --match '*InaccessibleSysPath.test_discovery' --match '*TZDataTests.*' \
  test_pickle test_pickletools test_math_property test_importlib test_zoneinfo
```

Run from the new root under the archived supervisor and writer lock, with a
1,800-second outer deadline and the existing 12 GiB available-memory guard.
The wrapper creates each fresh temporary directory and records argv, cwd and
command-local environment. `CI=1` retains CPython's existing `slow-is-ok`
Hypothesis profile and avoids its non-CI remote historical-example cache.
The real Hypothesis package was loaded, with `max_examples=100`, no deadline and the
upstream health-check settings unchanged; its generated cases are not a proof.
`derandomize=False` means the runner seed alone does not ensure identical
Hypothesis examples on replay.
Numerical-library thread limits were one. The installed venv was not reused as
a package-free baseline after extraction.

An initial wrapper named `select.py` accidentally shadowed the standard-library
extension when the runner imported `subprocess`; it exited 1 before discovery,
with **no test coverage**. Renaming only that private harness to
`run-selection.py` fixed the launch. The failed launch receipt is retained.
The corrected baseline then reported **35 cases, all 35 skipped**, exit 0 in
**2.233 seconds**: missing packages are absent coverage, not passing cases.
With the six wheels, the same selection reported **35 cases, zero skips or
errors, 26 failure records**, exit 2 in **3.256 seconds**. Four groups passed
(six NumPy cases, two Hypothesis methods and one pyfakefs case);
`test_zoneinfo` failed. All five groups completed without timeout, interruption,
guard stop or live group survivor. Minimum sampled available memory was
17,850,503,168 bytes before packages and 17,796,091,904 bytes with packages.

The 26 timezone failures are subtest records across six methods: Python and C
`TZDataTests` each failed `test_folds_and_gaps`, `test_folds_from_utc` and
`test_unambiguous`. The other twenty timezone methods passed. The raw failure
headers are retained because XML reports 26 failures at its root but emits
zero failure child nodes; counting those children would falsely report success.
Direct `ZoneInfo.from_file` comparisons of the unchanged 2020a fixture and
installed tzdata's IANA 2026f bytes reproduced these offsets in seconds:

| Local datetime (fold) | Zone | Fixture | Package |
| --- | --- | ---: | ---: |
| 1889-01-01 00:00 (0) | America/Santiago | -16966 | -16965 |
| 1880-07-31 00:00 (0) | Europe/Dublin | -1500 | -1521 |
| 1917-03-25 01:00 (1) | Australia/Sydney | 36000 | 39600 |

This supports the existing data-version mismatch diagnosis; it does not waive
any failure. Neither fixtures, assertions, interpreter nor package versions
were changed to obtain a pass. These measurements do not retroactively change
the full-run or predecessor ledgers, and the selection is not a full-suite run.

Final checks matched all 1,787 extracted wheel files, all 4,577 archive source
files, 1,801 installed source files, both original interpreter hashes and all
thirteen extension hashes. Empty selection temporary directories were removed;
no live owned process was found. After preserving evidence and checking ownership
and processes again, rollback may remove only the new package-supplement root,
including its venv, wheel downloads and Hypothesis state. Keep the original
archive, retained source/build, installed prefix and earlier evidence separately.

All refusals remain unchanged.


## Retained-r1207 source debugger supplement

The five installed-prefix GDB skipped groups were selected against
`/workspace/scratch/cpython-r1207-run/Python-3.12.14/python`.
Identity: `R1207_SHA256`. Neither frozen-v2 nor either full-run ledger is replaced.

Fresh `/workspace/scratch/cpython-r1207-gdb` holds wrappers, receipts and
`overlay`: eight GDB pins from “Additional Tix and debugger coverage with frozen
v2”, downloaded through owned APT and authenticated sizes/SHA256, then extracted.
No Tix/system installation. `ldd` found no missing dependencies; resolved paths,
package/overlay manifests are retained.

For reproduction, refuse an existing supplement root or temporary path, extract
those verified packages into the new root, and create its command-local `bin/gdb`:

```sh
#!/bin/sh
root=/workspace/scratch/cpython-r1207-gdb/overlay
export LD_LIBRARY_PATH="$root/usr/lib/x86_64-linux-gnu${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export DEBUGINFOD_URLS=''
exec "$root/usr/bin/gdb" --data-directory="$root/usr/share/gdb" \
  -iex 'set debuginfod enabled off' "$@"
```

GDB 16.3-1 embeds **Python 3.13.5**, not tested **CPython 3.12.14**. Symbol
fetching is disabled; tests retain `-nx`/owned `python-gdb.py` safe-path settings.
No global debugger/ptrace change. From the retained source directory:

```sh
extra=/workspace/scratch/cpython-r1207-gdb
PATH="$extra/bin:$PATH" DEBUGINFOD_URLS='' TMPDIR=/workspace/scratch/cp1207-gdb \
./python -E -Wd -m test -j1 -v -u all --timeout=1200 \
  --randseed=4189813857 --tempdir=/workspace/scratch/cp1207-gdb \
  --junit-xml="$extra/evidence/regression.xml" \
  test.test_gdb.test_backtrace test.test_gdb.test_cfunction \
  test.test_gdb.test_cfunction_full test.test_gdb.test_misc \
  test.test_gdb.test_pretty_print
```

Replay requires archived `run-selection.py`/supervisor admission and cleanup,
exclusive fresh tempdir creation and exact environment/argv/cwd recording:

```sh
flock "$writer_lock" python3 "$extra/supervise.py" regression "$extra" 1800 \
  python3 "$extra/run-selection.py"
```

Five groups: **12.797 s**, exit 0, **57 cases:23 passes/34 skips**, no failures
or errors. Case/skip counts:
`test_backtrace` 5/5, `test_cfunction` 6/6, `test_cfunction_full` 6/6,
`test_misc` 13/11 and `test_pretty_print` 27/6. XML/runner agree:28 skips
require an unoptimized build; six report `' ?? ()' found in gdb output`. Group-level OK does not close those cases.
No timeout/interruption/memory stop/group survivor; minimum available
17,714,077,696 bytes under sampled12GiB guard, not hard16GiB enforcement.

A separately supervised raw `id(42)` backtrace using the same interpreter and
GDB reproduces an unresolved frame in `/lib/x86_64-linux-gnu/libc.so.6`.
The installed libc is still `2.41-12+deb13u4`, Build ID
`5e5b51f4c39af9ac589408c1dc432ba390a273cc`; the retained authenticated index
supplies `libc6-dbg=2.41-12+deb13u5`. No mismatched symbols were substituted,
and no runtime, optimization flags or assertions were changed. These 34 skips
remain unresolved rather than being relabeled as passes.

A later supervised frame inspection used this exact inner command from the same
source directory (existing guard/cleanup,120s outer deadline):

```sh
/workspace/scratch/cpython-r1207-gdb/bin/gdb --batch -nx \
 -iex 'add-auto-load-safe-path /workspace/scratch/cpython-r1207-run/Python-3.12.14/python-gdb.py' \
 -ex 'set breakpoint pending yes' -ex 'break builtin_id' -ex run -ex backtrace \
 -ex 'info sharedlibrary' -ex 'frame 17' -ex 'info frame' \
 -ex 'info symbol $pc' -ex 'x/8i $pc' --args ./python -E -S -c 'id(42)'
```

Frame17 lay inside libc's mapped range; GDB reported missing debugging information,
no symbol for `$pc`, readable instructions and a saved PC leading to
`__libc_start_main`. This neither proves correct unwinding nor closes any skip.
Exit0,3.179s; minimum available17,652,146,176bytes; no stop/group survivor.
Post-run source/build/installed preservation passed. No regression case rerun.

Before/after:4,577 source/1,801 installed files, both interpreters and13extensions
matched. Final scans found no owned debugger/interpreter; empty tempdir removed.
Retain evidence, recheck ownership/processes, then remove only this supplement;
retain original archive/source/build/prefix and other supplements/evidence.

## Retained-r1207 installed-prefix locale supplement

A fresh `/workspace/scratch/cpython-r1207-locales` root supplies locale data to
the unchanged `cpython-r1207-run/prefix/bin/python3.12` executable: identity
`R1207_SHA256`.
This separately exercises installed-prefix coverage; it does not replace the
frozen-v2 locale observations or any full-run ledger.

The `locales=2.41-12+deb13u5` source-data package matched the earlier documented
3,929,736-byte size and SHA256
`b80a4fa51108cf50410d28341bad4c95f43b776103a1f154317b610a4523a3c8`,
including the retained authenticated APT metadata. Native APT downloaded it
into owned staging and `dpkg-deb -x` extracted it without package scripts or
system installation. Existing `localedef` GLIBC `2.41-12+deb13u4` compiled the
data; no libc replacement or system locale-directory edit occurred.

The archived preparation scripts read unchanged test locale names and the
package's `SUPPORTED` list. They decompress charmaps before passing absolute
paths to serial `localedef --no-archive` calls with owned `I18NPATH` and output.
The first pass compiled 83 spellings. Encoding-qualified fallbacks retain the
same locale/modifier and encoding, normalizing only encoding case/hyphens.
A second pass compiled 21 more entries requested by `test_strptime`, including
the explicit predecessor mapping `ja_JP` to definition `ja_JP` with the
`ja_JP.EUC-JP` entry's EUC-JP charmap. That output spelling is not itself an
exact `SUPPORTED` entry. Neither `no_NO` nor `sr_YU` was invented or substituted.
The first 83 commands exited 0; the expansion reported 21 compilations and
exit 0. Preparation took 42.675 seconds plus 24.574 seconds.

Review found that the expansion mapping ledger and supervisor receipt shared
one filename. The receipt overwrote the ledger prefix; the damaged original is
preserved, and the complete original expansion ledger remains UNVERIFIABLE.
Distinct output names now prevent that collision. A separately recorded fresh
compilation of all 21 additional locales into `compiled-recheck` exited 0 in
24.555 seconds. Its 252 output files matched the tested data byte for byte.
The intact first-pass mappings, fresh verification mappings and original tested
data hashes are retained; missing historical records were not reconstructed.

With fresh temporary/XML paths for each selection, the normal runner command
from the owned supplement root was:

```sh
extra=/workspace/scratch/cpython-r1207-locales
py=/workspace/scratch/cpython-r1207-run/prefix/bin/python3.12
LOCPATH="$extra/compiled:/usr/lib/locale" LC_ALL=fr_FR.utf8 TZ=EST5EDT \
TMPDIR="$tmp" "$py" -E -Wd -m test -j1 -v -u all --timeout=1200 \
  --randseed=4189813857 --tempdir="$tmp" --junit-xml="$xml" \
  test__locale test_strptime
```

Retrieve the archived `prepare.py`, `expand.py`, `run-selection.py` and supervisor
before reproduction. Refuse an existing supplement root; the selection wrapper
exclusively creates `/workspace/scratch/cp1207-loc-<mode>` and records argv, cwd
and command-local environment. Launch each mode under the existing writer lock
and 1,800-second supervisor, for example:

```sh
flock "$writer_lock" python3 "$extra/supervise.py" enabled "$extra" 1800 \
  python3 "$extra/run-selection.py" enabled
```

The baseline mode instead used `LOCPATH=/usr/lib/locale` and `LC_ALL=C`, with the
same `TZ=EST5EDT`. It completed both groups: **62 cases, 95 skipped subtests**,
zero failures/errors, exit 0 in **1.455 seconds**. The enabled mode completed
**62 cases, six skipped subtests**, zero failures/errors, exit 0 in **1.442
seconds**. This compares the combined locale-data and `LC_ALL` environment;
it does not attribute every difference solely to the lookup path. Skips can
exceed case counts because methods contain multiple locale subtests.

The six remaining skips are `no_NO` and `sr_YU` in each of
`test_alt_digits_nl_langinfo` and `test_era_nl_langinfo`, and absent `ALT_DIGITS`
for `ar_AE.UTF-8` and `bn_IN.UTF-8`. The verbose ledger accounts for all 95/6
baseline/enabled skips; XML retains only 10/2 skip children, respectively.
A separate `ssl` mode replaces the group arguments with
`--match '*BasicSocketTests.test_cert_time_to_seconds_locale' test_ssl` under
the enabled environment. Its local timestamp conversion passed **one case,
zero skips/failures/errors**, exit 0 in **1.018 seconds**, without an external
connection. No selected group was interrupted, timed out or left unexecuted.

The existing 12 GiB available-memory/free-disk admission and memory polling
remained active; minimum sampled available memory across preparation and tests
was 17,427,521,536 bytes, with no guard stop or live group survivor. This is not
hard host memory enforcement. Final checks matched the compiled-data manifest,
all 4,577 archive source files, 1,801 installed source files, both original
interpreter hashes and thirteen extension hashes. The owned interpreter scan
found no live match, and all three empty selection temporary directories were
removed. After retaining evidence and rechecking ownership/processes, rollback
may remove only the new locale-supplement root. Its environment settings are
command-local; original archives, source/build, prefixes and other evidence stay.

The six locale skips remain unresolved.


## Retained-r1207 terminal and UUID discovery supplement

A separate owned `/workspace/scratch/cpython-r1207-terminal` rehearsal used the
unchanged installed executable `cpython-r1207-run/prefix/bin/python3.12`:
`3.12.14`, SHA256 `R1207_SHA256`.
It supplements this build's terminal/interface-discovery coverage without
rewriting predecessor or full-run ledgers or claiming a unique aggregate count.

The existing owned PTY harness was copied into the fresh supplement root and
adapted only for fresh output paths and this selection. The normal runner uses
`--single-process`, with no JUnit capture, so stdin/stdout/stderr remain attached
to the controlling terminal. As established in the earlier frozen-v2 comparison,
JUnit capture would change the stream type for several of these tests.
The inner command is:

```sh
py=/workspace/scratch/cpython-r1207-run/prefix/bin/python3.12
"$py" -E -Wd -m test --single-process -v -u all --timeout=1200 \
  --randseed=4189813857 --tempdir=/workspace/scratch/cp1207-terminal \
  --match '*PtyTests.test_input_tty*' \
  --match '*OtherFileTests.testStdin' \
  --match '*DeviceEncodingTests.test_device_encoding' \
  --match '*TermsizeTests.test_does_not_crash' \
  --match '*TermsizeTests.test_stty_match' \
  --match '*TestGetTerminalSize.test_stty_match' \
  --match '*UTF8ModeTests.test_device_encoding' \
  test_builtin test_file test_os test_shutil test_utf8_mode
```

Retrieve the archived `pty-run.py` and supervisor before reproduction; the inner
command alone does not allocate or supervise a PTY. Refuse an existing root,
receipt or temporary path. The wrapper creates the short owned temporary path,
uses `TERM=xterm-256color`, sets 24 rows by 80 columns, and drains the terminal
continuously into the private transcript. The child reports PID/group/session
and terminal attachment before exec; the parent validates that report. A
300-second inner deadline and 10-second SIGINT grace precede SIGKILL and bounded
reaping, within the outer supervisor's 600-second deadline and 30-second grace:

```sh
extra=/workspace/scratch/cpython-r1207-terminal
flock "$writer_lock" python3 "$extra/supervise.py" terminal "$extra" 600 \
  python3 "$extra/pty-run.py"
```

All five groups completed: **ten cases passed, zero skips/failures/errors**,
exit 0 in **2.060 seconds** of outer-supervisor time. Cases comprise three builtin
input, two file stdin, one OS encoding, two OS terminal-size, one shutil terminal-
size and one UTF-8 device-encoding case. The upstream `pty.py` warning about
`forkpty()` in a multithreaded process is retained in the transcript, not
suppressed; the observed run did not deadlock or time out.

The same root holds an owned extraction of `net-tools=2.10-1.3`. Its 245,436-byte
archive matched authenticated APT metadata and the earlier pinned SHA256
`e136d38b98f14c2aa1e8fc1c6d2846de6be665a2abebf227fc31984e34d93139`.
No package scripts, system installation or interface configuration ran.
The wrapper `run-uuid.py` records and launches this separate normal selection:

```sh
PATH="$extra/overlay/usr/sbin:$PATH" TMPDIR=/workspace/scratch/cp1207-uuid \
"$py" -E -Wd -m test -j1 -v -u all --timeout=1200 \
  --randseed=4189813857 --tempdir=/workspace/scratch/cp1207-uuid \
  --junit-xml="$extra/evidence/uuid.xml" --match '*test_ifconfig_getnode' test_uuid
```

Launch it through the same supervisor/writer lock with distinct `uuid` receipts
and a fresh temporary path. Both extension-enabled and extension-disabled cases
passed: **two cases, zero skips/failures/errors**, exit 0 in **1.049 seconds**.
Upstream `ifconfig` invocations only read listings; discovered interface details
remain private. Neither selection had an interrupted or unexecuted group.

Both used the existing 12 GiB available-memory/free-disk admission and memory
polling, with no guard stop, timeout or live group survivor. Minimum sampled
available memory across tool preparation and both selections was
17,857,798,144 bytes; this is not hard 16 GiB enforcement. Final checks matched
53 extracted tool files, all 4,577 archive source files, 1,801 installed source
files, both original interpreter hashes and thirteen extension hashes. PTY
cleanup reported no error; final owned-process scans were empty. Both empty
temporary directories were removed. After preserving evidence and checking
ownership/processes again, rollback removes only this new supplement root;
command-local PATH/TERM/TMPDIR need no system rollback. Retain the original
archive, source/build, installed prefix, other supplements and their evidence.

These passes do not replace full-suite failures or close other optional,
platform, debug or memory gaps.

## Retained-r1207 optional tools and environment flags

A fresh `/workspace/scratch/cpython-r1207-optional-tools` root exercised three
remaining optional-tool cases and a separate environment-flag selection with
`cpython-r1207-run/prefix/bin/python3.12`. The retained executable reports
`3.12.14`, SHA256 `R1207_SHA256`.
These are separate observations on this installation, not replacements for
predecessor/full-run ledgers or a unique aggregate coverage count.

Native APT with the retained owned configuration downloaded `tcsh=6.24.13-2`,
`libgle3=3.1.2-1+b2`, `libgle3-dev=3.1.2-1+b2` and `tix=8.4.3-14`.
All versions, sizes and SHA256 values matched authenticated package metadata
before extraction into the new root's `overlay`. No installation scripts or
system changes ran. The genuine development-package GLE links were retained;
all three packaged symlink targets were subsequently compared with their
archive entries. The separate owned Tix loader uses the previously documented
`package ifneeded` form with this root's absolute `libTix8.4.3.so.1` path;
the original package index remains unchanged.

The retained Xvfb/font archives and all 419 extracted regular files matched
before reuse. A newly launched Xvfb used dynamic display allocation, a fresh
mode-0600 authority file and `-nolisten tcp`. No prior live display was reused.
A separate loader probe recorded the actual tcsh path and loaded GLE, Tix,
Tcl/Tk and system GL library paths/hashes; that probe is not a regression case.
With `extra` naming the new root, the normal runner's inner selection was:

```sh
py=/workspace/scratch/cpython-r1207-run/prefix/bin/python3.12
PATH="$extra/overlay/usr/bin:$PATH" \
LD_LIBRARY_PATH="$extra/overlay/usr/lib/x86_64-linux-gnu${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
TCLLIBPATH="$extra/tix-loader" \
TIX_LIBRARY="$extra/overlay/usr/share/tcltk/tcl8.6/Tix8.4.3" \
"$py" -E -Wd -m test -j1 -v -u all --timeout=1200 \
  --randseed=4189813857 --tempdir=/workspace/scratch/cp1207-tools \
  --junit-xml="$extra/evidence/selection.xml" \
  --match '*BasicTest.test_special_chars_csh' \
  --match '*Test_OpenGL_libs.test_gle' --match '*TestTix.test_tix_available' \
  test_venv test_ctypes test_tix
```

Retrieve the archived `prepare.py`, `verify-gui.py`, `run-selection.py`, loader
probe and supervisor before reproduction. The inner command omits the fresh
DISPLAY/XAUTHORITY/TMPDIR and display cleanup supplied by the wrapper. Refuse
an existing supplement root or output/temporary path. The guarded outer launch
is:

```sh
flock "$writer_lock" python3 "$extra/supervise.py" selection "$extra" 1800 \
  python3 "$extra/run-selection.py"
```

All three groups completed with **three passes, zero skips/failures/errors**.
The supervised operation, including display setup and the separate loader probe,
exited 0 in **3.100 seconds**. tcsh exercises activation quoting in a temporary
venv; GLE discovers/loads the library and resolves `gleGetJoinStyle` without
calling it or rendering; Tix checks initialization, not all widgets. The loader
probe's upstream Tix deprecation warning remains in the transcript. Owned Xvfb
exited 0, the authority file was removed, and display cleanup reported no error.

A separate `run-flags.py` uses a fresh `/workspace/scratch/cp1207-flags` path
and the same serial supervisor. It removes inherited `PYTHON*` environment
entries before adding its explicit flag (none were present in this run), and
records those removed names. Its inner command intentionally omits `-E`:

```sh
TZ=EST5EDT PYTHONWARNDEFAULTENCODING=1 "$py" -Wd -X warn_default_encoding \
  -m test -j1 -v -u all --timeout=1200 --randseed=4189813857 \
  --tempdir=/workspace/scratch/cp1207-flags --junit-xml="$extra/evidence/flags.xml" \
  --match '*TestBreakpoint.test_envar_*' \
  --match '*TestSSLDebug.test_keylog_env' \
  --match '*BasicSocketTests.test_cert_time_to_seconds_timezone' \
  --match '*StrptimeTests.test_bad_timezone' --match '*TestPath.test_encoding_warnings' \
  test_builtin test_ssl test_strptime test_zipfile
```

The inherited warning flag enables the worker's ZIP warning condition; the
parent `-X` flag alone would not supply that condition. All four selected groups
completed: **ten passes, zero skips/failures/errors**, exit 0 in **2.183 seconds**.
The count includes six breakpoint methods, two SSL cases and one each for
strptime and ZIP encoding warnings. The SSL cases perform local context/timestamp
work without an external connection. Encoding warnings remain in the transcript.
Some cases overlap earlier successful observations; neither run rewrites an
original failure or skip. These command-local settings are not the unavailable
pre-gate workflow environment or its acceptance controls.

Both launches retained the existing 12 GiB available-memory/free-disk admission,
0.5-second memory polling, 1,800-second outer deadline and bounded owned-process
cleanup. Minimum sampled available memory across preparation and both selections
was 17,743,110,144 bytes; no timeout, interruption, guard stop or live group survivor
occurred. This is not hard 16 GiB enforcement. Final checks matched 241 tool
files, the packaged symlinks, 419 reused GUI files, eight loaded-library files,
all 4,577 archive source files, 1,801 installed source files, both original
interpreter hashes and thirteen extension hashes. Scans included temporary-venv,
interpreter, tool and Xvfb executable/cwd paths and found no live owned match.
Both empty temporary directories were removed. After retaining evidence and
checking ownership/processes again, rollback removes only the new supplement
root. Reused display files, original archives, source/build, installed prefix
and earlier evidence remain separate; no system configuration needs reverting.

## Retained-r1207 pinned fixture regression coverage

An isolated `/workspace/scratch/cpython-r1207-fixtures` supplement ran 52 exact
cases from the original r1207 skip ledger using the unchanged installed
`/workspace/scratch/cpython-r1207-run/prefix/bin/python3.12`
(`r1207_py` denotes this absolute executable path below):
`3.12.14`, SHA256 `R1207_SHA256`.
This extends cached-data coverage on that executable; it does not replace the
original full-suite failure or establish availability of the original HTTP URLs.

Fixture preparation reused the earlier pinned upstream identities, with fresh
retrieval over normal HTTPS and inherited trust/proxy configuration. A Git clone
of `https://github.com/python/pythontestdotnet.git` supplied the 23 paths listed
in **Cached upstream fixture coverage**, at exact commit
`a226968296ab3054903aa4d0b453714310ebf3e7`. Extract each with
`git show COMMIT:PATH`; the 23 files total 9,181,371 bytes. The separately retrieved
`https://raw.githubusercontent.com/unicode-org/unicodetools/dab2709cbea876ec702b6cb150921e8e611e4891/unicodetools/data/ucd/15.0.0/NamedSequences.txt`
matched 20,776 bytes, SHA256
`1d5202155f14841973aa540b1625f4befbde185ac77ce5aceaaaa0501a68bd66`,
header `# NamedSequences-15.0.0.txt`, and 461 noncomment rows. These are one
case's data, not 461 additional tests. Private provenance records every original
URL, repository/path, pinned commit, Git blob ID, byte count and SHA256.
Transport/content pinning establishes neither signer verification nor equality
with a current response from the original HTTP service.

Probe `test.support.TEST_DATA_DIR` with the tested executable. Here it resolved
to the installed prefix's `lib/python3.12/test/data`. With the writer lock held,
refuse every existing destination, including symlinks, and exclusively create
only the selected files under their original basenames. Do not alter the helper,
cache directory setting, fixture content or test version checks. The unchanged
helper consults this cache before requiring `urlfetch`; URL fetching was disabled
in both selections. The normalization run enabled only `network,cpu` to satisfy
its existing resource decorators. The named-sequences run enabled no optional
resources. A rejected version check may delete a cache entry, so missing or
changed entries must be recorded as preservation failures, not silently replaced.

The 51-case match file contained full IDs formed by appending each of
`test_errorhandle`, `test_mapping_file`, `test_mapping_supplemental` to these
`test.test_codecmaps_*` classes: `cn.TestGB18030Map`, `cn.TestGB2312Map`,
`cn.TestGBKMap`, `hk.TestBig5HKSCSMap`, `jp.TestCP932Map`,
`jp.TestEUCJISX0213Map`, `jp.TestEUCJPCOMPATMap`, `jp.TestSJISCOMPATMap`,
`jp.TestSJISX0213Map`, `kr.TestCP949Map`, `kr.TestEUCKRMap`, `kr.TestJOHABMap`,
`tw.TestBIG5Map`, `tw.TestCP950Map` (42 IDs). Add eight methods under
`test.test_hashlib.HashLibTestCase`: `test_blake2b_vectors`,
`test_blake2s_vectors`, `test_case_sha3_224_vector`, `test_case_sha3_256_vector`,
`test_case_sha3_384_vector`, `test_case_sha3_512_vector`,
`test_case_shake128_vector`, `test_case_shake256_vector`; finally add
`test.test_unicodedata.NormalizationTest.test_normalization`.
The separate one-case match file contained
`test.test_ucn.UnicodeNamesTest.test_named_sequences_full`.

With `py` set to the absolute executable above and `out` to a fresh owned output
directory, the normal runner commands were:

```sh
"$py" -E -Wd -m test -j1 -v -u network,cpu \
  --timeout=1200 --randseed=4189813857 --tempdir="$out/common-tmp" \
  --junit-xml="$out/evidence/common.xml" \
  --matchfile="$out/evidence/common.selectors" \
  test_codecmaps_cn test_codecmaps_hk test_codecmaps_jp test_codecmaps_kr \
  test_codecmaps_tw test_hashlib test_unicodedata
"$py" -E -Wd -m test -j1 -v \
  --timeout=1200 --randseed=4189813857 --tempdir="$out/named-tmp" \
  --junit-xml="$out/evidence/named.xml" \
  --matchfile="$out/evidence/named.selectors" test_ucn
```

The first selection passed all 51 cases in seven groups; the second passed its
one case. XML case IDs exactly matched the original-ledger selections, with zero
failures, errors or skips. Supervised elapsed times including cache staging and
cleanup were 4.270 and 1.199 seconds. Both launches used the existing serial,
12 GiB available-memory/free-disk admission, 0.5-second memory polling,
1,500-second outer deadline and bounded process-group cleanup. Minimum sampled
available memory was 17,781,010,432 bytes; no timeout, interruption, resource stop
or live group survivor occurred. This is not a hard 16 GiB enforcement result.

Preparation initially failed because its parser expected a `text` key in every
skip-ledger row. A premature runner invocation then exited before test discovery
because its match file was absent; all 23 staged cache files were verified and
removed. A parser retry found no IDs because multiline verbose records put them
in the immediately preceding line. The final selector extraction handles these
records and verifies 52 unique IDs. An initial accounting attempt also assumed
JUnit `classname` attributes, whereas CPython writes full IDs in `name`; corrected
accounting compared those full IDs. These preparation/accounting failures grant
no test coverage and do not alter the successful runs or their raw XML/logs.

After each successful selection, all added cache bytes matched their manifests
and were removed, leaving no selected cache entries or temporary directories.
Final checks matched all 4,577 archive source files, 1,801 installed source files,
both retained interpreter hashes and thirteen extension hashes. A separate
process scan found no live owned interpreter/rehearsal process. For rollback,
first stop and reap only owned processes, verify cache ownership and hashes,
remove only unchanged owned additions, and retain any unexpected entry for
investigation. After retaining private evidence, the new supplement root can be
removed independently; the original archive, source/build, installed prefix and
prior evidence remain retained. No system configuration was changed.

## Retained-r1207 descriptor-limit coverage

A fresh `/workspace/scratch/cpython-r1207-descriptors` supplement exercised the
four original r1207 descriptor-related skips on the unchanged installed
`$r1207_py`, identity
`R1207_SHA256`.
The earlier frozen-v2 observations supplied a reproducible procedure, not
coverage credit for this executable.

Each selection ran in an owned child with only its soft `RLIMIT_NOFILE` lowered.
Separate probes using the same `prlimit` invocation observed child limits
`(1024, 16384)`. The supervising parent's limits were `(16384, 16384)` both before
and after each run; the hard limit was not changed. No system configuration,
test source, assertions, descriptor numbers or helper implementations changed,
and no arbitrary inherited descriptors were closed.

With `py` set to the absolute executable above and `out` to the fresh supplement
root, the supervised inner commands were:

```sh
/usr/bin/prlimit --nofile=1024: -- "$py" -E -Wd -m test -j1 -v \
  --timeout=1200 --randseed=4189813857 --tempdir="$out/subprocess-tmp" \
  --junit-xml="$out/evidence/subprocess.xml" \
  --matchfile="$out/evidence/subprocess.selectors" test_subprocess
/usr/bin/prlimit --nofile=1024: -- "$py" -E -Wd -m test --single-process -v \
  --timeout=1200 --randseed=4189813857 --tempdir="$out/os-tmp" \
  --junit-xml="$out/evidence/os.xml" \
  --matchfile="$out/evidence/os.selectors" test_os
```

The first match file held exactly
`test.test_subprocess.ProcessTestCase.test_no_leaking` and
`test.test_subprocess.ProcessTestCaseNoPoll.test_no_leaking`; the second held
`test.test_os.FileTests.test_closerange` and
`test.test_os.TestInvalidFD.test_closerange`. All four IDs were checked against
the original skip ledger and matched exactly to the resulting XML. Both
selections passed two cases with zero skips, failures or errors. Supervised
elapsed times, including limit probes and cleanup, were 2.384 and 1.295 seconds.
No optional test resources were enabled. These are four selected case passes,
not full `test_os` or `test_subprocess` group validation.

The unchanged subprocess tests exhaust descriptors, close ten and create fifteen
subprocesses to test leakage. A child soft limit of 1024 permits reaching that
prerequisite within their existing 1,026-open attempt bound. The OS selection
uses the normal single-process runner to avoid worker communication descriptors.
Its success does not identify a particular descriptor responsible for the earlier
skips, and those original skips remain in their ledger.

Both launches retained the existing writer lock, serial execution, 12 GiB
available-memory/free-disk admission, 0.5-second memory polling, disabled core
dumps, 1,800-second outer deadline and bounded owned-process-group cleanup.
Minimum sampled available memory was 17,797,509,120 bytes; no timeout,
interruption, guard stop or live group survivor occurred. This is not hard
16 GiB enforcement. Final verification matched all 4,577 archive source files,
1,801 installed source files, both original interpreter hashes and thirteen
extension hashes. Both empty temporary directories were removed, and a separate
process scan found no live owned interpreter/rehearsal process. Retain the
private commands, limit probes, XML, logs and preservation receipts before
cleanup. Rollback removes only this new supplement root after checking ownership
and live processes; child limits end with their processes. The original archive,
source/build, installed prefix and earlier evidence remain retained.

## Retained-r1207 full-size length and optional-module cases

A fresh `/workspace/scratch/cpython-r1207-length` supplement ran seven original
r1207 skipped cases using unchanged installed executable
`$r1207_py`, identity
`R1207_SHA256`.
The earlier frozen-v2 procedure supplied an approach, not coverage credit for
this executable. The existing `dry_run=False` decorators and assertions were
preserved. `-M` permits full-size tests; it is not an allocation limit or memory
enforcement mechanism.

With `py` set to the absolute executable above, `out` to the fresh supplement
root and one exact full test ID per line in each match file, the supervised inner
commands were:

```sh
"$py" -E -Wd -m test -j1 -v -M 2.5G --timeout=1200 \
  --randseed=4189813857 --tempdir="$out/length-tmp" \
  --junit-xml="$out/evidence/length.xml" \
  --matchfile="$out/evidence/length.selectors" test_ctypes test_xml_etree_c test_os
"$py" -E -Wd -m test -j1 -v -M 4G --timeout=1200 \
  --randseed=4189813857 --tempdir="$out/sqlite-tmp" \
  --junit-xml="$out/evidence/sqlite.xml" \
  --matchfile="$out/evidence/sqlite.selectors" test_sqlite3
"$py" -E -Wd -m test -j1 -v -M 4G --timeout=1200 \
  --randseed=4189813857 --tempdir="$out/marshal-tmp" \
  --junit-xml="$out/evidence/marshal.xml" \
  --matchfile="$out/evidence/marshal.selectors" test_marshal
```

The length match file contained
`test.test_ctypes.test_arrays.ArrayTestCase.test_large_array`,
`test.test_xml_etree_c.MiscTests.test_length_overflow` and
`test.test_os.FileTests.test_large_read`. The SQLite file contained
`test.test_sqlite3.test_userfunctions.FunctionTests.test_func_return_too_large_blob`.
The marshal file contained `test.test_marshal.LargeValuesTestCase.test_bytes`,
`test.test_marshal.LargeValuesTestCase.test_str` and
`test.test_marshal.LargeValuesTestCase.test_bytearray`.
All seven IDs matched original skip records and resulting XML exactly.

| Selection | Completed cases | Outcome | Supervised seconds | Minimum sampled available bytes |
|---|---:|---|---:|---:|
| ctypes / ElementTree / OS length | 3 | Passed, zero skips/errors/failures | 6.991 | 15,914,897,408 |
| SQLite callback blob | 1 | Passed, zero skips/errors/failures | 6.922 | 16,182,317,056 |
| marshal bytes / str / bytearray | 3 | Passed, zero skips/errors/failures | 7.371 | 15,536,513,024 |

No optional test resources were enabled. The ctypes case constructs a type with
length `2**31`, not an instance that size. ElementTree allocates `2**31+100`
bytes and checks `OverflowError` from `parser.feed`. The OS case requests
`INT_MAX+10` bytes from a four-byte file and checks the short result; it is not
a multi-gigabyte file-read demonstration. SQLite checks callback blobs of
`2**31-1` and `2**31` bytes against `DataError`. Marshal checks individual
`2**31`-length values against `ValueError`. These are seven selected full-size
case passes across five groups, not full-group or complete-suite validation.

Each launch held the writer lock and retained serial execution, 12 GiB
available-memory/free-disk admission, 0.5-second memory polling, disabled core
dumps, a 1,800-second outer deadline and bounded owned-process-group cleanup.
No timeout, interruption, guard stop or live group survivor occurred. Sampled
available memory is not peak RSS or hard 16 GiB enforcement. Tcl was not retried:
its earlier guard interruption remains preserved. Other near-limit/larger
buffers, unselected bigmem, SQLite, marshal, Tcl, compression and checksum cases
remain outside this selection; missing coverage receives no passing credit.

Final verification matched all 4,577 archive source files, 1,801 installed source
files, both original interpreter hashes and thirteen extension hashes. Empty
owned temporary directories were removed, and a separate process scan found no
live owned interpreter/rehearsal process. Retain private commands, selectors,
logs, XML, resource and preservation receipts before cleanup. Rollback removes
only this new supplement root after checking ownership and live processes;
the original archive, source/build, installed prefix and earlier evidence remain
retained. No system configuration, source or assertion changed.

## Retained-r1207 bounded full-size bigmem coverage

A fresh `/workspace/scratch/cpython-r1207-bigmem` supplement used unchanged
installed executable `$r1207_py`,
identity `R1207_SHA256`.
The original r1207 full command had no `-M`: its 165 passing `test_bigmem` cases
used default dry-run sizes, not full-size coverage. The earlier frozen-v2
procedure is a reproduction reference, not evidence for this executable.

With `py` set to the absolute executable above and `out` to the fresh supplement
root, the supervised normal-runner commands were:

```sh
"$py" -E -Wd -m test -j1 -v -M 2.5G --timeout=1200 \
  --randseed=4189813857 --tempdir="$out/bounded-tmp" \
  --junit-xml="$out/evidence/bounded.xml" test_bigmem
"$py" -E -Wd -m test -j1 -v -M 3.1G --timeout=1200 \
  --randseed=4189813857 --tempdir="$out/concat-tmp" \
  --junit-xml="$out/evidence/concat.xml" \
  --matchfile="$out/evidence/concat.selectors" test_bigmem
```

The second match file contains exactly `test.test_bigmem.CLASS.test_METHOD`
for each of `BytearrayTest`, `BytesTest`, `StrTest` paired with `concat` and
`repeat` (six full IDs). No optional resources were enabled. The unchanged
`bigmemtest` passes declared sizes when `-M` is set and skips cases whose
`size * memuse` exceeds the threshold; it does not shrink them to fit. Without
`-M`, its default dry-run size is 5147. No source, helper, decorator or assertion
was changed; `-M` is not memory enforcement.

The 2.5G run reported 165 cases: **23 passes, 142 memory skips**, zero failures
or errors, exit 0 in 100.204 supervised seconds. The passes are `center`,
`ljust`, `lstrip`, `rjust`, `rstrip`, `strip`, `zfill` in all three classes,
plus `hash` in BytesTest and StrTest. Minimum sampled available memory was
15,597,793,280 bytes. The six concat/repeat decorators require
`(2**30 + 2) * 3 = 3,221,225,478` estimated bytes, six bytes above 3 GiB.
Their source paths retain an original value and a doubled result; the estimate
is not measured peak allocation. The separate 3.1G selection passed all six
without skips, failures or errors in 24.085 supervised seconds, with minimum
sampled available memory 14,473,138,176 bytes.

Together the selections establish **29 distinct full-size passing cases out of
165; 136 remain unexecuted at full size in this supplement**. The first run's
142 skips remain in its ledger; the six later passes are separately linked.
Their rounded minimum-memory reasons and counts were:
`3.0G:6`, `4.0G:80`, `4.2G:6`, `4.3G:2`, `4.8G:1`, `7.2G:1`, `8.0G:1`,
`9.0G:1`, `10.0G:1`, `12.0G:3`, `16.0G:13`, `18.0G:5`, `20.0G:2`,
`24.0G:5`, `28.0G:3`, `30.0G:2`, `32.0G:2`, `36.0G:3`, `48.0G:4`,
`53.3G:1`. Rounded messages do not prove eligibility at the displayed numeric
threshold. Private accounting retains every exact ID and skip text, matches
all 165 to the original XML and checks the six-case selection exactly. Its first
attempt raised `KeyError` on unrelated unnamed nodes in the original full XML;
the corrected parser selects named bigmem nodes and still requires all 165 IDs.
The initial script is retained. This accounting error changes no test outcome
and grants no coverage.

Both launches retained the writer lock, serial execution, 12 GiB available-memory
and free-disk admission, 0.5-second memory polling, disabled core dumps,
1,800-second outer deadlines and bounded owned-process-group cleanup. No timeout,
interruption, guard stop or live group survivor occurred. Sampled available
memory is not peak RSS or hard 16 GiB enforcement. Tcl's earlier guard
interruption remains unchanged; no Tcl or additional 4 GiB-or-higher bigmem case
was enabled here.

Final verification matched all 4,577 archive source files, 1,801 installed source
files, both original interpreter hashes and thirteen extension hashes. Empty
owned temporary directories were removed, and a separate process scan found no
live owned interpreter/rehearsal process. Retain private scripts, commands, logs,
XML, per-case accounting and integrity/resource receipts before cleanup.
Rollback removes only this supplement root after ownership/process checks;
original archives, source/build, installed prefix and earlier evidence remain
retained. No system configuration changed.

## Retained-r1207 cross-supplement skip reconciliation

The safeguards in this section apply unchanged to every retained-r1207 supplement,
including the Decimal and Lord Howe summaries below.

A private, read-only reconciliation in
`/workspace/scratch/cpython-r1207-reconcile` links the original 1,508 skip
outcomes to the retained r1207 supplements described above. It adds relationships
between existing observations, not new regression results or a replacement suite
ledger. Every original row, origin, line, raw reason and preceding context is
retained. Stable row indices prevent duplicate identities or subtests from being
collapsed. The original structural counts are 1,382 case-status records
(including ten XML-only curses records), 105 subtest records, twelve
`unittest.loader.ModuleSkipped` placeholders and nine setup skips.

The cross-reference reads seventeen supplemental runs: source-layout and its
PTY selection; package-enabled tests; locale-enabled and locale SSL tests; GDB;
terminal and UUID selections; optional tools and environment flags; common
fixtures and named sequences; both descriptor selections; and the three
full-size length/SQLite/marshal selections. Baseline-only runs are not positive
follow-ups. Bigmem full-size results remain on a separate size axis: its original
165 dry-run passes were not original skip outcomes and must not be subtracted
from this ledger. Supplement commands, executable identities, source-versus-
installed layout, dependency changes and resource limitations remain those of
their individual sections; these were not one common environment or rerun.

| Link from original skip outcome | Original records | Meaning |
|---|---:|---|
| Later exact-case pass observed | 192 | A later case observation passed; the earlier skip remains recorded |
| Later exact-case failure observed | 6 | Six package-enabled timezone methods failed; no passing credit |
| Later exact-case skip observed | 4 | Four source-layout embed cases remained skipped |
| Parent observations only | 95 | Locale subtests are linked to their parent methods, not converted into case passes |
| Descendant observations | 9 | Module placeholders link to later methods, not one-for-one replacements |
| No supplemental match | 1,202 | No matching observation in these seventeen runs; no inference of inapplicability |
| **Total** | **1,508** | Original outcomes are preserved |

The 192 later case passes are 192 distinct identities. They are conditional
observations under the recorded supplemental arrangements, not 192 waived
requirements or proof of a successful combined suite. The four later skips are
`test_getpath_abspath_win32`, `test_init_pybuilddir_win32`, `test_init_read_set`
and `test_no_memleak` under `test.test_embed`. The nine module links cover four
PEG-generator and five tools modules. Three module placeholders and all nine
setup skips have no descendant match in this selection. Ten non-locale subtest
records also have no match. Parent and descendant observations are deliberately
not counted as exact-case passes.

Six of the 95 locale subtest parameter combinations still have explicit later
skip observations: `no_NO` and `sr_YU` for both alternate digits and eras, plus
`ar_AE.UTF-8` and `bn_IN.UTF-8` for alternate digits. Reasons are retained for
both runs; a repeated parameter does not imply an unchanged reason. The other
89 lack a later skip at the same parameters, but that absence alone is not an
explicitly logged subtest pass. The locale checkpoint's unchanged iteration and
compiled-data checks remain separate evidence. Its historical expansion-ledger
gap remains UNVERIFIABLE, as previously documented.

Important format safeguards are part of the private replay:

- Eighty-two original records obtain identity from the nearest preceding verbose
  header; current-line headers accept dotted names and leading whitespace.
  Subtest suffixes beginning with either `(` or `[` remain separate.
- Package XML has 35 reported cases, six unnamed nodes and no failure children
  despite 26 failure records. Raw verbose failure headers identify six failed
  methods; they are marked as verbose-derived identities, never XML passes.
  The remaining 29 package observations are separate passing methods.
- Locale XML exposes only two skip children, while its raw log records six
  skipped subtests. Parameter suffixes in XML names are preserved while linking
  the parent method. No parent pass closes a subtest record.
- The terminal run has no XML. Ten exact passing statuses are recovered from
  its raw log, including docstring continuations and a warning-interrupted
  status, and checked against the runner's ten-case total.

The first replay attempt rejected the six unnamed package nodes with an
assertion. That script and its failure log are retained. The final script
handles them only through the verified verbose failure headers. This was an
accounting failure, not a regression failure or coverage result.

For navigation, the 1,202 unmatched records have deterministic, ordered
reason-text labels: platform/build 613; test variant 158; kernel/filesystem 109;
memory 41; external data/service 37; display/terminal 29; source layout 3;
locale 2; other preserved reasons 210. These are lexical labels whose explicit
rules are in the private script, not authoritative applicability decisions.
Every raw reason remains available, including the 210 not assigned a more
specific label. Nothing in these counts authorizes exclusions or additional
memory use.

The separate 492-group ledger still records 466 passes, six failures and twenty
skips. Eight skipped groups have later descendant observations: five GDB groups
(23 passing and 34 skipped methods in aggregate), `test_clinic` (161 passes),
`test_asdl_parser` (six passes) and `test_ioctl` (five passes). Twelve skipped
groups have no descendant match here. These links do not replace group outcomes.
The original failure ledger remains eleven failure records and nineteen error
records across the six failed groups; package timezone failures remain additional
observations, not repairs of the full run.

To reproduce, retain the original and supplemental private artifacts at their
recorded paths, retrieve the archived `reconcile.py`, and run
`python3 /workspace/scratch/cpython-r1207-reconcile/reconcile.py`. It emits
per-row links, a separate skipped-group map, summary and a 37-file input hash
manifest. Two consecutive replays produced identical output hashes; all input
hashes remained unchanged. No interpreter tests, source changes, installation
changes or host actions were performed by this reconciliation. After retaining
its evidence, rollback removes only the new reconciliation directory; the
original inputs and prior artifacts remain untouched.

Successful complete-suite validation, unresolved optional/platform/debug/memory
and external-service coverage, original tested handoff, artifact-integrity/signer
limits, H7503/H7505 exact-command positive/negative controls and resolution
environment, workflow equivalence, and factory host rollout/validation and
16 GiB enforcement remain open. No runtime PASS or Lean proof is claimed.
Parent budgets, `budget_root`, `recut_kept`, original failure/skip/interruption
ledgers and all predecessor acceptance obligations remain unchanged.

## Retained-r1207 source-layout translation tests

A fresh `/workspace/scratch/cpython-r1207-translations` supplement exercised the
three translation cases identified by the preceding reconciliation. It used the
retained source-build executable
`/workspace/scratch/cpython-r1207-run/Python-3.12.14/python`, identity
`R1207_SHA256`.
This is the original source-build layout, not a modification of the installed
prefix. The original installed-layout skips remain in their ledger.

With `py` set to that absolute executable and `out` to the fresh supplement
root, the supervised normal-runner command was:

```sh
"$py" -E -Wd -m test -j1 -v --timeout=1200 --randseed=4189813857 \
  --tempdir="$out/tmp" --junit-xml="$out/evidence/translations.xml" \
  --matchfile="$out/evidence/translations.selectors" \
  test_getopt test_optparse test_argparse
```

The match file contains exactly
`test.test_getopt.TestTranslations.test_translations`,
`test.test_optparse.TestTranslations.test_translations` and
`test.test_argparse.TestTranslations.test_translations`.
All three matched original skip identities and resulting XML exactly and passed
with zero skips, failures or errors in 2.830 supervised seconds. No optional test
resources were enabled. The unchanged helper requires the source `i18n` directory,
runs the extraction tool, checks its exit status and empty stderr, and compares
extracted message IDs against existing snapshots. No snapshot-update mode was
used, and no source, fixture, helper or assertion was changed. These passes
cover three extraction/snapshot checks, not translated-language correctness or
complete validation of the three test groups.

The launch retained the writer lock, serial execution, 12 GiB available-memory
and free-disk admission, 0.5-second memory polling, disabled core dumps,
1,800-second outer deadline and bounded owned-process-group cleanup. Minimum
sampled available memory was 17,758,048,256 bytes; no timeout, interruption,
guard stop or live group survivor occurred. This is not hard 16 GiB enforcement.
Final preservation checks matched all 4,577 archive source files (including the
existing snapshots), 1,801 installed source files, both original interpreter
hashes and thirteen extension hashes. The empty temporary directory was removed;
a separate process scan found no live owned interpreter/rehearsal process.

A fresh copy of the preceding private reconciliation adds this run without
rewriting that checkpoint. Exactly three links change from unmatched to later
case-pass observations. The new 1,508-record partition is: **195 later case
passes, six failures, four skips, 95 parent-only links, nine descendant links
and 1,199 unmatched records**. The three unmatched source-layout reason labels
are removed; every other reason-label count and all original rows remain
unchanged. Eighteen supplemental runs now supply the cross-reference, with
39 hashed inputs. Two consecutive replays produced identical output hashes,
all inputs remained unchanged, and the separate skipped-group map was
byte-identical to the preceding checkpoint. Conditional source-layout passes
are not replacements for installed-layout outcomes or a combined-suite PASS.

Retain private scripts, command, XML, logs, identity/resource receipts and the
new reconciliation before cleanup. Replay with
`python3 /workspace/scratch/cpython-r1207-translations/reconcile.py` against the
retained input paths. Rollback removes only this supplement root after checking
ownership and live processes; original archives, source/build, installed prefix,
prior reconciliation and earlier evidence remain retained. No system
configuration changed.

## Retained-r1207 command-local locale prerequisites

A fresh `/workspace/scratch/cpython-r1207-locale-flags` supplement exercised the
two remaining unmatched locale cases on unchanged installed executable
`$r1207_py`, identity
`R1207_SHA256`.
Before and after the run, all 1,248 files in the retained task-owned compiled
locale tree matched its existing final manifest. The historical locale
expansion mapping-ledger gap remains UNVERIFIABLE; these checks do not
reconstruct that missing record or change the prior provenance limitations.

The wrapper removes inherited `PYTHON*` variable names from its child environment
(none were present here), then adds only these settings:

```sh
LOCPATH=/workspace/scratch/cpython-r1207-locales/compiled:/usr/lib/locale
LC_ALL=fr_FR.utf8
PYTHONUTF8=1
```

A probe using the same installed executable and child environment observed
`LC_CTYPE=fr_FR.utf8`, filesystem encoding `utf-8`, preferred encoding `utf-8`,
`FS_NONASCII='æ'` and UTF-8 mode 1. This satisfies the unchanged tests'
prerequisites: a locale outside C and the coercion targets, plus a non-ASCII
filesystem character with matching encodings. These are command-local diagnostic
settings, not the unavailable workflow environment or system locale changes.

With `py` set to the absolute executable above and `out` to the fresh supplement
root, the supervised inner command was:

```sh
"$py" -Wd -m test -j1 -v --timeout=1200 --randseed=4189813857 \
  --tempdir="$out/tmp" --junit-xml="$out/evidence/locale-flags.xml" \
  --matchfile="$out/evidence/locale-flags.selectors" test_c_locale_coercion test_sys
```

The command deliberately omits `-E` so the explicit Python environment setting
is available to the test process and its children. The match file contains
exactly `test.test_c_locale_coercion.LocaleCoercionTests.test_PYTHONCOERCECLOCALE_set_to_one`
and `test.test_sys.SysModuleTest.test_ioencoding_nonascii`. Both passed with
zero skips, failures or errors in 3.264 supervised seconds. No optional test
resources were enabled. No helper, assertion, locale data or interpreter source
changed. These are two selected case passes, not complete-group validation.

The launch retained the writer lock, serial execution, 12 GiB available-memory
and free-disk admission, 0.5-second memory polling, disabled core dumps,
1,800-second outer deadline and bounded owned-process-group cleanup. Minimum
sampled available memory was 17,738,330,112 bytes; no timeout, interruption,
guard stop or live group survivor occurred. This is not hard 16 GiB enforcement.
Final checks also matched all 4,577 archive source files, 1,801 installed source
files, both original interpreter hashes and thirteen extension hashes. The empty
temporary directory was removed, and a separate process scan found no live
owned interpreter/rehearsal process.

A fresh reconciliation adds only these two observations, leaving preceding
checkpoints and every original row intact. The new 1,508-record partition is
**197 later case passes, six failures, four skips, 95 parent-only links, nine
descendant links and 1,197 unmatched records**. The two unmatched locale reason
labels are removed; all other label counts remain unchanged. Nineteen
supplemental runs now supply the cross-reference, with 41 hashed inputs.
Two replays produced identical output hashes, all inputs stayed unchanged,
and the separate skipped-group map remained byte-identical. The earlier locale
subtest observations and six persistent skipped parameter combinations remain
separate; these two passes do not close them or waive any original outcome.

Retain the private commands, probe, XML, logs, locale manifest, preservation
receipts and fresh reconciliation before cleanup. Replay accounting with
`python3 /workspace/scratch/cpython-r1207-locale-flags/reconcile.py` and its checks
with `python3 /workspace/scratch/cpython-r1207-locale-flags/validate.py` against
retained inputs. Rollback removes only this new root after ownership/process
checks; child environment settings end with their processes. Original archives,
source/build, installed prefix, compiled locales, prior reconciliations and
earlier evidence remain retained.

## Retained-r1207 optional ZIP complexity attempt

A fresh `/workspace/scratch/cpython-r1207-zip-complexity` venv copied the unchanged
installed r1207 executable using `-I -m venv --copies --without-pip`. Its
`venv/bin/python` retained version
`3.12.14` (build above) and SHA256
`R1207_SHA256`,
with standard library `/workspace/scratch/cpython-r1207-run/prefix/lib/python3.12`.
This is a new optional-dependency environment on the retained build; it does
not replace the earlier frozen-v2 attempt or its failure.

Fresh public PyPI retrievals matched all seven exact artifact hashes listed
in **Frozen-v2 optional ZIP complexity attempt**: big_O 0.11.0, NumPy 2.5.5,
pytest 9.2.0, iniconfig 2.3.1, packaging 26.4, pluggy 1.7.0 and Pygments 2.21.0.
Private metadata records each URL, filename, version, byte count and hash.
Six compatible wheels were checked for unsafe paths, symlinks, collisions and
unsupported `.data` layouts before extraction into this venv. The big_O source
archive used the data-safe tar filter; its setup script was inspected but not
executed. An owned `.pth` entry exposes only that unmodified source tree.
Import paths, versions and hashes are retained. No retry plugin or optional
pytest extras were added. These checks establish pinned-byte/metadata integrity,
not independent signatures or a reproducible NumPy build. No system installation
or original prefix changed.

The original r1207 ledger already records the module placeholder skipped for
missing `big_o`; that is zero executed complexity cases. No new package-free
baseline was claimed. With `extra` set to the new supplement root, the one enabled
normal-runner attempt used:

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  "$extra/venv/bin/python" -E -Wd -m test -j1 -v -u all,extralargefile \
  --timeout=1200 --randseed=4189813857 --tempdir="$extra/tmp" \
  --junit-xml="$extra/evidence/complexity.xml" \
  test.test_zipfile._path.test_complexity
```

All five test methods completed without assertion failures, case skips or errors:
`test_baseline_regex_complexity`, `test_glob_depth`, `test_glob_width`,
`test_glob_width_and_depth` and `test_implied_dirs_performance` in
`test.test_zipfile._path.test_complexity.TestComplexity`. Supervised elapsed
time including the separate import/identity probe was 3.232 seconds; the runner
reported 582 ms overall and 0.190 seconds for the five tests.

**The group was flagged `failed (env changed)`**, with `warnings.filters`
modified, even though the runner's default exit status was 0 and its final
summary said `SUCCESS`. This is not a clean group acceptance result. The raw
warning and `env_changed=1` summary are retained. A separate process importing
NumPy alone added the same four filter entries: three size-change warning
patterns and `numpy.exceptions.RankWarning`; no prior filter was removed. That
probe explains the observed filter mutation without suppressing it or changing
the test. No regression retry, fit threshold, sample count, strategy, source or
assertion change was made. The `pytest.mark.flaky` annotations supplied no retries
under this unittest runner.

The predecessor's `test_implied_dirs_performance` failure remains a failure.
This later passing observation on a different retained build does not identify
its cause, reconstruct the original fit/raw timing data, or prove an asymptotic
bound. No further timing diagnostic or pass-seeking rerun was performed here.

Preparation and execution retained serial work under the writer lock and the
existing 12 GiB available-memory/free-disk admission, 0.5-second memory polling,
disabled core dumps and bounded owned-process-group cleanup. The regression
outer deadline was 1,800 seconds. Its minimum sampled available memory was
17,728,864,256 bytes; no timeout, interruption, guard stop or live group survivor
occurred. This is not hard 16 GiB enforcement. Final verification preserved all
seven artifacts, 1,421 wheel files, 22 big_O source files, the `.pth` entry and
copied executable, together with all 4,577 archive source files, 1,801 installed
source files, both original interpreter hashes and thirteen extension hashes.
The empty temporary directory was removed; a separate process scan found no
live owned interpreter/rehearsal process.

A fresh reconciliation links just the original ZIP complexity module placeholder
to the five descendant observations, each carrying the group environment-change
flag. It does not add five exact-case passes to the original skip ledger. The
1,508-record partition is now **197 later case passes, six failures, four skips,
95 parent-only links, ten descendant links and 1,196 unmatched records**.
Twenty supplemental runs and 43 hashed inputs supply this cross-reference.
Two replays produced identical output hashes, all inputs remained unchanged,
and the separate skipped-group map was byte-identical to the preceding checkpoint.

Retain the venv, source, artifacts, raw results, import probes, manifests and
fresh reconciliation until review. Replay accounting with the archived
`reconcile.py` and `validate.py` in the new supplement root against retained
input paths. Rollback removes only this root after ownership/process checks and
private evidence retention; original archives, source/build, installed prefix,
prior reconciliations and predecessor artifacts remain separate.

The changed-environment result, predecessor complexity failure, original
full-suite/timezone failures and all skip/interruption ledgers remain recorded.


## Historical timezone-data diagnostic

One separate copied, pip-free venv used the same verified 3.12.14 binary/stdlib
and five companion pins from **Installed-prefix optional-package supplement**, with `tzdata==2020.1` (IANA `2020a`, matching the
unchanged fixture metadata). Its wheel was 337,509 bytes, SHA256
`02aa27fe896fbd4d3b530fa1c8a28602dfd890b0c1c8710f3911167c18d4b7ba`,
matching public PyPI metadata; signer verification remains open. This diagnoses
data vintage, not a deployment downgrade or current-data coverage.

In fresh owned paths, select the three methods `test_folds_and_gaps`,
`test_folds_from_utc`, `test_unambiguous` under each
`test.test_zoneinfo.test_zoneinfo.{CTZDataTests,TZDataTests}` (six full IDs):

```sh
CI=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 \
HYPOTHESIS_STORAGE_DIRECTORY="$root/hypothesis-state" TMPDIR="$tmp" \
 "$root/venv/bin/python" -E -Wd -m test -j1 -v -u all --timeout=1200 \
 --randseed=4189813857 --tempdir="$tmp" --junit-xml="$root/evidence/vintage.xml" \
 --matchfile="$root/evidence/vintage.selectors" test_zoneinfo
```

One attempt: six methods passed, zero failures/errors/skips or environment
changes, exit 0; runner 481 ms, guarded wrapper 2.424 s, minimum available memory
17,686,093,824 bytes. Existing guards applied; no timeout or surviving process.
An XML accounting `classname` KeyError was corrected to full `name`; no rerun.
All 26 current-data failure records remain unresolved; reconciliation is
unchanged and excludes these historical passes. Different paths/time also
limit causal inference. Source, binary and both package manifests still match.
Archive raw evidence before removing only this fresh root and empty temporary
directory; retain prior environments, fixtures and every acceptance obligation.

## Retained-r1207 BytesWarning prerequisite

`test.test_bytes.AssortedBytesTest.test_compare` requires
`sys.flags.bytes_warning`. One isolated selection used the retained installed
3.12.14 executable/stdlib and assertions, with `-bb`:

```sh
TMPDIR="$tmp" "$prefix/bin/python3.12" -E -bb -Wd -m test -j1 -v -u all \
 --timeout=1200 --randseed=4189813857 --tempdir="$tmp" \
 --junit-xml="$root/evidence/warning.xml" \
 --match test.test_bytes.AssortedBytesTest.test_compare test_bytes
```

Fresh owned root/temp paths and the existing serial guard were used. The single
attempt passed one method, zero failures/errors/skips or environment changes,
exit 0; runner 181 ms, wrapper 2.144 s, minimum available memory
17,740,226,560 bytes. No timeout, interruption or surviving process was observed;
the temporary directory was empty. Existing source/binary/extension/installed
stdlib preservation checks passed.

Fresh reconciliation over 21 runs/45 hashed inputs changes exactly this original
skip's link: 198 later case passes, six failures, four later skips, 95 parent-only
links, ten descendant links and 1,195 unmatched entries. All 1,508 original rows
and the separate skipped-group map remain unchanged. Historical timezone passes
remain excluded. Four source-reviewed compileall/SIGINT variant skips remain unexecuted and
unwaived; their wrappers deliberately set the skipping conditions.

Archive raw results, commands, identity/preservation, source-review and accounting
receipts before removing only this supplement root and empty temporary path.
Retain all prior inputs. Replay archived `reconcile.py` and `validate.py` against
those paths.

## Retained-r1207 full-size checksum admission

Each method allocates `4 GiB + 4` bytes. MD5's additional large copy was not attempted;
Tcl's interruption was not retried. Both use unchanged 3.12.14 binary/stdlib/assertions:

```sh
root=/workspace/scratch/cpython-r1207-checksum-large
module=binascii # or zlib
tmp=/workspace/scratch/cp1207-checksum-$module
TMPDIR="$tmp" "$prefix/bin/python3.12" -E -Wd -m test -j1 -v -u all -M 4.1G \
 --timeout=1200 --randseed=4189813857 --tempdir="$tmp" \
 --junit-xml="$root/evidence/$module.xml" \
 --match "test.test_$module.ChecksumBigBufferTestCase.test_big_buffer" "test_$module"
```

`-M 4.1G` admits the fixed size; exact `4G` would skip. An added per-launch check
required 17,716,740,100 available bytes (12 GiB + buffer + 512 MiB overhead),
retaining the existing sampled stop, serial policy and deadlines.
Zlib observed 17,713,655,808 bytes: admission refused, exit 1, 2.218 s,
no test started or XML; no retry. Binascii observed 17,734,447,104 bytes and
passed one full-size method, zero failures/errors/skips/environment changes,
exit 0; test 9.131 s, wrapper 11.093 s, minimum available 13,407,940,608 bytes.
No timeout or surviving owned process-group members; preservation passed.

Reconciliation: 22 runs/47 hashed inputs, one new case link:
199 later passes, six failures, four skips, 95 parent-only, ten descendant,
1,194 unmatched. All 1,508 originals and the skipped-group map remain unchanged;
zlib remains unexecuted. Archive admission/raw/identity/accounting receipts
before removing only this root and its empty binascii temporary path. Retain
prior inputs; replay archived `reconcile.py`/`validate.py`. **Retained-r1207 cross-supplement skip reconciliation** safeguards apply unchanged.

## Retained-r1207 search-method admission

Candidates: `test.test_bigmem.{BytesTest,StrTest}.test_{find,index,rfind,rindex}`.
Unchanged `size=2**31, memuse=2` cases have approximately `4 GiB + 24` live
payload bytes during join construction; a 512 MiB allowance is not a peak bound.
The archived `/workspace/scratch/cpython-r1207-bigmem-search/run-search.py`
selects these eight IDs for the retained interpreter's `-j1 -M 4G` runner.
Existing limits apply.

One admission observed 17,698,639,872 available bytes, below the required
17,716,740,120 (12 GiB + payload + allowance). It refused before tests:
exit 1, 2.366 s, no XML/temp path or completed cases; no retry. All eight remain
unexecuted at full size. Prior 29 full-size passes/136 remainder and skip reconciliation are unchanged. Archive receipts before removing only this new root; retain
prior inputs and all canonical safeguards.

## Retained-r1207 Decimal and Lord Howe selections

Historical inner commands, not standalone replay. Before execution substitute
fresh owned output/temp paths and use the existing supervisor; never run against
retained receipts. No optional resources enabled.

```sh
base=/workspace/scratch
py="$base/cpython-r1207-run/prefix/bin/python3.12"
for sel in decimal lord-howe; do
  if [ "$sel" = decimal ]; then
    out="$base/cpython-r1207-decimal-locale"
    tmp="$base/cp1207-decimal-locale"
    group=test_decimal
    prereq="LOCPATH=$base/cpython-r1207-locales/compiled:/usr/lib/locale"
    for c in CFormatTest PyFormatTest; do
      printf 'test.test_decimal.%s.test_wide_char_separator_decimal_point\n' "$c"
    done > "$out/evidence/decimal.selectors"
  else
    out="$base/cpython-r1207-lord-howe"
    tmp="$base/cp1207-lord-howe"
    group=test_datetime
    prereq="TZDIR=$base/cpython-r1207-packages/venv/lib/python3.12/site-packages/tzdata/zoneinfo"
    for c in Pure Fast; do
      for m in fromtimestamp timestamp; do
        printf 'test.datetimetester.TestLocalTimeDisambiguation_%s.test_%s_lord_howe\n' "$c" "$m"
      done
    done > "$out/evidence/lord-howe.selectors"
  fi
  (cd "$out" && env "$prereq" TMPDIR="$tmp" "$py" -E -Wd -m test -j1 -v \
    --timeout=1200 --randseed=4189813857 --tempdir="$tmp" \
    --junit-xml="$out/evidence/$sel.xml" \
    --matchfile="$out/evidence/$sel.selectors" "$group")
done
```

Interpreter: `R1207_SHA256`. Decimal: 2 passes, 0 skips/errors/failures/envchanges;
230 ms runner/2.849 s supervised. 1,248 locale files matched; ps_AF supplied
U+066B/U+066C. Colliding probe keys were corrected post-run to native/Python
labels; original receipts retained, no retry. Evidence: `be6a97592d2fa400d5671aeeecb25678de2fe04f`.

Lord Howe: **4 skips, 0 passes**, 232 ms/2.702 s supervised. 627 tzdata 2026.6
files matched the wheel. At 1400000000, `+1030+1030` failed the unchanged
`LHST+1030` guard. Identity verified post-run, not reconstructed pre-run.
Evidence: `018846763bac0c9f099b3bb09378f8a8a6b7ee36`.

No timeouts/owned-group survivors; empty tempdirs; source/build/installed
preservation passed. 1,508 original rows/group map preserved: 24 runs/51 inputs,
201 later passes, 6 failures, 8 skip/partial, 95 parent-only, 10 descendant, 1,188 unmatched.
Retain receipts/shared inputs; remove only owned supplement roots/tempdirs.
Environment is child-local; all canonical obligations remain open.

## Standalone Decimal operator replay

This recipe selects only the two existing wide-character separator methods
above. Repetition verifies the handoff, adds no coverage, and does not discharge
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
It is the exact retained Decimal supervisor recovered from the archive cited
above, with no changed guard, deadline, grace, admission or cleanup behavior.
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
