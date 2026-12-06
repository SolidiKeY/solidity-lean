# CPython 3.12.14 pre-gate provisioning

This partial provisioning handoff prepares the H6660/H7113 prerequisite for
`x3b-tests-guard-rest`. Factory operators own application and verification on the
actual pre-gate host. The observations below describe the predecessor cloud
rehearsal preserved at `cd057e2363377976d39ea886042f0f40cbce0863`; they are not
a new rehearsal on the continuation VM. **Workflow equivalence remains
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
not a second independent source installation. The full CPython regression
suite was not run.

## Regression rehearsal applicability

Before reusing a retained runtime, distinguish the source-built installation
above from the cloud tooling runtime. Inspect its version, executable path,
build configuration, and the origin of its regression package:

```sh
python3 -I -c 'import sys, sysconfig, importlib.util; print(sys.version); print(sys.executable); print(sys.prefix); print(sysconfig.get_config_var("CONFIG_ARGS")); print(importlib.util.find_spec("test"))'
python3 -I -m test --help
```

On the continuation VM, the pre-existing runtime reported 3.12.14 built with
Clang 22.1.3, rather than the predecessor GCC source build. Its `test` import
resolved to an unrelated `site-packages/test/__init__.py`; the CPython standard
library regression package was absent. The runner command above exited 1
because `test.__main__` was unavailable. A matching version string and an
importable package named `test` therefore do not establish an applicable
regression installation. Do not copy a different release's tests into this
runtime or count its imports as coverage of the predecessor source build.

The predecessor staging archive, source tree, and installed prefix were absent
at their documented locations. A fresh request to the official artifact URL
returned HTTP 403 (`CONNECT tunnel failed`). The isolated source rehearsal
requires delivery of the recorded archive or restored official download access,
followed by the size and SHA-256 checks above. Signer verification remains open.
No regression test group ran in this continuation: completed groups, failing
groups, skipped groups, timed-out groups, and interrupted groups are all zero;
the entire suite is still unexecuted. This is a prerequisite failure, not a
passing empty suite. All thirteen predecessor optional-module gaps remain
unresolved; availability in another interpreter cannot close them.

After an applicable source build is available, run its normal `-m test` runner
serially from the owned build tree, preserving its executable and configuration
identity throughout investigation. Retain the full runner output outside the
public branch, including skips and unavailable optional modules, and distinguish
completed groups from any remainder if execution is bounded or interrupted.
Use only owned temporary/build paths and stop only processes started by this
rehearsal. Neither this applicability check nor subsequent cloud regression
results establish workflow equivalence or actual-host resource enforcement.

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
