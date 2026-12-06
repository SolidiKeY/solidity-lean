# CPython 3.12.14 pre-gate provisioning

This handoff is for factory operators preparing the H6660/H7113 prerequisite
for `x3b-tests-guard-rest`. Operators own application and verification on the
actual pre-gate host. All rehearsal work is confined to this cloud VM.

## Release and verification boundary

The [official release page](https://www.python.org/downloads/release/python-31214/)
identifies CPython 3.12.14 as a source-only security release dated August 12,
2026. Its XZ source artifact is
[Python-3.12.14.tar.xz](https://www.python.org/ftp/python/3.12.14/Python-3.12.14.tar.xz),
with published SHA-256
`5c8462af5790baf43a321a1559dbe0db06d1be4300fb85fb53c40060668e548a`.
Reading this metadata alone does not verify downloaded artifact bytes or an
installed interpreter's provenance.

## Verified source bytes and remaining boundary

The direct cloud download remains denied with HTTP 403 (CONNECT tunnel failed).
Under H7543, the factory delivered the exact official XZ archive: 20,820,300
bytes. Before extracting or consuming it, this lane ran `sha256sum` locally
and obtained the published digest above, then checked an owned staging copy
with `sha256sum --check --strict`; both matched. This verifies archive bytes
against the recorded upstream HTTPS release metadata. It is not signature
verification, an installation result, or workflow-equivalence evidence.
The owned staging archive is
`/workspace/scratch/cpython-31214-source/Python-3.12.14.tar.xz`.
The source-install rehearsal follows below once its build checks finish.

On an operator-owned build machine with approved upstream access, the intended
source procedure is the following. These commands are **unexecuted guidance**;
compiler and development-library prerequisites must be checked on that machine.
Use a new, absent, user-owned prefix; never overwrite an existing install.

```sh
set -eu
work=$(mktemp -d "$HOME/cpython-31214-source.XXXXXX")
prefix="$HOME/.local/opt/cpython-3.12.14"
test ! -e "$prefix"
test ! -L "$prefix"
cd "$work"
curl --fail --location --proto '=https' --tlsv1.2 \
  https://www.python.org/ftp/python/3.12.14/Python-3.12.14.tar.xz \
  --output Python-3.12.14.tar.xz
printf '%s  %s\n' \
  5c8462af5790baf43a321a1559dbe0db06d1be4300fb85fb53c40060668e548a \
  Python-3.12.14.tar.xz | sha256sum --check --strict
# Only extract after the preceding checksum passes.
tar -xf Python-3.12.14.tar.xz
cd Python-3.12.14
./configure --prefix="$prefix" --with-ensurepip=no
make -j1
make altinstall
"$prefix/bin/python3.12" -I -c \
  'import sys; assert sys.version_info[:3] == (3,12,14); print(sys.version)'
```

The release page also links
[Sigstore metadata](https://www.python.org/ftp/python/3.12.14/Python-3.12.14.tar.xz.sigstore)
and a [GPG signature](https://www.python.org/ftp/python/3.12.14/Python-3.12.14.tar.xz.asc).
Neither was verified here. A matching SHA-256 binds bytes to the digest read
from the HTTPS release page; it is not a claim of independent signer verification.
`altinstall` supplies `python3.12`, so it must not be assumed to satisfy a
workflow invoking `python3`. Operators must arrange user-owned resolution only
after the actual workflow contract is known. Do not replace system Python.

## Isolated cloud rehearsal

Assumed: use a disposable managed CPython prefix for the resolution-only
rehearsal because official source download is blocked. This is a separate,
explicitly limited experiment, not a substitute release artifact.
The cloud has Linux x86_64, about 18,007 MiB RAM and no swap; `uv --version`
reported `0.12.23`. No systemd scope on the cloud VM (H232). The enforced
16 GiB/no-swap host pre-gate was not exercised. No real host, credentials,
private deployment data, census checker, gate implementation, or workflow was
modified or used for the resolution experiment.

From the checkout, these commands installed actual distinct patch releases
under a disposable user-owned directory, without adding global executable links:

```sh
rehearsal=/workspace/scratch/cpython-31214-rehearsal
uv python install 3.12.13 --install-dir "$rehearsal/managed" --no-bin --no-progress
uv python install 3.12.14 --install-dir "$rehearsal/managed" --no-bin --no-progress
```

Both exited 0. These are uv-managed builds from
[Astral python-build-standalone](https://github.com/astral-sh/python-build-standalone),
not python.org source archives or official Python binary installers. No upstream
source-to-binary correspondence was established. The initial cloud interpreter
also reports 3.12.14; its pre-existing installation is not provenance evidence.
A preliminary `python3 -m venv --copies --without-pip` succeeded, but shared
`sys.base_prefix` with that cloud runtime, so it is not an independent install.
The managed prefixes above are the independent resolution experiment.

Run the same diagnostic under each prefix, keeping the version assertion fixed:

```sh
probe="import platform,sys; print(platform.python_implementation(),platform.python_version()); print(sys.executable); print(sys.prefix); assert platform.python_implementation() == 'CPython' and sys.version_info[:3] == (3,12,14), 'expected exact CPython 3.12.14'"
for patch in 14 13; do
  bin="$rehearsal/managed/cpython-3.12.$patch-linux-x86_64-gnu/bin"
  if PATH="$bin:/usr/bin:/bin" python3 -I -c "$probe"; then
    status=0
  else
    status=$?
  fi
  printf 'patch=%s exit=%s\n' "$patch" "$status"
  case "$patch:$status" in 14:0|13:1) ;; *) exit 1 ;; esac
done
```

The 3.12.14 run printed `CPython 3.12.14`, its absolute executable and prefix
inside the owned `cpython-3.12.14-linux-x86_64-gnu` directory, and exited 0.
The 3.12.13 run printed `CPython 3.12.13` and its different owned prefix, then
raised `AssertionError: expected exact CPython 3.12.14` and exited 1. This
negative control uses a real different patch release, not a fabricated version
string. The probe verifies exact local resolution only; it does not execute
the census or establish that the real workflow rejects another patch release.

## Operator acceptance boundary

H7543 confirms that H7503/H7505 are authoritative: the selected unchanged
workflow command and its non-secret environment contract remain unavailable
to this lane, and workflow equivalence must remain **unverified**. The earlier
H7234/H7501 command-publication attempt is superseded and was not replayed.
The diagnostic above must not be represented as the unchanged workflow command.

The exact missing evidence is that command and environment contract, plus
observed positive and actual different-patch behavior when running it. Factory
operators own subsequent application and verification on the real host.

Before using this prerequisite, operators need all of the following evidence:

- Official source archive bytes matching the published SHA-256, before extraction.
- Successful user-owned isolated installation from those verified bytes, with
  compiler/library and architecture differences recorded.
- The unchanged workflow command resolving the exact installed CPython 3.12.14
  in the intended process environment, including any subprocess resolution.
- The same command's observed behavior with actual 3.12.13 in that environment;
  distinguish a resolver selecting 3.12.14 from a guard refusing 3.12.13.
- Factory-owned application and verification on the actual host, including its
  resource enforcement. Cloud checks grant no runtime, Lean proof, or census
  acceptance credit.

The managed binary experiment cannot establish source-build module availability,
ABI/library parity, service environment persistence, or the actual host's PATH.
Do not change a gate, checker, workflow, refusal, or version requirement to make
this prerequisite appear satisfied.

## Rollback

All PATH changes above are command-local. On return to the parent shell the
original resolution is unchanged; use `command -v python3` to check it. If an
operator instead exports a PATH, restore the saved original PATH and run
`hash -r` before checking resolution again. Stop only processes started for
this rehearsal before deleting its files.

For this cloud experiment, remove only
`/workspace/scratch/cpython-31214-rehearsal` after confirming its contents belong
to this task. It contains the managed 3.12.13/3.12.14 prefixes and preliminary
venv; removing it does not uninstall the pre-existing cloud interpreter.
Retain evidence separately. For the proposed source installation, restore PATH
first, then remove only the newly created `$HOME/.local/opt/cpython-3.12.14`
and the recorded `mktemp` source directory after inspecting them. No system
packages, global links, shell startup files, services, or workflows need reverting
because this procedure does not alter them. Real-host rollback remains the
factory operator's responsibility.
