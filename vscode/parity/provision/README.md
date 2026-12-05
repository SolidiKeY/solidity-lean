# Provisioning the paired native parity run

[`manifest.json`](manifest.json) pins every external prerequisite of the paired
native run: [`run.cjs`](../run.cjs) launching [`host.cjs`](../host.cjs) in a real
editor, with the reference steps of
[`editor-parity.yml`](../../../.github/workflows/editor-parity.yml). For each item it
records the version, URL, sha256 or git commit, and where the pin came from.
[`startup.cjs`](../startup.cjs) needs only Node and this checkout.

```sh
node vscode/parity/provision/census.cjs      # read-only; exit 0 only when ready
node vscode/parity/provision/provision.cjs   # user-local installer, then census
. "${PARITY_PREFIX:-${XDG_CACHE_HOME:-$HOME/.cache}/solidity-lean-parity}/env.sh"
xvfb-run -a node vscode/parity/run.cjs --code "$PARITY_CODE" --dafny "$PARITY_DAFNY" \
  --dafny-extension "$PARITY_DAFNY_EXTENSION" --dotnet "$PARITY_DOTNET" --output NEW_OUTPUT
```

Both scripts take `--prefix DIR`. Without it they use `$PARITY_PREFIX`, and then
`${XDG_CACHE_HOME:-~/.cache}/solidity-lean-parity`. Use `--json` for machine-readable
output.

## Prerequisites

| Item | Pin | Needed by |
|---|---|---|
| `node` | major 22 | runs `run.cjs`; becomes `solidityLean.nodePath` for the local target |
| `vscode` | VS Code 1.108.0 (commit `94e8ae2b…`), official linux-x64 archive | `run.cjs --code` |
| `dafny-extension` | `dafny-lang/ide-vscode` 3.5.4 at `1a329b12…`, after `npm ci` and `npm run compile` | `run.cjs --dafny-extension` |
| `dafny` | Dafny 4.11.0 release zip with bundled Z3 | `run.cjs --dafny` |
| `dotnet` | .NET SDK 8.0.427 with runtime 8.0.33 | `run.cjs --dotnet`; the Dafny extension checks it, and the integrated terminal runs it |
| `lean` | Lean 4.24.0 and Lake (commit `797c613e…`) | `run.cjs` records `lean --version`; the backend runs `lake env lean` |
| `solc` | SolKeY's soljson 0.8.34+commit.80d5c536 in a `SOLKEY_ROOT` layout | `SOLKEY_ROOT` for `scripts/solc-ast.mjs` |
| `xvfb` | Ubuntu 24.04 `xvfb` 2:21.1.12-1ubuntu1.9 with `xauth` and `x11-xkb-utils` | headless X display (`xvfb-run -a`) |
| `dafny-source` (optional) | `dafny-lang/dafny` at `fcb2042d…` | only `discover.cjs` and `audit.cjs --check-source` |
| `host-tools` | git, curl, tar, unzip, dpkg-deb, npm, gpgv on PATH | the installer |
| `resource-admission` | no swap, and `MemAvailable` at least `--memory-reserve-mib` (12288 by default) | admission check in `run.cjs` ([`resource-state.cjs`](../resource-state.cjs)) |
| `backend-build` (reported only) | `.lake/build/.../Solidity/Frontend/Testing.olean` | the local target's backend |

Only the census checks `node`, `host-tools`, `resource-admission` and
`backend-build`. Fixing them takes root (for example, turning swap off) or a
repository build under the writer lock (`LEAN_NUM_THREADS=1 lake build
Solidity.Frontend.Testing`). The installer does neither. The H44 bulk inventory
restore in the workflow is part of the inventory checks, not the paired run, and is
not covered here.

## Integrity

- **VS Code:** the sha256 comes from the official update API, as recorded in
  [`docs/dafny-provisioned-assets.json`](../../../docs/dafny-provisioned-assets.json).
- **soljson:** the sha256 is the one SolKeY's `build.gradle` pins.
- **.NET:** the hashes come from the `Packages` indices of
  `packages.microsoft.com` (ubuntu/22.04). The `InRelease` signature on those
  indices was verified with Microsoft's release key `BC528686…1229CF`.
- **Xvfb:** the hashes come from the Ubuntu noble indices. The `InRelease`
  signatures were verified with `ubuntu-archive-keyring`.
- **Dafny and Lean archives:** the sha256 is trust on first use. It is the hash of
  the GitHub release asset fetched on 2026-12-05, because no independent digest
  could be reached.
- **Git items:** they are pinned by their full commit id.

## Installer behaviour

- It never calls sudo, apt or `dpkg -i`. It writes only under the prefix:
  `downloads/`, `items/<id>/`, `bin/`, `env.sh` and `npm-cache/`.
- Each download is checked against its pin before use. A failed or mismatched
  download is reported, and nothing replaces it.
- Each item is built in a temporary sibling directory with a `stamp.json` and then
  moved into place. Re-running the installer skips every item the census already
  reports as version-matched.
- An elan toolchain that reports the pinned Lean commit is linked, so the archive
  is not downloaded again.
- A system Xvfb whose packages are installed at the pinned versions is used as is.
  Otherwise the pinned debs are extracted under the prefix and run through
  relocatable wrappers. The pinned Xvfb still runs its keymap compiler from the
  compiled-in `/usr/bin/xkbcomp`, and the census reports a host without it.

## Census statuses

| Status | Meaning |
|---|---|
| `version-matched` | The item is found and matches its pin. |
| `present` | The item is found but does not match its pin. For an unpinned item, it means found or satisfied. |
| `missing` | The item is not found. |

The census exits 1 when a required item is not version-matched, or, for an
unpinned item, is missing. It exits 0 otherwise. `--probe-display` also starts the
selected Xvfb on a free display for two seconds and then stops it.
