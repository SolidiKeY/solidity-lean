#!/usr/bin/env bash
# Run under the repository writer lock when sharing a checkout with other writers.
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
cd "$repo"
# Select the pinned toolchain explicitly, even if elan has a directory override.
toolchain=$(< lean-toolchain)
lean=$(ELAN_TOOLCHAIN="$toolchain" elan which lean)
printf 'Bytecode-selection witness toolchain: %s\n' "$toolchain"
"$lean" --version

# Ignore TMPDIR: callers may point it inside the checkout. Keep the evidence for
# diagnosis, including failed runs; verify.py requires a fresh build directory.
evidence=$(mktemp -d /tmp/bytecode-selection-witnesses.XXXXXXXX)
evidence=$(realpath -- "$evidence")
case "$evidence/" in
  "$repo/"*) echo 'STOP: evidence directory must be outside the checkout' >&2; exit 1 ;;
esac
printf 'Bytecode-selection witness evidence: %s\n' "$evidence"
exec python3 -B scripts/h62/item2/audit-bytecode-selection/verify.py \
  --repo "$repo" --evidence "$evidence" --lean "$lean"
