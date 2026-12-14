#!/usr/bin/env bash
# Opt-in oracle ratchet gate (or1-oracle-ratchet). Off by default: without GATE_ORACLE=1 it
# prints that it skipped and exits 0, so no existing gate changes behaviour.
#
#   GATE_ORACLE=1 bash scripts/oracle-ratchet/gate.sh        # all parts
#   GATE_ORACLE=1 ORACLE_PARTS=findings,fuzz bash scripts/oracle-ratchet/gate.sh
#
# Fetches the pinned solc 0.8.38 (sha256-checked) into .lake/soljson, installs the pinned
# EthereumJS packages, and runs scripts/oracle-ratchet/run.mjs against the committed manifest.
# Observations go to ORACLE_OUT (default: a fresh temporary directory outside the checkout).
set -euo pipefail
if [ "${GATE_ORACLE:-0}" != 1 ]; then
  echo "oracle-ratchet: skipped (set GATE_ORACLE=1 to run the solc/EVM oracle ratchet)"
  exit 0
fi
root=$(git rev-parse --show-toplevel); cd "$root"
soljson=.lake/soljson/soljson-v0.8.38+commit.1835d247.js
sum=6c74ffba0ea4cf9521e78b16052a98208770bb7677616de08ced239f4312d390
if ! echo "$sum  $soljson" | sha256sum -c - >/dev/null 2>&1; then
  mkdir -p .lake/soljson
  curl --fail --location --retry 3 -o "$soljson.part" \
    https://binaries.soliditylang.org/bin/soljson-v0.8.38+commit.1835d247.js
  echo "$sum  $soljson.part" | sha256sum -c -
  mv "$soljson.part" "$soljson"
fi
[ -d scripts/evm-reference/node_modules ] || (cd scripts/evm-reference && npm ci --no-audit --no-fund)
out=${ORACLE_OUT:-$(mktemp -d "${TMPDIR:-/tmp}/oracle-ratchet.XXXXXXXX")/run}
exec node scripts/oracle-ratchet/run.mjs --compiler "$soljson" --out "$out" \
  --parts "${ORACLE_PARTS:-findings,fuzz,upstream}" --jobs "${ORACLE_JOBS:-2}"
