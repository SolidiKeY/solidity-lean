#!/usr/bin/env bash
# Kernel-check the retained language and lowering regressions after building Solidity.
# Compile the unchanged telescope helper privately; never write fixture build products.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
export LEAN_NUM_THREADS=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/tests/h62/item2/audit-language"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -j1 --tstack=131072 -o "$work/tests/h62/item2/audit-language/FullTelescopeWitness.olean" tests/h62/item2/audit-language/FullTelescopeWitness.lean
status=0
lake env lean -j1 --tstack=131072 tests/h62/item2/audit-language/FixedPointAbiWitness.lean || status=1
lake env lean -j1 --tstack=131072 tests/h62/item2/audit-language/FixedPointLawWitness.lean || status=1
lake env lean -j1 --tstack=131072 tests/h62/item2/audit-language/FixedPointLiteralWitness.lean || status=1
lake env lean -j1 --tstack=131072 tests/h62/item2/audit-language/FixedPointStorageWitness.lean || status=1
lake env lean -j1 --tstack=131072 tests/h62/item2/audit-language/SourceCompletionWitness.lean || status=1
lake env lean -j1 --tstack=131072 tests/h62/item2/audit-language/SourceConstantWitness.lean || status=1
lake env lean -j1 --tstack=131072 tests/h62/item2/audit-language/SourceTypingWitness.lean || status=1
lake env lean -j1 --tstack=131072 tests/h62/item2/audit-language/SourceValueWitness.lean || status=1
lake env lean -j1 --tstack=131072 tests/h62/item2/audit-v07-lowering/ResultTelescopeAudit.lean || status=1
exit "$status"
