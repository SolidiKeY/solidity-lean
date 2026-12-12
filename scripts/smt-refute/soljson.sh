#!/usr/bin/env bash
# soljson.sh DIR: a minimal stand-in for a solkey checkout that corpus.mjs can
# compile with: SolKeY's pinned soljson (binaries.soliditylang.org, checked
# against the pin in vscode/test/features/testing/support.cjs) and the two
# build.gradle lines scripts/solc-ast.mjs reads. Then SOLKEY_ROOT=DIR.
set -euo pipefail
dir=${1:?usage: soljson.sh DIR}
file=soljson-v0.8.34+commit.80d5c536.js
sha=c8649f8d57f81b3244c7d2dd662efc0620d1ae296f623b347a2c616a6cfd11d8
mkdir -p "$dir/keyext.solidity.core/build/soljson"
target="$dir/keyext.solidity.core/build/soljson/$file"
[ -f "$target" ] || curl -fsSL -o "$target" "https://binaries.soliditylang.org/bin/$file"
echo "$sha  $target" | sha256sum -c --quiet
printf 'ext.soljsonFile = "%s"\next.soljsonSha256 = "%s"\n' "$file" "$sha" > "$dir/keyext.solidity.core/build.gradle"
echo "$dir"
