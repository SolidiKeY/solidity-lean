# Upstream Solidity 0.8.38 inputs

- **Test corpus.** `tests/upstream/solidity-0.8.38.tar.gz` preserves every pinned
  upstream test, schema and licence file; `tests/upstream/snapshot.json` records
  provenance and hashes. `node scripts/solidity-upstream.mjs verify` extracts them
  into `.lake/upstream/solidity/`. Classifier results are in
  `tests/upstream/results/` (`summary.json` names the measured model); rerun the
  adapter to measure a newer one. Solc diagnostic verdicts are reference-compiler
  checks, not Lean coverage; runtime verdicts do not test EVM code or gas. See
  [upstream tests](../../solidity-upstream-tests.md) for commands and scope.
- **Grammar.** `tests/upstream/grammar-0.8.38/` holds `SolidityParser.g4` and
  `SolidityLexer.g4` unmodified from `argotorg/solidity` tag `v0.8.38` (commit
  `1835d247de183f23e7b0e2bc4a50732af525b77c`, GPL-3.0). Their hashes are pinned in
  `docs/solidity-features.json` (`upstream.sources`);
  `scripts/check-source-grammar.mjs` checks them and the mapping in
  `Solidity/Source/Upstream.lean`.
- **Repairs and feature fixtures.** `tests/upstream/repairs/`,
  `tests/upstream/revert-power/` and `tests/upstream/step08-transient-world/`
  hold the fixtures and READMEs; support status lives in the feature documents.
