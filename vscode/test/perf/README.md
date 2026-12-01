# Editor latency benchmark

Run `bash scripts/ci/editor-perf.sh` from any directory. Use the existing compiler setup (`SOLKEY_ROOT` / `SOLJSON_DIR` as supported by the LSP worker); no new package is needed.

The runner recursively opens every `.sol` under `Solidity/Examples/Benchmark` with language ID `solidity`. Lean modules and AST fixtures are not Solidity source documents. It uses the existing LSP server and byte-framed JSON-RPC over paired streams, the real compiler worker, and the actual counterexample view command with the VS Code test API mock. The injected backend supplies transport-fixture counterexamples, not proofs; wall-clock renderer and real Lean proof times are outside this benchmark.

Cold initial analysis is reported separately. Each file gets one full unrecorded feature trial, then twenty measured trials. Language queries use a resolved function call in the real AST. Diagnostics time includes incremental edit delivery, the production debounce, compilation and the resulting publication; the immediate migrated batch is ignored. Verification forces cache misses and includes real source/project/fingerprint checks, validation and publication, with zero-work injected proof. Counterexample timing includes the view's LSP queries, model tree expansion and decoration calculation. Assertions require meaningful responses, a backend invocation for every measured verify, and populated tree/decorations.

Output includes raw samples, aggregate and per-file nearest-rank p50/p95. Each file must have p95 strictly below 300 ms for every language/view feature and below 1000 ms for verification. The wrapper bounds the complete run, including startup and shutdown, below two minutes. Missing sources, missing required call targets, compiler failures, timeouts and empty responses fail.

Suggested CI step (deliberately not added to a shared workflow):

```yaml
- run: bash scripts/ci/editor-perf.sh
```
