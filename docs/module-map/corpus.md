<!-- Generated from docs/module-map/corpus.d/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->
# The solkey corpus

`lake build SolidityCorpus` kernel-checks solkey functions at initial stores; `scripts/solkey-port.mjs` generates `Solidity/Corpus/`, restating derived `TestSuite/Report.lean` obligations as corollaries.
`./scripts/check-corpus.sh` compares verdicts with `tests/solkey/expected.tsv`; `./scripts/check-testsuite.sh` audits TestSuite rows without Lean. See `docs/corpus-parity.md`.

| Module | What it defines |
|---|---|
| `Corpus/Basic.lean` | The corpus's obligation `Diamond σ P` over the typed run (`P : Prog C [] Γ'`, `Runs`: the typed reading of `⟨ P ⟩ true` at `σ`), `corpus_decide` (`runOk`), `outcome` (how the typed run ends). |
| `Corpus/Imported.lean` | `testSuite_agrees` (the hand-written `TestSuite`'s roots are the imported one's); a scoped `⊢` obligation of no parameters at the initial state, with its source input premise proved before the program's typed run (`Obligation.Diamond`/`Box`, `runs_of_proved`, `diamond_of_proved`, `box_of_proved`). |
| `Corpus/TestSuite.lean` | Generated: each derived `TestSuite` obligation with no parameters at `Solkey.TestSuite.initState`. |
| `Corpus/SolcArrays.lean`, `Corpus/SolcControlFlow.lean`, `Corpus/SolcExpressions.lean`, `Corpus/SolcMappings.lean`, `Corpus/SolcMemory.lean`, `Corpus/SolcStructs.lean` | Generated: solkey's `solc/*.sol` suites, one `Diamond (State.init C) sol[C]{ body }` per function (`Corpus/Basic.lean`). |
