<!-- Generated from docs/module-map/tools.d/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->
# Tools

Commands for people; they prove nothing beyond the certificates they check.
`Examples/Tools.lean` and `Examples/Verify.lean` pin their output.

| Module | What it defines |
|---|---|
| `Tools/Show.lean` | Printers over the typed state: `SVal.fmt` (a fold, `fmtFold`), `fmtStorage`/`fmtStorageLine`/`fmtRoot`, `fmtTx`, `fmtHalt`/`fmtTRes` (a `THalt`; `exhausted` prints as `diverge`), a `Repr` of `State C Γ` for `#eval`; the clauses as written (`SpecExpr.fmt`). |
| `Tools/Common.lean` | Shared plumbing: the typed generator (`TGen`, `TGen.sval`/`storage`, canonical typed storages; `#difftest`'s and `#counterexample`'s), resolving `C` / `C.f`, evaluating terms, report layout; imports `Syntax`, not the closer's `Update`. |
| `Tools/Run.lean` | `#run C.f(args) [from σ] [with msg.sender := n, …]`: the typed run from a typed state (`State C []`; fresh, `freshState`, by default), `State.withTx`/`withRoots`; `#deploy C(args) [with …]`, a deployment by `Contract.deployT` (`Semantics/Deploy.lean`); `Prog.runT`/`localAfterT`, a scoped block run typed from a typed state (`State.exampleStore`, `State.testSuiteStore`: the examples' `#eval`s). |
| `Tools/Upstream.lean` | `#upstream_batch`: bounded, checkpointed replay of scalar/canonical-prefix typed ABI vectors, raw-calldata ABI coder v2 entries through the typed lazy/eager entry decoder (`Tools/UpstreamEntry.lean`), primitive v2 decoder checks and exact external-entry failure bytes through the typed importer/interpreter; separate working, broken and blocked evidence ([solidity-upstream-tests.md](../solidity-upstream-tests.md)). |
| `Tools/UpstreamEntry.lean` | The upstream replay's bridge to `Semantics/AbiEntry.lean`: parameter shapes and locations from a declaration, and the replay plan for one raw v2 vector (`revert`, `run` on canonical bytes, `blocked`, `legacy`); access-time calldata reads guarded in the replayed body (`accessOnly`, `guardDecl`, `accessGuard__calldata`). |
| `Tools/Inspect.lean` | `#wp φ`, `#step φ` on a scoped formula (`Fml C Γ`): the scoped strategy compiled, its result quoted and printed by `Delab`; the reduction (`Fml.reduceS`) and its printer (`LFml.ppWith`, a position printed by its binder's name: `Fml.keyNames`, `keyedNames`).  The module a file inspecting the calculus imports: it brings `Tools/ProofTree.lean` and `Tools/Taclet.lean`. |
| `Tools/Taclet.lean` | `#taclet r`: a scoped rule (`Taclet`, `LeanTaclet`, `CallbackTaclet`), its solkey taclets, printed rule and soundness (`toStep`), from the tables (`RuleShapes`, `PrintedRules`); `#check_rule_text`, that every rule of the three prints as a rule line. |
| `Tools/DiffTest.lean` | `#difftest C[.f]`: the typed run against `Evm/Compile.lean`'s code on random typed storages (`diffGen`, a `TGen`); the layout as a fold over the typed value (`encodeFold`, `ReprAt` read as a function; `mapKeysFold`). |
| `Tools/Counterexample.lean` | `Fml.eval3`, a scoped formula evaluated over the typed state and the typed run with fuel (`eval3_sound` against `holds`; by the recursor, its compiled twin `eval3C`), its leading parameters bound to a witness's arguments (`Fml.peel`), a typed candidate (`Cand C`, its state `Cand.tstate`) drawn by a typed generator (`TGen.sval`) and shrunk by folds (`intsFold`, `renameFold`), an update's result (`Upd.applyV`) lifted to a typed state it lands on (`State.lift?` over a global part and the locals' values, `TEnv.liftV?`), witness search and shrinking, certificates of `¬ ⊨ᶠ` of the scoped formula at the candidate's typed state, quoted (`quoteFold`, `Cand.quote`), `#counterexample`; programs run by `Prog.runA` (counting loops in closed form); long-array candidates (`longCands`: a dynamic-array root `2^255` or `2^256 - 1` long, `lazyArray`), certified by the kernel alone (`certifyLong`: `wt(storage)` proved, `proveMembersAllB`, the body evaluated) when the ordinary search finds nothing (`refuteLong`). |
| `Tools/LazyStorage.lean` | Storages too large to write down: `SVec.rep v n` (`n` copies, unfolded only as far as read), `wt(storage)` of one proved, not evaluated (`SVec.allB_rep`, `SVal.allB_arrayOf_rep`, `SFields.allB_cons_true`, `holds_wt_of`). |
| `Tools/Verify.lean` | `#verify C[.f]`: each spec'd function proved, refuted or given up on (`gaveUp`). |
| `Tools/ProofTree.lean` | `#proof_size` measures walk/leaf sizes (moved from the PolySize example); `#proof_tree φ`, `#proof_node n φ`, `#proof_tree_json φ` on a scoped formula: solkey's view of the tree of `⊢ φ` (`ProofTree.ofFormula`); `elabCoreFormula?`, the formula a command reads. |
| `Tools/LatexTerm.lean` | Scoped terms, updates and formulas rendered from their `Expr` as LaTeX: `Options`, the `plain` and `macros` backends, the symbol table `symbols` and its check `uncovered`, `definitionKeys`, `Doc` and its line breaking (`docs/latex.md`). |
| `Tools/Latex.lean` | The scoped calculus registered with vendored LeanTeX; formulas, sequents, chains, derivations (`derivationLatex`) and declaration statements to LaTeX strings/files; the options (`latexOpt`), `#latex_definition_targets`, `#latex_chains_files` (`scripts/latex-chains.sh`). |
| `Tools/LatexSolkey.lean` | `#latex_derivation` and `#latex_obligation`: a generated derivation, a `solc_import`ed function's obligation (`scripts/latex-sol.sh`). |
| `Tools/Elementary.lean` | Bounded capture/update traces built from `Calculus/Elementary.lean`'s laws. |
| `Tools/ProgramTrace.lean` | Checked formula/chain/obligation traces with ordered read continuations: `#latex_program`, `#latex_program_file`, `#program_trace_json_file`, `ProgramTrace.generate`. |
| `Automation/H28/Chain.lean` | Bounded automation-benchmark checkpoint; typed scope and retained obligations are stated in the module. |
| `Automation/H28/Context.lean` | Bounded automation-benchmark checkpoint; typed scope and retained obligations are stated in the module. |
| `Automation/H28/Prove.lean` | Bounded automation-benchmark checkpoint; typed scope and retained obligations are stated in the module. |
| `Automation/Summary/Run.lean` | Call/callee run correspondence, including original halt, global-frame and local-frame guarantees. |
| `Automation/Summary/Sound.lean` | Direct and returned certificates establish the canonical intrinsic call-summary soundness goal. |
| `Tools/VerifierMetadata.lean` | Additive kernel facts tying each reported `postFails` index to the exact typed false postcondition clause and final run state; no source span, original-obligation or candidate association is inferred. |
| `Tools/ExecutableGoalBinding.lean` | Exact executable-goal failure at a proved same candidate; retains distinct source-values equality obligations and makes no importer transport or source-authentication claim. |
| `Tools/GoalPins/Split.lean` | Split goal pins (H2437) for goals whose single canonical tree is too large: each constant the reference `step` follows is a component digested once from its templates (shallow labels, references by name); `Split.digest` hashes the ordered component digests. Separate from `GoalPins.digest`; the spec is unchanged. |
| `Tools/GoalPins/Sha256.lean` | SHA-256 over `ByteArray`/`UInt32` for the split route, the same function as `Hashes.sha256` (checked in `Examples/GoalPins/Probe.lean`). |
| `Examples/GoalPins/Probe.lean` | Probes of `GoalPins.digest` (`tacletsPartitioned`) and `GoalPins.Split.digest` (all five finish components): each fails unless the digest is 32 bytes; the bytes are not pinned. |
| `Tools/GoalPins/Check.lean` | Executable structural, encoding and digest checker; exact correspondence with `CheckGraph`, determinism and eventual completeness for correct pins. |
| `Examples/GoalPins/Check.lean` | Concrete duplicate, malformed and clean empty pin cases consuming the checker and its exported laws. |
| `Tools/GoalPins/Decode.lean` | Row decoder and exact `DecodeGraph` characterization (`decode_exact`). |
| `Examples/GoalPins/Decode.lean` | Canonical decision and malformed row regression checks. |
| `Tools/GoalPins/EncodeTerms.lean` | Scoped canonical terms and raw observations encode; labels and trees encode when their terms and labels do. |
| `Examples/GoalPins/EncodeTerms.lean` | Concrete checks for raw term and labelled tree encoding. |
| `Tools/GoalPins/EncodeDerive.lean` | Derived goal-pin trees have encodable labels; `success_encodes` connects the root graph to encoding success. |
| `Examples/GoalPins/EncodeDerive.lean` | Successful recomputation yields a successful digest via the root graph and encoding theorem. |
| `Tools/GoalPins/Correct.lean` | Every goal-pin `Laws` field for `operations` except the stated `check_exact`, refuted by `GoalPinsUnsat.goalPinsCorrect_false`; the observed-snapshot form, and `laws_of_check_exact` (`Laws operations` from that one field). |
| `Tools/GoalPins/Laws.lean` | Executable goal-pin operations bound to the fixed `readSnapshot` route. |
| `LeanInventory/Sound.lean` | Soundness of the frozen finite abstract inventory contract, with a joint boundary-case witness; no extraction-completeness claim. |
| `Examples/LeanInventory/Sound.lean` | Axiom pin, positive soundness and refusal checks for blanket consumers, own-controls cycles, unresolved gaps, and untargeted live gaps. |
| `Docs/ProseRatio/Allowance.lean` | Floor rounding, value equivalence and minimum bounds. |
| `Docs/ProseRatio/Classification.lean` | Acceptance over all areas and inert or code-free padding. |
| `Docs/ProseRatio/Policy.lean` | Missing entries, shrink-only policy updates and ratio-preserving growth. |
| `Docs/ProseRatio.lean` | Assembles the exact `proseRatioRuleSound` laws for every decidable area type. |
| `Docs/ProseCalibrated/Allowance.lean` | Exact allowance arithmetic: rational order, componentwise minimum, numerator antitonicity, floor/boundary evaluation, equivalence invariance, and zero calibration laws over `Goals.ProseCalibrated`. |
| `Examples/Docs/ProseCalibrated/Allowance.lean` | Checks the complete public types of the seven allowance arithmetic laws and four helpers against their proved constants. |
| `Solidity/Docs/ProseCalibrated/Classification.lean` | Calibrated prose classification, exclusion, locality and lexical padding laws over the frozen model. |
| `Solidity/Docs/ProseCalibrated/Policy.lean` | Calibrated prose policy laws: acceptance decides the declarative order, rejection, unseen keys, fail-closed unavailable measurements, and the shrink, tighten and no-replacement laws. |
| `Solidity/Docs/ProseCalibrated.lean` | Assembles `prose_calibrated_ratio_rule_sound` from the allowance, classification and policy laws; checker correspondence stays a separate obligation. |
| `**/*Controls.lean` | Library membership (H627): unreachable Controls belong to the generated default-target `SolidityControls` library; reachable Controls stay in `Solidity`. `controls-classify.py --check` verifies the partition. |
| `SolidityControls.lean` | Generated default-target root for unreachable Controls (t2b-controls-root-split). CI and the axiom audit cover this library; root readers retain library classification and heartbeat baselines. `register.sh --check` and `controls-classify.py --check` verify generated membership. |
| `TrustSurface/{Pins,Extract,Closed}.lean` | Pinned policies, reflected main-theorem axiom/opaque/implementation surface, and kernel-checked finite inclusion certificate; extraction adequacy remains external. `TrustSurface/update-pins.py --check` compares baseline data. |
| `Tools/U01Telemetry.lean` | Opt-in per-worker U01 phase events and kernel submission/completion scopes; partial command-stream coverage, separate from admission, verdict and process-lifetime measurement. |

| `Tools/FastMode/Engine.lean` | Compiled JSON verdicts over exact frontend obligations, proved rule/closer execution, native open-sequent diagnostics and `#fast_export` executable definitions; no result theorem. |
| `Tools/FastMode/Meta.lean` | Compiled extended-reading tactics over exact frontend targets; detached candidate audit/discard, native open-goal diagnostics and per-function reading discovery; no final result theorem. |
| `Solidity/Automation/LeafReflection.lean` | Checked premise selection with the original leaf closer as fallback; only `some true` establishes validity, while negative candidates and failed lowering do not refute the input. |
| `Solidity/Examples/Automation/LeafReflectionKernel.lean` | Generic sound acceptance and fallback preservation consumers, plus the three candidate controls and two literal-true premise policies; no certificate composition or certificate soundness claim. |
| `Automation/SummaryCache.lean` | Proof-carrying verdict cache with exact semantic-input keys. |
| `Automation/SummaryContracts.lean` | Reusable typed function specifications and callee certificates. |
| `Automation/SummaryTests.lean` | Regression tests for cache collision, invalidation, retry and typed summary reuse. |
