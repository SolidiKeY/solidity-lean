<!-- Generated from docs/module-map/language.d/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->
# language module index

Canonical descriptions and source links are in the linked fragments.

| Bridge module | What it defines |
|---|---|
| `Bridge/SolidityBridge.lean` | The bridge root: the core's notions as Mathlib's and CSLib's. |
| `Bridge/RuleCheck.lean` | `lake exe rulecheck`: the Plausible corpus of `PropertyChecks.lean`, `--seed`, `--samples`. |
| `Bridge/SolidityBridge/Checks.lean` | Boundary regressions and headline axiom audits for the package. |
| `Bridge/SolidityBridge/PropertyChecks.lean` | Plausible checks of local rules: the emitted update against the typed statement (`checkUpdateWith`), 36 named cases. |
| `Bridge/SolidityBridge/Rewriting.lean` | The strategy as a reduction system: `Fml.Steps`, `Fml.Via`, `Fml.Leads` as CSLib/Mathlib closures. |
| `Bridge/SolidityBridge/ProofTheory.lean` | `Proves` and its soundness in CSLib's proof-theory vocabulary; the Lindenbaum Boolean algebra. |
| `Bridge/SolidityBridge/ModelTheory.lean` | The Theory as a first-order structure (Mathlib model theory); compactness (`FO.finite_support`, `FO.finite_storage_support`). |
| `Bridge/SolidityBridge/ModelTheory/LowenheimSkolem.lean` | Relative compactness, upward/downward Löwenheim–Skolem, elementary-submodel preservation of closed first-order leaves. |
| `Bridge/SolidityBridge/Fresh.lean` | `Var` as CSLib's `HasFresh`. |
| `Bridge/SolidityBridge/Loop.lean` | `TLoop.run` as Mathlib's first-return map `PFun.fix`; invariant, variant and total-correctness rules independent of the core's. |
| `Bridge/SolidityBridge/LoopFixpoint.lean` | `OrderHom.lfp` of one iteration equals `PFun.fix`; well-founded total correctness. |
| `Bridge/SolidityBridge/WeakestPre.lean` | Predicate transformers of the actual modalities in Mathlib's set lattice; weakest sufficient precondition, guarded duality. |
| `Bridge/SolidityBridge/WeakestPreLaws.lean` | Lattice laws of the actual wp and of the closer's `Modality.wp` helper (`rawWp`), their relation (`wp_eq_rawWp`), and why box does not preserve top (`wp_box_top_iff`). |
| `Bridge/SolidityBridge/Arith.lean` | Umbrella of the arithmetic bridges below: every admitted operator at every width against `BitVec`/`ZMod`/`Int`. |
| `Bridge/SolidityBridge/Arith/Basic.lean`, `Bridge/SolidityBridge/Arith/Checked.lean`, `Bridge/SolidityBridge/Arith/Wrapping.lean`, `Bridge/SolidityBridge/Arith/SignedWrapping.lean`, `Bridge/SolidityBridge/Arith/NarrowWrapping.lean`, `Bridge/SolidityBridge/Arith/Division.lean`, `Bridge/SolidityBridge/Arith/NarrowDivision.lean`, `Bridge/SolidityBridge/Arith/SignedDivision.lean`, `Bridge/SolidityBridge/Arith/Comparison.lean`, `Bridge/SolidityBridge/Arith/Bitwise.lean`, `Bridge/SolidityBridge/Arith/NarrowBitwise.lean`, `Bridge/SolidityBridge/Arith/Shifts.lean`, `Bridge/SolidityBridge/Arith/NarrowShifts.lean`, `Bridge/SolidityBridge/Arith/Casts.lean`, `Bridge/SolidityBridge/Arith/Widths.lean`, `Bridge/SolidityBridge/Arith/NarrowChecked.lean`, `Bridge/SolidityBridge/Arith/OverflowGuards.lean`, `Bridge/SolidityBridge/Arith/CheckedExecution.lean`, `Bridge/SolidityBridge/Arith/Modular.lean`, `Bridge/SolidityBridge/Arith/Signature.lean`, `Bridge/SolidityBridge/Arith/Lowering.lean`, `Bridge/SolidityBridge/Arith/Power.lean` | One operator family each (`docs/bridge.md`, "Arithmetic at every width"); `Arith/Power.lean` holds the checked-power counterexamples. |
| `Bridge/SolidityBridge/Arith/WidthsSyntax.lean`, `Bridge/SolidityBridge/Arith/WidthsSignedShift.lean`, `Bridge/SolidityBridge/Arith/WidthsObstructions.lean` | Stable structural checker facts, the separate signed-right-shift path, and counterexamples to the old generic helper contracts. |
| `Bridge/SolidityBridge/Arith/LoweringObstructions.lean`, `Bridge/SolidityBridge/Arith/GuardRetentionExamples.lean` | Counterexample to the old guard-retention statement and checked flag/mode regressions for the corrected statement (`docs/bridge.md`). |
| `Bridge/SolidityBridge/Evm.lean` | The EVM fragment as a CSLib `LTS` of instruction traces; trace soundness and completeness against the compiler theorem. |
| `Bridge/SolidityBridge/CompilerSimulation.lean` | CSLib bisimulation, simulation and trace equivalence of successful program boundaries. |
| `Bridge/SolidityBridge/ExternalEvm.lean` | Numeric stack instructions against EVMYulLean's word operations and `execBinOp`. |
| `Bridge/SolidityBridge/ExternalEvm/Environment.lean` | SELFBALANCE, ADDRESS, CALLER, CALLVALUE, TIMESTAMP against EvmYul's account and transaction state. |
| `Bridge/SolidityBridge/ExternalEvm/WordOps.lean`, `Bridge/SolidityBridge/ExternalEvm/SignedOps.lean`, `Bridge/SolidityBridge/ExternalEvm/Power.lean` | Comparisons, shifts and unary words; signed comparison/division/remainder; exponentiation by squaring. |
| `Bridge/SolidityBridge/ExternalEvm/Dispatch.lean` | The core's instruction steps against `EvmYul.EVM.step` on numeric stacks. |
| `Bridge/SolidityBridge/ExternalEvm/StackOps.lean` | Legal DUP1–16 and SWAP1–16. |
| `Bridge/SolidityBridge/ExternalEvm/Obstructions.lean` | Proved disagreements (CALL, REVERT, jumps, fixed memory, symbolic slots) that rule out a one-opcode identity theorem. |
| `Bridge/SolidityBridge/ExternalEvm/Memory.lean` | Actual memory dispatch and fixed/dynamic macros; single-read stack agreement, exact paired store updates, and active-extent counterexample. The primitive/macro layer for the bounded refinement below. |
| `Bridge/SolidityBridge/ExternalEvm/MemoryBytes.lean` | Pure 32-byte encoding, conditional actual serialization and in-bounds byte write/readback/frame laws; explicit opaque allocator contract. |
| `Bridge/SolidityBridge/ExternalEvm/MemoryRefinement.lean` | Persistent preallocated numeric-cell/byte relation, all four actual core/macro simulations, independently inhabited input, composed readback and alignment controls. |
| `Bridge/SolidityBridge/ExternalEvm/MemoryComposition.lean` | Arbitrarily populated pure two-cell inputs; actual fixed/dynamic store/load program compositions, persistent postrelation, exact stack tails and nonzero-neighbor frame controls. |
| `Bridge/tests/MemoryObserve.lean` | Separate native core/upstream memory observations, driven by `scripts/check-external-memory.sh` with the verbatim pinned allocator; does not prove its contract. |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/CodeLayout.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/LayoutChecks.lean` | Typed forward-label resolution, checked raw-byte layouts and offset/refusal controls; execution refinement remains separate. |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/Control.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/Loop.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/ControlChecks.lean` | Actual local jump macros/fetched traces, paired observations, driver refusal controls and constant-loop counted prefixes; composed simulation is in the modules below. |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/Composition.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/Structured.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/Placement.lean` | Typed source-boundary/frame and placed-code relations; general conditional sequence/branch/nested-loop fetched-run simulation and unbounded loop prefixes under explicit decoder/layout certificates. |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/CompositionChecks.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/StackLoopChecks.lean` | Inhabited relocated branch and variable-length stack-consuming loop certificates, kernel simulation proofs, paired source/target and scanner/driver controls. |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/Static.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/StaticLoop.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/Automatic.lean` | Finite typed layout checks and automatic recursive execution certificates for accepted placed control-flow images. |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/Scanner.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/Scanned.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/Linked.lean` | Actual parse/next-PC scanner certificates, recursive target membership and linked checked images; no opaque D_J equality assumed. |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/Driver.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/AutoChecks.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/LinkedChecks.lean` | Charged X prefix refinement under checked finite readiness, exact terminal JD/STOP relation, kernel-inhabited automatic loop/scanner/readiness and actual X observations/refusals. |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/Termination.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/PureFetched.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/TerminationChecks.lean` | Checked final JD/STOP placement and gates, exact charged prefix endpoints, source-related X success and inhabited general proof-path controls. |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeTrace.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeComposition.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeLocal.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeStructured.lean` | Actual scanner-safe fetched microsteps, source sequence/branch/loop composition and recursive consumption of stored ScannedCode memberships. |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/ResourceReady.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeFetched.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/ResourceChecks.lean` | Original driver gates from resource-only readiness plus compiler-derived destination safety; actual X success and finite safety/resource controls. |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/NestedDivergence.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeDivergence.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/NestedDivergenceChecks.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeDivergenceChecks.lean` | Source divergence witnesses and unbounded scanner-safe fetched prefixes through conditions, bodies, sequence prefixes and finite earlier outer turns; automatic nested certificate and later-entry controls. |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/LayoutFacts.lean` | Uniqueness of typed image data and raw-validator acceptance of already proved images; no semantic admission completeness claim. |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/PopChecks.lean` | Automatic certified PUSH/POP/PUSH success, safe atomic POP witness and exact empty-stack source/fetched/driver underflow controls. |
| `Bridge/SolidityBridge/Adversary.lean` | An independent adversary LTS at a payment boundary; `holdsC_iff_all_policies`, `holdsC_iff_all_callees`. |
| `Bridge/SolidityBridge/AdversaryPolicy.lean` | A fixed operational callee has exactly the outcomes of its reachable return policy. |
| `Bridge/SolidityBridge/CallbackTrace.lean` | Completed callback outcomes as observable traces; weak/strong trace equivalence and bisimulation preserve the callback modality. |
| `Bridge/SolidityBridge/CallbackModalTrace.lean` | Trace/bisimulation invariance of every framed callback modality (an adapter over `ExecP`/`ExecF`). |
| `Bridge/SolidityBridge/Loom.lean` | Loom's exception algebra with the actual modal halt policy, equality to `afterRunTR` and the existing bridge WP, and bind inherited from `wp_comp`. |
| `Bridge/SolidityBridge/LoomRules.lean` | One translation and soundness theorem for all taclets, plus Loom generators from `Fml.Leads`, `Fml.Steps`, and the existing bounded strategy, with fixed deep posts. |
| `Bridge/SolidityBridge/LoomVCGen.lean` | Deep-post annotations for the actual core run, one generic Loom specification registration, and the strategy-leaf/continuation-entailment VC equation. |
| `Bridge/SolidityBridge/LoomExamples.lean` | Loom VC generation for straight-line Solidity, a Solidity function inside a Lean bind/if program, halt-policy boundaries, and the existing invariant loop rule. |
| `Bridge/vendor/Loom/MonadAlgebras/WP/Tactic.lean` | The upstream Loom VC-generator import closure, with two explicit instance names for editor checks; provenance and checksums in `Bridge/vendor/Loom/VENDOR.md`. |
| `Bridge/vendor/CaseStudies/Velvet/Std.lean` | Velvet's front end (`method`, `prove_correct`, `loom_solve`), vendored verbatim from Loom's last Velvet commit with four of its examples; provenance and checksums in `Bridge/vendor/CaseStudies/VENDOR.md`. |
| `Bridge/SolidityVelvet/Contract.lean` | `contract C { … }`: a Solidity contract (storage, functions, `ensures`, loop `invariant`s) read as one Velvet method per function; `Mapping`, Solidity's reverts as `assume`s. |
| `Bridge/SolidityVelvet.lean` | Three of the core's Solidity programs as a contract (a counting loop, a largest-balance scan, ERC20's `transfer`), proved by `loom_solve` and pinned by `#eval`; not related to `Stmt.run`. |
| `Bridge/SolidityVelvet/TestSuite.lean` | solkey's `TestSuite.sol` in Velvet: 83 of its functions, under their names, in one contract, each `assert` proved (`prove_contract`). |
| `Bridge/SolidityVelvet/Bank.lean` | A bank contract: `deposit` (reverting past `2^256 - 1`), `withdraw`, `balance`. |
| `Bridge/SolidityVelvet/Token.lean` | An ERC20 token contract: `mint`, `transfer`, `approve`, `transferFrom` over mappings. |
| `Bridge/SolidityVelvet/Loops.lean` | A contract's loops over storage arrays: the total balance, a holder's index, the winning proposal. |

| Module | What it defines |
|---|---|
| `Frontend/Cli.lean` | JSON request adapter for source obligation, goal and ordinary proof-tree inspection, and typed concrete calls; the native launcher is `SolidityLean.lean`. |
| `Tools/SolCases.lean` | Closed typed primitive-root Solidity printer, named refusals, deterministic bounded program/storage cases and actual interpreter observations for the optional real-solc/EthereumJS harness. |
| `Examples/SolCases.lean` | Concrete kernel parser/printer round trip, typed literal division and explicit refusal regressions. |
| `KeySort.lean` | solkey's sort lattice as one type. Imports nothing. |
| `Language/Features.lean` | Pinned Solidity language catalog: the features, their scope (`Feature.scope`) and requirement text, finite structured exclusions and diagnostics, requirements/backlog lists, and a feature-parameterized syntax subset. Generated from `docs/solidity-features.json`. |
| `Language/FeatureInfo.lean` | Each feature's inspection record (`Feature.info`: status, upstream source lines, local evidence), tied to `Features.lean` (`Feature.info_scope`, `Feature.info_requirement`), the status lists and the exclusion theorems; a leaf, so line-reference edits rebuild it alone. Generated. |
| `Language/FixedPoint.lean` | Reference semantics of `fixedMxN`/`ufixedMxN` (not wired into the AST, elaborator or compiler): intrinsic types `FxTy` and values `Fx` (scaled bounded integers), checked/unchecked arithmetic with `0x11`/`0x12` panics (`Fail`), conversions, literals, ABI words and their laws (`Fx.add_eq`, `Fx.ofWord_toWord`, `Fx.solc_lossy`). Imports nothing; design in `docs/feature-work/fixed-point-semantics.md`. |
| `Language/FixedPoint/Laws.lean` | Fixed-point laws: checked/unchecked agreement, `*`/`/` exactness and truncation bounds, lossless conversion round trips, `implicitOK = subsumes` and value preservation (`FxTy.implicitOK_iff`, `Fx.mul_trunc`, `Fx.div_trunc`, `Fx.explicit_implicit`). |
| `Language/FixedPoint/Literals.lean` | Fixed-point constants: exact rational folding with solc's compile errors (`CExpr.eval`), implicit/explicit constant conversions and their laws (`Fx.ofLiteral?_isSome_iff_solc`, `Fx.explicitConst?_eq_none_iff`), solc's mobile type (`mobileFx?`, `mobileFx?_inRange`) and the common type with a constant operand (`litCommon?`). |
| `Language/FixedPoint/Abi.lean` | Fixed-point ABI: 32-byte two's-complement words and bytes (`Fx.encode`, `Fx.abiEncode`), coder v2 decoding with dirty-upper-bit rejection (`Fx.decodeV2_eq_none_iff`, `Fx.decodeV2_isSome_iff`, `Fx.abiEncode_of_abiDecodeV2`), coder v1 cleaning (`Fx.decodeV1_of_decodeV2`), packed encoding and canonical selector names. |
| `Language/FixedPoint/Storage.lean` | Fixed-point values packed in storage slots: byte ranges of a word with read-after-write and frame laws (`field_setField`, `field_setField_below`/`_above`), `Fx.load`/`Fx.store` (`Fx.load_store`, `Fx.load_store_disjoint`), solc's packing of a sequence (`place_fits`, `place_pairwise`), slots of a contract with the per-variable frame of a layout (`Fx.layout_frame`) and mapping keys (`Fx.keyWord_injective`). |
| `Language/FixedPoint/Conformance.lean` | Kernel-checked verdicts of the decided fixed-point rules on the pinned upstream syntax tests (`decide +kernel` examples, one per test file), classified in `docs/feature-work/fixed-point-semantics.md` §6.5. |
| `Eqns.lean` | `attribute [sol_eqns l₁ … lₙ] f` (Mathlib's `@[eqns]`, named apart for `Bridge/`): hand-named equation lemmas for a definition written with a recursor (irreducible, so `simp only [f]` rewrites constructor applications only; the kernel still reduces it). |
| `AST.lean` | Types (`PrimTy`/`Ty`/`RefTy`, `RefTy.fixed`), the struct table (a contract's own struct a name spelling its members, `StructEnc`, kept by `structDefEnc`'s check; `structDef_rec`), operators, `Var`; the association lists (`lookupBy`, `setBy`, `nodupKeysB`) and their laws (`lookupBy_setBy_self`, …). |
| `TypeGraph.lean` | Separate finite declaration graph, typed member positions and inline-layout rank certificate; excludes direct/fixed cycles while allowing mapping/dynamic-array recursion. |
| `Semantics/RecursiveStorage.lean` | Graph-storage/copy/admission/legacy-compatibility umbrella; ordinary Contract, State and the run still use existing types. |
| `Semantics/RecursiveStorage/Values.lean` | Typed well-founded values with dependent field functions, bounded array extents and demand-driven slots. |
| `Semantics/RecursiveStorage/Defaults.lean` | Defaults by guarded layout rank, with lazy fields and guarded edges. |
| `Semantics/RecursiveStorage/Paths.lean` | Finite typed paths, bounds-sensitive read/save, printers and generic read-after-save/composition proofs. |
| `Semantics/RecursiveStorage/Clear.lean` | Mapping-barrier deletion, retained-tail frame, idempotence and preservation of defaults. |
| `Semantics/RecursiveStorage/Arrays.lean` | Empty push, pop, live/retained reads, typed observations and array preservation laws. |
| `Semantics/RecursiveStorage/Copy.lean` | Graph storage snapshot copy: destination mapping barriers, live-prefix overlay, retained shadows and copy read-back laws; standalone graph API, not ordinary recursive source support. |
| `Semantics/RecursiveStorage/Admission.lean` | Checked closed mapping-free graph markings, typed copy permits and source-facing graph assignment interfaces; not yet called by solc_import. |
| `Semantics/RecursiveStorage/Legacy.lean` | Finite intrinsic layout compatibility with ordinary SVal/SFields, arbitrary mapping fallbacks, typed subtree assignment and mapping-path correspondence proof scripts. |
| `Semantics/RecursiveStorage/Observations.lean` | Observational equivalence laws, appended-path observations, subtree descent and explicit/implicit default mapping equivalence proof scripts. |
| `Semantics/Nondeterminism/Split.lean` | S5.1: environment inputs quantified, compiler choice (pipeline, artifact table, D1 gas oracle) an explicit parameter; `SplitSpec` with its declared `readsD1`, `Holds`, `HoldsFor`, `HoldsBoth`, blindness lemmas. Imports only the G01 contracts. |
| `Semantics/Nondeterminism/Pipelines.lean` | S5.2: "holds under both pipelines" forms; D1 non-circularity at the parameter (`Confined` against the declared predicate, `Confined.refutes`, `NonVacuous.refutes`, `OracleTarget`, `SoundAtOracle`) with circular, per-target-oracle and quantifier-order negative controls. |
| `Semantics/Nondeterminism/Source.lean` | The source semantics as a split and forked language (`sourceSplit`, `sourceForked`); confined today, since it reads no D1 value. |
| `Semantics/Nondeterminism/SourceWitness.lean` | Kernel-checked sessions of `sourceSplit` at an allowed environment: legacy `3` vs via-IR `4` (`order_not_both`), non-vacuity at every choice. |
| `Semantics/Nondeterminism/Fork.lean` | S6.1: `ForkSpec` (block fields with invariants, precompiles, limits, gas constants) with Osaka as the instance and Prague/SLOTNUM/difficulty contrasts; intrinsic `BlockEnv F`, per-action `EnvChoice` with the chain premise, `ForkedSplit`; Osaka agreement with the G06 pins. Imports only `Split.lean`. |
| `Semantics/Nondeterminism/ForkAgreement.lean` | Osaka's block environment agrees with the Yul view (`ofViews_field`, `osaka_blockhash`) and `Language.BlockField`. |
| `Semantics/Nondeterminism/ForkStipend.lean` | The stipend rule read from the fork; `Stipend.rule` is the Osaka instance. |
| `Semantics/CtxEquiv/Behav.lean` | VS1 S1.1: behaviours (sets of G01 prefixes), their simulation preorder `Behav.Below` with completion and safety transfer, sequencing `Behav.seq` and its congruence. |
| `Semantics/CtxEquiv/Basic.lean` | VS1 S1.1: deployed contracts against an adversary type, `CtxRefinesOn`/`CtxEquivOn`, the G50 instance `CtxRefines`/`CtxEquiv` over `SessionEnv`, preorder/equivalence, transfer, no-callback special case, sequencing congruence ([semantics-extensions.md](../feature-work/semantics-extensions.md)). |
| `Semantics/CtxEquiv/Unify.lean` | VS1 S1.2: G01 `Refines`/`RefinesUnder` as mutual simulation, pass certificates and `PublicCorrectness` (G49/G50) as contextual refinement, `transfer'`; O01 D6 (`Preserves`, per pass under both premises) and T07 (`Validator`) interface stubs; non-vacuity of the unguarded bytes (`ctx_succeeds`); guarded side open. |
| `Semantics/CtxEquiv/StorageObs.lean` | VS1 S1.2: recursive-storage `Value.ObsEq` restated as contextual equivalence against single-read path adversaries (not yet linked to G50 sessions). |
| `Semantics/CtxEquiv/Source.lean` | VS1 S1.1: Source programs (`sourceLangEvents`) as contracts; their contextual equivalence is G01 refinement of their sessions. |
| `Semantics/CtxEquiv/Controls.lean` | VS1 S1.1/S1.2 witnesses and negative controls on G07's toy source and EVM, D6/T07 stubs and storage values, with axiom guards. |
| `Semantics/CtxEquiv/AdversaryControls.lean` | VS1 S1.1 controls exercising the G50 adversary: a session-reading toy language where a request observes stored state (`store_not_ctxEquiv`), a callback separates a guard (`noCallback_strictly_weaker`), and sequencing reads the history (`seq_history_observed`). |
| `Semantics/CtxEquiv/RevertFml.lean` | VS1 S6.2: revert data in formulas: `THalt.revertData?`, data predicates `DataPred` (`Error`/`Panic` encodings, bytes, selectors), `RFml` with the revert-reading modality `revModal` over `Prog.runFrames`, conservativity (`revModal_box_any`, `revModal_diamond_none`) and the `revert(bytes)` laws. |
| `Examples/RecursiveCopy.lean` | Recursive snapshot/shadow copies, copy permits, ordinary-value subtree assignment and struct/array/fixed/mapping compatibility regressions for the standalone graph API. |
| `Examples/RecursiveStorage.lean` | Kernel recursive mapping/array/mutual schemas, retained-slot and bounds regressions, and headline axiom output. |
| `Syntax.lean` | The grammar behind `sol[C]{…}` and `contract!{…}` (`sol_stmt`, `sol_expr`, `sol_ty`; the raw syntax `RawStmt`, `RawExpr`), `Contract`/`FunDecl`, expression scheduling (`EvalOrder`), the index types of the typed syntax (`ArrTy`, `IndexTy`), and the quoters' helpers (`rflTrue`, `rflSome`, …); the typed syntax is `Syntax/Scoped.lean`'s.  Split by topic into the pieces below (`docs/parallelism.md`), this module the umbrella. |
| `Syntax/Raw.lean` | The raw syntax `sol{ … }` reads (`RawStmt`), the contract (its storage types certified by `vars_ok`, its root names by `vars_nodup`; `Contract.root_okDeep`), narrow, byte and function types, index types, printing helpers. |
| `Syntax/Grammar.lean` | The grammar of `sol{ … }` and the taclets' schema forms, expanded. |
| `Syntax/Contract.lean` | `contract!{ … }`, the contracts, quoting. |
| `Scope.lean` | The scoped syntax's contexts: `LTy`, `Ctx := List LTy`, positions `Idx`, suffixes `Ext` (scope ends), thinnings `Thin` (weakening), `Binders`. |
| `Syntax/Scoped.lean` | The typed syntax scoped (M2 of `docs/intrinsic.md`): `Stmt C Γ Γ'`/`Prog C Γ Γ'` over `Idx`, scoped branches and blocks, calls closed over their frame (`Args`, `CallRet`), external calls with their mode and invocation (`ExtCall`, `CallMode`, `InvocationId`), the printers (names beside the context) and `Stmt.wk`.  What every semantics, rule and proof reads; the elaborator emits it (`Syntax/Elab.lean`) and the printers read it (`Calculus/PrintStmt.lean`). |
| `Syntax/DispatchChain.lean` | The finite dispatch chain a call through an internal function value elaborates to (`DispatchArm`, `DispatchArm.chain`: one guarded arm per candidate, then the unassigned-value failure); `fnDispatch` emits it. |
| `Syntax/Checked.lean` | `checked { … }` and `ignoringOverflow { … }` (`docs/options.md`, O2, O5): the range guards of a statement's checked operations, in evaluation order (`Val.guard`, `Stmt.guard`, `Checked.rangeU`/`rangeI`), and `Prog.withOF`, each statement preceded by its guard's statement (`assert`, or `if (g) {} else { assume(false); }`), a loop's condition guarded again at the end of its body.; in a self-call's callee, each statement's checks with solc's `Panic` codes (`Val.panics`, `Stmt.panics`, `Prog.withPanics`: `0x11`, `0x12`, `0x31`, `0x32`). |
| `Syntax/CheckedExact.lean` | The guards are exact: each holds exactly when its operation stays in range (`add_uint_exact`, `mul_uint_exact`, `add_int_exact`, `sub_int_exact`, `neg_int_exact`, `div_int_exact`, `mul_int_exact`). |
| `Syntax/PushSource.lean` | Typed primitive path reads, complex-storage-read tests and memory-source classification/admission, shared by push-source schemas, dispatcher and fragment proofs. |
| `Syntax/Join.lean` | `Prog.join`, `P` then `Q`: the elaborator's and the block arms', below both (out of `Syntax/Elab.lean`, `docs/parallelism.md`). |
| `Syntax/Inlined.lean` | A scoped block printed with its calls inlined, for display (`Prog.inlinedStr`, `Prog.inlinedShow`): each call as KeY's `expand_function_body` leaves it, the arguments, return variables, body and result; a `{ … }` block's statements in place. |
| `Keccak.lean` | Keccak-256 over bytes, computed (`#guard`ed against known digests and SHA3-256's sponge): the selectors the elaborator folds as solc does (`Keccak.selector`); no proof reads it (`docs/semantic-gaps.md`, "Hashing and the ABI"). |
| `Hashes.lean` | SHA-256 and RIPEMD-160 over bytes, computed as `Keccak.lean` is (`#guard`ed against the standard vectors): `sha256` and `ripemd160` of a program (`sha256Bytes`, `ripemd160Bytes`, `Semantics/Heap.lean`; `docs/semantic-gaps.md`, "Hashing and the ABI"). |
| `Hash/Adaptive.lean` | Adaptive queries against a fixed random function: `eagerAdaptiveBound` proves `EagerAdaptiveBound`; repeated queries and early stopping (`two_mul_eagerCollides_le`, `two_mul_eager_stopped_le`, `keccak_eager_collision_prob_le`) and the region premise (`two_mul_eagerRegionsFail_le`, `keccak_eager_region_prob_le`), by a union bound over the first bad query ([hash-collision-bound.md](../feature-work/hash-collision-bound.md)). |
| `Hash/CollisionBound.lean` | The approved hash premise (G01 Q3 / G04 Q1): per-run `CollisionFree f xs` with sublist/prefix/append lemmas, and the random-oracle birthday bound by counting (`collisions_le`, `keccak_collision_prob_le`, `keccak_premise_fails_prob_le`; adaptive queries under lazy sampling, `adaptive_lazy_collision_prob_le`); the eager adaptive case is stated as `EagerAdaptiveBound` and proved in `Hash/Adaptive.lean`; the second-round region premise `RegionsDisjoint` (`Near`, `Covers`) and its bound `keccak_region_prob_le`, `keccak_region_premise_fails_prob_le` ([hash-collision-bound.md](../feature-work/hash-collision-bound.md)). |
| `Storage/HashedLayout.lean` | The hashed storage layout at word granularity (G27.05 preparation): slot terms `Loc` (root, mapping entry, array data) read as words through a hash parameter (`Loc.word`), types `STy` and access paths (`STy.locate`) with offsets kept inside their regions (`STy.locate_bounded`), and separation under the region premise (`Loc.word_inj`, `Loc.nodup_map_word`, `located_word_inj`) ([storage-hashed-layout.md](../feature-work/storage-hashed-layout.md)). |
| `Storage/HashedLayoutEvm.lean` | Read-only correspondence of `Storage.Loc` with the EVM model's `Evm.Slot` (`ofSlot`, injective, `ofSlot_add`, `exists_ofSlot` for word keys, `lmax_eq_Lmax`) and separation read on slots (`slot_word_inj`). |
| `Storage/HashedKeccak.lean` | The hashed layout under keccak-256 (G46.05 preparation): the ABI preimage encoding `encode` (injective on words, `encode_inj`), the hash parameter `keccakH` (`keccakH_lt`), the premises read on the encoded `KECCAK256` inputs (`collisionFree_keccakH_iff`, `regionsDisjoint_keccakH_iff`), `keccak_word_inj`, and `#guard` vectors against solc's mapping/array slot formula. |
| `Storage/HashedSeparation.lean` | G27.01–G27.03 separation over the hashed layout: occupancy `Occ`, ancestry `Reach` (`occ_reach`, `reach_unique`), disjoint struct members, mapping entries, array elements and array header (`occ_fields_disjoint`, `occ_keys_disjoint`, `occ_sarr_disjoint`, `occ_darr_disjoint`, `occ_darr_len_elem`, `occ_map_slot_entry`), and their word-level reading (`occ_bounded`, `occ_word_ne`, `keys_word_ne`). |
| `ERC7201.lean` | Namespace formula over bytes with a bounded result and an alignment theorem; runtime/literal lowering uses the same operations. |
| `Secp256k1.lean` | Bounded modular arithmetic and checked curve points for computed address recovery; no general group-law or EVM-equivalence proof. |
| `Syntax/Elab.lean` | The elaborator: the raw passes that fix solc's evaluation order and the fresh names (`hoist`, `captureExpr`, `lowerLoops`, `lowerReturns`, `wrapMods`, `renameStmts`, `freshenBlocks`), then `synth`/`check` into the scoped syntax, a local by `NCtx.find`; statements typed where they are elaborated (`SStmt`) and chained into a block (`SProg.chain`, weakened past a flat block's locals); named contexts (`NCtx`, `NCtx.find`).  Split by topic into the pieces below (`docs/parallelism.md`), this module the umbrella. |
| `Syntax/Elab/Context.lean` | Named contexts (`NCtx`), elaborator bindings with attached width/ABI metadata (`LocalTy`, `ECtx`), and the raw passes the typing leaves alone: traversals, `calldata` parameters, block locals renamed apart, calldata slices, the recursion thunk. |
| `Syntax/Elab/Values.lean` | Memory objects, function values, selectors and external function values, narrow widths, byte types; implementation helpers have no source function values. |
| `Syntax/Elab/Lower.lean` | Inlining a call, loops lowered, `abi.*`/`string.concat`/`bytes.concat` and the ABI of nested types. |
| `Syntax/Elab/SliceCopy.lean` | Primitive and fixed primitive-row slice copies through existing typed allocation, loops and stores; fresh row identities and explicit unsupported-reference refusal. |
| `Syntax/Elab/Arms.lean` | `ElabRec` and the large arms that take it (`hoistWith`, `abiEncodeWith`, `elabCallRetWith`, `hoistStmtWith`, `elabStmtPWith`, `elabStmt1With`). |
| `Syntax/Elab/Stmt.lean` | The `mutual` block that ties the arms (`elabRec`): statements, calls, blocks. |
| `Syntax/Quote.lean` | The scoped syntax quoted (`Prog.quote`, `Idx` as `here`/`there`, proofs `Eq.refl`), contexts shared and the term hash-conses (`quoteShared`); `Prog.define` declares a block for the kernel to check. |
| `Syntax/LoopWarnings.lean` | AU03 literal-loop diagnostic classification and source spans; reachable callee/constructor/initializer paths, annotations suppress only the annotated loop; no change to unrolling. |
| `Syntax/Splice.lean` | The elaborator's entry points (`elabProgS`, `elabProgAtS`, `ctorProgS`), imported-source name provenance, `sol[C]{…}`/`sol{…}` (the scoped block, quoted and hash-consed), and their pins (a local out of scope or at another type an elaboration error). |
| `FreshNames.lean` | `FreshNames.ofTable`: the examples' names for the rules' fresh variables, one table per example; `FreshNames.clashes`. |
| `SpecSyntax.lean` | The specification language (`SolSpec.g4`: `SpecExpr`, `spec!(…)`), fixed unsigned literals `uint(n)`, and a function's clauses (`FunSpec`). |
| `Semantics.lean` | Typed primitives (`PrimTy.Denote`), typed values with their types (`CallValue`: call inputs, tool input and output), `ExtKey`, `sendKey`, external responses as ABI words (`Word`, `ExtResult`) and selector labels (`Selector`). The state is `Semantics/State.lean`'s. |
| `Semantics/NoPanic.lean` | Only an `assert` panics, over the typed run: `TRes.NoPanic` and the evaluators' no-panic lemmas (`Val.evalT_noPanic` and kin), `Stmt.asserts`/`Prog.asserts`, each step but `assert` does not panic (`TRun.*_noPanic`), so a program with no `assert` never does (`Prog.run_noPanic`, `Prog.run_ne_panic`), on every typed state. |
| `Calculus/SoundPush.lean` | Primitive push suffixes: two successive updates agree with the actual typed run, including source-first and receiver-once captures and failure in either stage. |
| `Semantics/Value.lean` | Typed primitive defaults, range-checked integers (`PrimTy.ofInt?`), ABI words (`PrimTy.toWord`, `ofWord?`), a typed value read at a type (`CallValue.as?`), mapping-key observations (`PrimTy.key`); `Ledger` has bounded address keys and unbounded signed amounts, with numeric observations for the EVM bridge (`Ledger.entries`, `lookup_entries`, `entries_setBy`). |
| `Semantics/Ops.lean` | The operators on typed values (`BinOp.evalT`, `UnOp.evalT`; arithmetic on `Int`, `BinOp.arithInt`, the range check `PrimTy.ofInt?`), and the `Int` helpers `Semantics.uintBound`, `intBound`, `uintBitwise`. |
| `Semantics/Storage.lean` | Typed storage (M4b): `SVal T` mutual with `SFields` over `structDef` (exact members), `SList`/`SVec`/`SMap`; `Fold`, the recursor of the five families (`SVal.fold`, `match` twin `foldM`), and the functions on a whole value as folds with `eqns` equations (`toList`, `SVec.set`, `defaultOf`, `strip`, `overlay`, `beq`), each recursor form with its `match` twin as `implemented_by` and a `_eq_…M` theorem; views computed from the index (`SVal.view`/`Shape`, `SFields.view`, `SVec.view`, `uncons`); `DecidableEq (SVal T)` and `(SFields fs)` by `beq`, reduced by `decide +kernel`; structural defaults `SVal.dflt` (fuel `rankBound`); typed segments `Seg T U`/`Segs T U` (composable endpoints), root segment sequences `RefSegments C U` (`SRef.segments`), typed paths `Path T U` (`Path.segments`, comparison/schema observations `Path.labels`); paths (`append` by `Path.rec`, `index` by `casesOn`), `SRef C U` (a key as hashed, `PrimTy.key`), `Storage C := SFields C.vars`; find/save by `Path.rec` over `SVal.view`, with `match` twins `findM`/`findLiveM`/`saveM` (and `SFields.getM`/`setM`) as `implemented_by`, `checkIndex` (`inBounds` by `casesOn`), `len`, `push`, `pushPlace`, `pop` through the view, `delete`, `write`, revert as `none`.; a save read back (`SVal.findM_saveM`) and the frame (`Path.Diverges`, `SVal.findM_saveM_diverges`).  Split by topic into the pieces below (`docs/parallelism.md`), this module the umbrella. |
| `Semantics/NumericLowering.lean` | Arithmetic proofs for signed shift saturation, word shifting, magnitude/parity powers and checked signed ranges; no runtime representation change. |
| `Semantics/Storage/Values.lean` | Storage values, folds, views, lists/vectors/maps as lists, members by name, defaults, paths. |
| `Semantics/Storage/Ops.lean` | Find and save with their `match` twins, delete and copy over, equality, the storage, the stores. |
| `Semantics/Storage/Anon.lean` | Modifies sets at the roots: `Storage.anon L old new` (KeY's `anon(heap, locset, anonHeap)`), `Storage.Framed`, their laws (`get_anon`, `find_anon`, `Framed.save`), the laws of `SFields.set` they need. |
| `Semantics/StorageWt.lean` | The test `wt(storage)` runs (`Storage.wtT`, `Signature.lean`), folds the kernel evaluates (Gate G0): `HeredB`, `SVal.allB`, the node tests `canonHB`, `tightHB`, `cleanTailHB` (`ordinaryDefaultBFold`, O6); `Storage.shapeB`, `wtB` (`Typing/CanonTest.lean` proves what they decide); `Storage.cleanTailB`, what `cleanTail(storage)` (`Op1.cleanTail`) tests. |
| `Semantics/Heap.lean` | Typed heap (M4c): a heap typing `HTy := List RefTy` (identity = position), `HRef H R`, `MVal H T`/`MObj H R` computed from the typing (no mapping object), `Heap H`; `get`/`set`/`alloc` (grows to `H ++ [R]`, weakening along `<+:`), member and element reads and writes; `SVal.copyStToM` (`Grown`, a fold), `MVal.copyMToSt` by rank and type (no cycle arm); computed byte hashes (`keccakBytes`, `sha256Bytes`, `ripemd160Bytes`) and secp256k1 recovery (`ecrecoverKey`), kept irreducible for symbolic proof cost; no collision or external-precompile equivalence assumption. |
| `Semantics/State.lean` | The typed state (M4): `LTy.TDenote C H` (a value of its type, an `SRef`, an `HRef H R`), `TEnv C H Γ` (computed, weakened along a heap extension, `TEnv.get_wk`), `State C Γ` (typed storage, heap typing `H` as a field, typed heap), its global part `State.glob` (from `Signature.lean`); `adopt` (a `Grown` heap, locals weakened), `alloc`, `copyStToM`, `allocDefault`, `copyMToSt`. |
| `Semantics/Run.lean` | The run, typed (M4), the only run of a statement: `SPath`/`Loc` to an `SRef`, `MLoc` to a heap address (`MAddr`: a struct member or an element of an `HRef`), `MPath` to the slot it holds (an `HRef` at a reference type), `Val.evalT` by `BinOp.evalT`/`UnOp.evalT`, `Stmt.run`/`Prog.run` on `State` (the recursor, `match` twin `runC`); halts only by `THalt` (`revert`, `panic`, `diverge`, `exhausted`: a push past the bound, decision 15), never stuck; loop induction (`TLoop.run_induct`).  Its example programs are `Examples/ScopedRuns.lean`'s. |
| `Semantics/Termination.lean` | Dependency-free well-founded loop measures, explicit finite iteration witnesses, lexicographic reset measures, and successful termination of actual scoped loops. |
| `Semantics/LexMetrics.lean` | Typed tuple evaluation, well-founded lexicographic natural ranks, and strict successful-loop certificates tied to the actual stored source metrics. |
| `Calculus/LexVariant.lean` | Typed tuple snapshots and lexicographic formulas that retain every component and its source order. |
| `Calculus/LexVariantSound.lean` | Snapshot definedness, canonical landing, state preservation and exact agreement of lexicographic formulas with natural-tuple order. |
| `Calculus/LexDiamond.lean` | Ordinary tuple-diamond verification conditions, conservative final-turn decrease and explicit dispatch boundaries. |
| `Calculus/LoopInvariantWk.lean` | Typed weakening of quantified loop clauses and complete invariants, including the scalar diamond's variant snapshot. |
| `Calculus/Sound/LoopLexDiamond.lean` | Soundness of tuple verification conditions for ordinary diamonds, preserving their accepted-exhaustion policy. |
| `Examples/LexVariant.lean` | Reset, equality, increase and undefined-later-component regressions for tuple snapshots and comparisons. |
| `Examples/LexDiamond.lean` | Actual source-loop verification conditions, successful exits, accepted exhaustion and strict-certificate distinctions. |
| `Examples/LexRuleSyntax.lean` | Exact typed replay of symbolic tuple rules, erasure disjointness and full rule-text coverage. |
| `Examples/LexTermSize.lean` | Explicit tuple-arity update budgets, the non-lex two-update bound and the unchanged global linear node bound. |
| `Examples/Tactics/LexDiamond.lean` | Automatic two/three-component diamonds, resets, scalar regression and rejected or unsupported tuple paths. |
| `Calculus/Preconditions.lean` | An entry-condition check indexed by its source formula, impossible/possible certificates, uniqueness, vacuous validity and mutual exclusion. |
| `Calculus/FiniteMembership.lean` | Typed finite equality-membership and its general denotation theorem against Theory equality. |
| `Calculus/FilteredMembership.lean` | Typed finite literal-domain filters with an outer key, a genuine typed guard binder and an exact scoped denotation theorem. |
| `Tools/Preconditions.lean` | Bounded kernel-checked entry-condition audits, the reusable runner API and `#audit_preconditions`. |
| `Tools/DirectArithmetic.lean` | Bounded affine propagation and derivative walking with erased validity transports through the existing typed-input, dependent and array reductions. |
| `Tools/DirectRuntime.lean` | Compiler-AST admission into existing intrinsic specification/assertion obligations; compiled C/WASM sequent search with proof-carrying loop-leaf preparation and conservative unknown verdicts. |
| `Tools/SourceCounterexample.lean` | Exact-goal refutation proofs coupled to the same serialized typed model prestate; primitive storage and input binders, bounded initial search and shrinking. |
| `Examples/Termination.lean` | Lexicographic reset proofs for generic and source-elaborated Solidity loops, with actual divergent/exhausted/reverting negative cases. |
| `Examples/LexMetrics.lean` | An actual tuple-annotated source program proved to return successfully; equal, increasing, undefined and exhausted-body certificates rejected. |
| `Calculus/Sound/LoopLexErase.lean` | Ordinary execution is unchanged by replacing a proof annotation; the tuple erasure rule uses this equality without claiming metric decrease. |
| `Examples/Tactics/LexAnnotations.lean` | Ordinary box proofs after tuple annotation erasure, Lean-only rule classification and printer output. |
| `Examples/Preconditions.lean` | Possible and impossible source preconditions, a vacuous specification and unknown-shape reporting, with axiom pins. |
| `Examples/SourceCounterexample.lean` | Exact-goal source refutations tied to the displayed candidate, rejected unsupported/open/mismatched goals, full-width values and certificate axiom pins. |
| `Examples/Tactics/FiniteSets.lean` | Typed finite membership in specifications: checked source proofs, malformed operands, snapshot traversal and parser/printer roundtrips. |
| `Examples/Tactics/FilteredSets.lean` | Finite literal filters: typed binder positions, key definedness, snapshot and name traversal, malformed empty domains and printer roundtrips. |
| `Semantics/RevertMemory.lean` | Current-heap computed/raw revert operands, unset sources and exact statement data; bounded non-divergent halts and successful runs lifted to unbounded execution; exact self-call halt bytes transported into a typed catch allocation from the original caller state. |
| `Semantics/RevertData.lean` | `Panic(uint256)`'s code decoded as a word (`decodePanic`); the byte layouts are `RevertBytes.lean`'s. |
| `Semantics/AbiEntry.lean` | solc's ABI coder v2 entry decoder over typed shapes and values (`Shape`, `Val`, `Seq`, `Vals`): eager memory decoding with allocation bounds (`mdec`), calldata entry checks (`cref`) and lazy access (`cval`, `tailRef`), `entry`, `verdict`, canonical `encodeArgs`. Imports nothing. |
| `Semantics/AbiEntryProofs.lean` | Eager and lazy decoding agree (`mdec_cval`, `eager_cref`); certified reverts are entry failures (`verdict_revert_iff`, `verdict_run_entry`). |
| `Semantics/AbiEntryChecks.lean` | Kernel-evaluated controls of `AbiEntry.verdict` against pinned solc's probe and fixture vectors (`tests/abi-0.8.38/LazyEntry.vectors.json`). |
| `Semantics/AbiAccess.lean` | Access-time failures of calldata elements: the recording lazy reader `cpart` (failing access paths, substitute values) agrees with `cval` (`cpart_agree`, `cpart_of_cval`); one access along a path `cat` reverts exactly below a recorded path (`cat_cpart`); `verdictA` with access-time parameters, conservative over `verdict` (`verdictA_off`). |
| `Semantics/AbiAccessChecks.lean` | Kernel-evaluated controls of `cpart`, `cat` and `verdictA` against pinned solc (`tests/abi-0.8.38/AccessEntry.vectors.json`, `calldata_nested_array_static_reencode_v2.sol`). |
| `Semantics/AllocBytes.lean` | A byte string allocated is a fresh object of its bytes: `litBytes`' run (`new bytes(n)`, a write per byte) ends in `State.allocPush` at `bytesObj` (`TRun.litBytesT_alloc`), the state `Fml.allocAll` reads; the copies stated against abstract grown heaps (`Grown.prims_cons`, `State.adopt_push_alloc`). |
| `RevertBytes.lean` | Revert data as bytes, below the syntax: `Error(string)`'s and `Panic(uint256)`'s selectors and encodings, `decodeError`, ABI words, the uninterpreted `customSelector`. |
| `Semantics/Deploy.lean` | The deployment over the typed run alone: `State.deploy` (the typed deployment state: the initial storage, a ledger holding the deployer's payment, the value sent as the contract's funds) and `Contract.deployT` (refusing value to a constructor that is not `payable`, else the program run from `State.deploy`), shared by `#deploy` (`Tools/Run.lean`) and the constructor obligation (`Calculus/Deploy.lean`). |
| `Semantics/Transient.lean` | Explicit typed transient effects composed with closed `Prog.run` fragments; zero-value self-call sharing, atomic rollback, static restrictions, fresh transaction/reset and lifetime-runner compatibility. Ordinary source uses certified regions of the same logical root product. |
| `Calculus/Transient.lean` | The composed interpreter read with the existing modal halt policy; ordinary `Spec` box/diamond proof bridges and bind soundness. No extension of scoped `Fml` or taclets. |
| `Examples/Tactics/TransientStorage.lean` | Kernel regression declarations for actual ordinary persistent effects composed with transient reentry, rollback/reset, static restrictions, negative witnesses and an ordinary calculus proof bridge; ordinary source, transaction reset and typed call/rollback controls. |
| `Examples/Tactics/TransientSourceImport.lean` | Pinned 0.8.38 source import; declaration-class identity, mandatory successful self-call/rollback execution and a false-assertion panic. |
| `Semantics/Lifetime.lean` | Persistent `Lifetime.World`, explicit `System` interface, constructor-rooted `Init`, commit/rollback/wait `Step`, labelled `Trace`, `Reachable`, invariant induction, `AG`/`EF`/`AGEF` and successful execution witnesses (`docs/lifetime.md`). |
| `Semantics/ContractWorld.lean` | Catalog-indexed instances, explicit global funding, atomic constructor/call/library frames and successful-run witnesses; explicit body/environment obligations, no general source-world execution (`docs/feature-work/contract-world.md`). |
| `Semantics/ContractWorldCertificates.lean` | Exact source return erasure, paid empty-frame correspondence, bare creation-catch laws and funded reachability certificates. |
| `Semantics/TransientWorld.lean` | Opt-in transaction entry/exit over existing typed owner/library operation trees; per-owner reset, commit witness and full failure rollback. Typed frame compositions also have an explicit result-preserving outer boundary, owner normalization and persistent-path laws; raw frames stay unchanged. |
| `Semantics/Ends.lean` | Typed results that do not diverge (`TRes.NoDiv`) and that end (`TRes.Ends`: neither diverge nor are exhausted); every evaluator, and every write but a push, can only halt by a revert (`TRes.RevertOnly`, `Val.evalT_revertOnly` and kin), so it ends (`Val.evalT_ends`). |
| `Semantics/RevertOnly.lean` | Exchanging pure argument evaluation (`TRes.RevertOnly`: values, reference paths and call arguments return or revert) preserves exact failure priority. |
| `Examples/ContractTypes.lean` | Contract declaration certificates: rejection of duplicate roots and unknown struct types in raw records, nested types, record updates and `contract!`; valid nested structs, metadata/root updates, symbolic `ofStruct`, and generic well-formedness/reachability clients. |
| `Examples/ScopedRuns.lean` | Scoped programs written in `sol[C]{ … }` run on typed states by the kernel (`guardLowCore` …, `callsCore`'s calls); out of `Semantics/Run.lean`, which is in the core (`docs/parallelism.md`). |
| `Examples/Tactics/ReferenceParameters.lean` | Storage and memory arguments, shared aliases, copies, failure order and reference contracts. |
| `Examples/Tactics/ArrayShapeCopy.lean` | Fixed-to-dynamic and shorter-to-longer fixed storage snapshots, cleared tails, retained destination histories, composed typed-term and source-printer roundtrips. |
| `Examples/Tactics/OwnStructs.lean` | A contract's own structs (`contract!{ struct S { … } }`): nested, with a mapping member, in an array, built by literals; their names in the table; refused duplicates and self-containment. |
| `Examples/Tactics/Inheritance.lean` | Kernel-checked diamond initialization with virtual dispatch, base constructors in solc's legacy order, `super` chains, and rejection of malformed C3 metadata. |
| `Calculus/RefInputs.lean` | Initialized reference inputs as nonallocating diamond identity updates; source obligations exclude unset hidden references. |
| `Semantics/RunWk.lean` | A weakened program runs as the program, typed (`Stmt.run_wk`, `Prog.run_wk`): `τ.lift h d` (`TEnv.put`/`off`/`thin`), the background weakened along the heap a run grows (`TEnv.wk`, `offWk`), `TWkRel`; per-step lemmas (`TRun.*_wk`); frames run (`Frames.run`); loops on `TLoop`: `run_map`, `run_unfold`, `run_variant`. |
| `Semantics/Dispatch.lean` | Which arm a dispatch chain runs (`DispatchArm.chain_select`, `chain_none`), and per-tag selection (`chain_tag`): with guards `tag == tᵢ`, a run whose tag is `tᵢ` runs arm `i`; that the elaborator's guards and arm bodies are those is by construction (`docs/feature-work/finite-dispatch.md`). |
| `Semantics/RunFrame.lean` | A body within a mutability runs within its frame, typed (`Stmt.run_frame`, `Prog.run_frame`): the heap and its typing kept (`TGFrame`, heaps compared by `HEq`), the locals below kept but where `writesAt d` lists them (`TLocAgree`); `State.anon`, `State.havoc`, and a state in a loop body's frame is one `{anon(xs)}`/`{havoc}` covers (`State.eq_anonHavoc`); the frame theorem of the modifies sets (`Stmt.run_keeps`, `Prog.run_keeps`: a run ends in a storage `Storage.Framed` by `Stmt.storeAt`, the ledger and the balance kept, `FrameKeeps`), and a loop body's (`Prog.frame_keeps`). |
| `Semantics/DeferredSource.lean` | Deferred typed operand prefixes, weakening and snapshot evaluation, and ordinary-run agreement with an actual getter, alias capture and scoped push program; connected to native syntax by `Semantics/NativeDeferred.lean`. |
| `Semantics/DeferredCallback.lean` | Exact callback composition of an explicit getter/capture/prefix/push program through `ExecP`, including halts and violations; supplies the actual-program decomposition used by `Semantics/DeferredCorrespondence.lean`. |
| `Semantics/DeferredCorrespondence.lean` | Independent direct receiver/operand callback semantics and exact agreement with the actual two-alias capture program (`captureProgram_direct_iff`, `callProgram_direct_iff`), preserving prefix effects, source snapshots and heap growth. |
| `Semantics/NativeDeferred.lean` | Ordinary execution agreement of native effectful receiver statements with their actual named capture program (`capture_run`), used by global statement soundness. |
| `Semantics/NativeDeferredCallback.lean` | Exact native/captured callback correspondence (`capture_iff`), including fresh-name transport; used by `ProvesC.unfoldReceiver`. |
| `Semantics/RunFuel.lean` | The typed run with each loop entered at most `n` iterations (`Stmt.runF`, `Prog.runF`, `Frames.runF`; `loopF` on `TLoop.iterN`), its compiled twin (`Stmt.runF_eq`), and its agreement with the typed run but where it says `diverge` (`TRes.Approx`, `Prog.runF_approx`): the counterexample search and its kernel certificates run it. |
| `Semantics/RunAccel.lean` | Counting loops in closed form: a body that only adds literals to `uint` locals (`Prog.bumps?`: `x = x + d`, `x += d`, `x++`, each local once, its run `Prog.BumpsAt`), a condition `x < e`/`x <= e` either way round (`Val.guard?`) over a term the body leaves alone (`Val.rigid?`), run to the iteration the condition fails or the first overflow (`TRun.accel?`, the bounds `guardBound`, `ovfBound`; the head states `State.bumpK`), sound against the typed loop (`TRun.accel?_sound`, by `TLoop.run_of_steps`); `Prog.runA`, `Prog.runF` with such loops accelerated (`TRun.loopA`), its compiled twin (`Prog.runA_eq`) and `Prog.runA_approx`.  The recognizers return their proofs (`match`-based, G0 condition 1's deviation). |
| `Update.lean` | The modalities (`Modality.onHalt`: how a halt reads under each), `IntOp` (the ledger updates' arithmetic).  The typed memory read is `Heap.readAddr` (`Semantics/Run.lean`), the halt policy `Modality.afterRunTR`, `State.havoc`/`State.anon` `Semantics/RunFrame.lean`'s. |
| `Signature.lean` | KeY's signature, typed: `Srt` (`val p`, `path T`, `st`, `sv T`, `ident R`, `addr T`, `mem`, `mv T`, `sts s`/`spath s T` under `select`), `Op0`…`Op3` over the contract (`netOf` is a local's, `Tm.netOf`), `Srt.Den`, `OpN.eval` on the typed global part (`State.glob`, a revert `none`; `casesOn` with `evalM` twins), identities checked on read (`HRef.ofId?`, `MAddrT`, `MvT`); the typed laws `Storage.findOnSave`, `findOnSaveFrameRoot` (the frame below one root is `Storage.find_save_frame`, `Calculus/TermLaws.lean`), `Storage.find_selectT` (`SRef.under`).  `Srt.kint`: KeY's unbounded `int`, apart from `val .int`: the ledger (`Op1.net`, total), `Op1.toInt` (a `uint` widened, total), `Op0.zlit`, `Op2.zbin`/`Op2.zcmp` (`BinOp.evalZ`, `BinOp.cmpZ`). |
| `Theorems.lean` | The headline theorems in notation, over the scoped calculus and the typed run, their axioms pinned: soundness, the rule table against the strategy (`rule_exists`, `rule_of_step`), the solkey fragment at the rule level (`solkey_rule_exists`, `solkey_rule_lt_calculus`, `solkey_step_taclet`) and at the judgement level (`solkey_eq_calculus`, `solkey_lt_calculus`), the compiler (`σ ≈[C, L, b, F] m`: `Evm.Sim` of the typed state). |
| `Semantics/StaticCallState.lean` | Existing-frame resumption and exact visible havoc equality; no execution producer. |
| `Solidity/Syntax/StringLaws.lean` | Core-only character-count bounds for extraction, substring conversion, drop/take, trimming and split pieces; strict drop/dropRight and non-singleton split decrease. |
| `Solidity/Examples/StringLaws.lean` | Parametric consumers and Unicode, empty-separator and oversized-count checks for the core String laws. |
| `Examples/FreshNamesLaw.lean` | Universal default and table round-trip checks; rejection of conflicting prefixes, aliases, and constant schemes. |
| `Hash/Bridge.lean` | Run-local ideal special case, exact region clearance, guard/prefix transfer and concrete collision control. |
| `Hash/CollisionBridge.lean` | Combined adaptive oracle count, exact fixed-hash replacement, actual-query inclusion and corrected q=0/q=1 controls. |
| `Hash/CollisionBridgeCompiler.lean` | PublicCorrectness guarded refinement, decoded reachability and hash-indexed compiler failure bound. |
| `Hash/CollisionBridgeControls.lean` | Concrete admitted, compiled quiet success using HashPremise.nil. |
| `Hash/CompilerCorrect.lean` | Operational producers and encoding facts for the frozen E4A contract. |
| `Hash/CompilerCorrect/Prefix.lean` | Finite-prefix transport and divergence-safe composition for the frozen E4A contract. |
| `Syntax/Elab/MeasureV2.lean` | The elaborator knot's v2 measure, beside v1: callbacks cut below a level by a decidable test, the knot of a functional by recursion on the measure (`fix`, `fix_eq`), its equation and uniqueness where the functional is stable (`fix_fixed`, `fix_unique`), induction over its runs (`fix_induction`); a candidate `rank` of the three entries with its decreases at the call arm, arguments, blocks and loop lowering (`rank_body`, `rank_arg`, `rank_child`, `rank_lowered`), not yet a measure of every arm. |
| `Examples/ElabTotal/MeasureV2.lean` | A knot run and its equation; the two documented cycles as ascents in `rank`; the call arm's body scopes below it. |
| `Syntax/Elab/MeasureV3.lean` | Reexports the weighted foundation and Stmt-free narrowing bounds; the final all-arm rank remains open. H5104 authorizes the Preprocessing helper; H5576 authorizes read-only HoistSliceCopyCongruence. H6260 explicitly supplements the main MeasureV3 direct-import whitelist with read-only Correctness.Elab.CaptureAtoms and Correctness.Elab.PowerBody after H6100 closure review. These grants preserve local acyclic Stmt-free imports and the future Stmt → MeasureV3 direction; they authorize no producer edits or proof acceptance. Additive and positive-loop-reserve statement-child descent and general weighted captured-power body bounds, including weighted loop costs for selected power and slice-copy bodies, remain local components, not a complete knot rank. Augmented expression roots pay named statement-call wrappers through one deep maximum and preserve child descent even at zero loop cost. Explicit literal-call reserves bound every generated array and bytes allocation or write, including empty bytes, at arbitrary loop cost. Struct constructor reserves bound primitive/reference input declarations and the unchanged-argument allocation/field-write list; threaded IR capture outputs remain open. A separate requirement component preserves arbitrary-weight child descent and pays both require helper rewrites with a positive ternary reserve; its original-input preprocessing link remains open. Signed wrapping-add output bounds retain the sign-dependent add/sub word operator and arbitrary cast weights. Short-circuit statement bounds retain an explicit nonincrease invariant for the hoisted left operand. |
| `Syntax/Elab/MeasureV3/Foundation.lean` | Parameterized weighted expression maxima, scope-first body-entry decrease, and preprocessing bounds. |
| `Syntax/Elab/MeasureV3/Narrow.lean` | Byte-to-narrow composition and additive own-expression bounds, including unchanged quantified invariants and declaring send targets. |
| `Examples/ElabTotal/MeasureV3.lean` | Synthetic-edge boundary checks: actual block hoisting cannot return the counterexample’s source loop, and actual assignment hoisting cannot manufacture its revert statement. Includes actual block descent, positive-loop-reserve lowering descent, and checked-power body-budget controls; production power and slice-copy agreement controls pay every selected body statement at the same loop cost. Named-call credit checks cover exact root accounting, actual block descent and the unchanged power template. Array and recognized-bytes production agreement controls consume the literal-write bounds; local weight witnesses combine these reserves with power, slice-copy and short-circuit budgets. A signed wrapping-add stmtP control exposes the still-undischarged compound root reserve. Actual Stmt1Site controls cover reason and both frame-sensitive message rewrites under the requirement component. The short-circuit production consumer retains its left-hoist agreement and output-invariant obligations. |
| `Syntax/Elab/MeasureV3/Preprocessing.lean` | Composable weighted-height bounds for function and byte preprocessing, reexported by MeasureV3. |
| `Correctness/Elab/KnotEdges.lean` | Actual knot block/leaf callback equations and the frozen lowering and assignment-expression directions; no global stability or measure claim. |
| `Examples/ElabTotal/KnotEdges.lean` | Frozen MeasureV2 callback boundaries over all local/memo states, including the block's actual children, and headline axiom checks. |
| `Examples/ElabTotal/Stmts.lean` | Checks of the block's two equations (`elabStmtsP_nil`, `elabStmtsP_cons`, now that `elabStmtsP` is the total `elabStmtsPWith` at the knot's `elabStmtP`): a two-statement block unfolded symbolically and through `runFrom`, and a concrete `uint x = 1; x = 2;` run agreeing with its statements run in turn. |
| `Examples/ElabTotal/Context.lean` | Checks of the total passes of `Syntax/Elab/Context.lean`: `RawExpr.mapM` (now `RawExpr.mapMFuel` to a depth past its argument's `RawExpr.fuel`) evaluated by the kernel on a rename, `RawExpr.rename`'s defining equations from `RawExpr.mapM_id_eq` at the node count (`RawExpr.measure_nodes`), the `Except` equation at `sizeOf`, the wrapping callback for which the equation is false, and `orderNamed`'s callback growing a malformed named call. |
| `Examples/ElabTotal/Lower.lean` | Checks of the callee-side producers' equations in `Syntax/Elab/Lower.lean`, now total (`renameStmts`, `lowerReturns`, `wrapMods` with its step `wrapMod`): bodies unfolded by the per-arm equations (`renameStmts_decl`, `renameStmts_forLoop_cons`, `lowerReturns_block`, `wrapMods_cons`, …) and concrete runs agreeing with the unfolded forms. |
| `Examples/ElabTotal/Values.lean` | Checks of the named equations of the functions of `Syntax/Elab/Values.lean` made total so far (other functions of that file are still `partial`): `bytesOf?`, `fnTyOfExpr`, `rawFnTyOfExpr?` (structural; unfolded by equation and by `rfl`), `narrowPure` (well-founded through `List.mapM`; unfolded by equation), with `#guard`s on the compiled functions. |
| `Examples/ElabTotal/AbiFnType.lean` (H1359) | The examples of `abiFnType`'s totalization, each unfolding `abiFnType` only by its named equation `abiFnType_eq` (no `rfl` unfolding, no `native_decide`; parser facts from `Correctness/Lowering/Total/FunctionTypeParserLaws.lean`, `splitOn` on literals by its own equations): the array and leaf arms (`array`, `leaf`, `leaf_fixed`; the function and tuple arms are `abiFnType_function` and `abiFnType_tuple` of `Examples/ElabTotal/Values.lean`), the tuple and function arms on character lists (`tuple_mk`, `function_mk`), the componentwise round trip on `fnTyStr` spellings of `Well` parameters and `SplitOk` returns (`function_spelled`, `function_fixed`), and kernel-checked concrete spellings (aliases, array suffixes, tuples, an external function type, an unclosed one); `#guard`s pin the compiled function on the same shapes and on malformed and non-ASCII spellings. |
| `Examples/ElabTotal/AbiTyExpr.lean` (H1359) | The examples of `abiTyExpr?`'s totalization: parametric laws derived from its five named equations alone (`abiTyExpr?_name`, `_index`, `_array`, `_call`, `_other`; no `rfl` unfolding, no `native_decide`): plain and suffixed names (the suffix law itself is `abiTyExpr?_name_array` of `Examples/ElabTotal/Values.lean`), fixed and dynamic nests of any depth (`fixedNest_eq`, `arrayNest_eq`), the `solcEnumBelow` wrapper with and without well-formed metadata, the array marker's arity, and the refused shapes; `#guard`s pin the compiled function on the same shapes and on empty, malformed and non-ASCII names. |
| `Syntax/Elab/Values.lean` (total helpers) | `fnPure` is a plain `def`, by the node count `RawExpr.nodes` (`abi.encodeCall` lowers the conversion `T(a)` of an argument, so `encodeCallArgS` carries the shape of `encodeCallArg`'s result), with its defining equations as named theorems (`fnPure_encodeCall`, `fnPure_encodeBuiltin`, `fnPure_callValue`, `fnPure_call_cons`, `fnPure_field` and, in the spelling before the function was total, `fnPure_field_old`, one per remaining arm, `fnPure_other`); checked in `Examples/ElabTotal/Values.lean`. |
| `Syntax/Elab/Values.lean` (total helpers, `bytesPure`) | `bytesPure` is a plain `def`, by `sizeOf` through `List.mapM` (a `#bytesPrefix` witness's backing value by `bytesPure_backing`), with its defining equations as named theorems (`bytesPure_call_array`, `bytesPure_call`, `bytesPure_index`, `bytesPure_field_length`, `bytesPure_field`, one per remaining arm, `bytesPure_other`); checked in `Examples/ElabTotal/Values.lean`. |
| `Syntax/Elab/Values.lean` (total helpers, `narrowWholeUse?`) | The mutual `narrowWholeUse?`, `narrowWholeAt?`, `narrowBase?` are plain `def`s by `(sizeOf e, tag)`, and `abiTyName` by the type's rank (`tyRank`, a struct's members below it); each has its defining equations as named theorems (`narrowWholeUse?_name` … `narrowWholeUse?_other`, `narrowWholeAt?_ternary`, `narrowWholeAt?_other`, `narrowBase?_index`, `narrowBase?_field`, `narrowBase?_name`, `narrowBase?_other`, `abiTyName_bool` … `abiTyName_mapping`); checked in `Examples/ElabTotal/Values.lean`. |
| `Examples/ElabTotal/Values.lean` (H1359) | Also checks the equations of `fnPure`, `bytesPure`, the mutual `narrowWholeUse?`/`narrowWholeAt?`/`narrowBase?` and `abiTyName` (well-founded; unfolded by equation, `#guard`s on the compiled functions); also exercises `abiTyExpr?` and `abiFnType` through their named equations, with malformed and Unicode input checks. |
| `Syntax/Elab/Values.lean` (total ABI helpers) | `abiTyExpr?` decreases along the type-bearing expression spine and array-name length; `abiFnType` decreases in character length. Local parser bounds and `Syntax/StringLaws.lean` justify all recursive calls. The named equations retain the original parser branches and component order. |
| `Correctness/Elab/Total.lean` | Structural and named-argument closure for elaborator totality: fuel sufficiency, defining equations and uniqueness, with fixed ordinary-call and statement callbacks; capture-atom preservation proofs. |
| `Syntax/Elab/CallMeasure.lean` | Weighted call-expansion decreases; constant-folding nonincrease and capture, operand, and argument output-height preservation. |
| `Syntax/Elab/CallOutput.lean` | Structural expression and capture output-height bounds supporting elaborator totality. |
| `Correctness/Elab/Congruence.lean` | Callback agreement for the elaborator's helpers and call arm, at run level and scope by scope (`Agree`, `Out`), with the proof procedure `agree_run`: a block, argument, pair, binary-operator and eager-argument hoisting, call-argument preparation, an inlined body and `elabCallRetCore`/`elabCallRetWith` give the same result over callbacks that agree at the invocations each makes (for the call arm: the dispatch callbacks at the call, the block callback in the constructor's scope, a strict prefix of the callable functions, or a fresh recursion frame). |
| `Correctness/Elab/Congruence.lean` | State-passing callback agreement (`AgreeS`) for bind, map, list and option traversals; `mapExprsM_agree` preserves agreement for a statement's own expressions and the target of a declaring `send`. |
| `Syntax/Elab/Measure.lean` | The elaborator knot's decrease vocabulary: `ElabMeasure` (a measure per recursive field), `cut` (a record below a level), the guarded arm shape `Stable`, `stmtsArm_stable`. |
| `Examples/ElabTotal/Measure.lean` | Clause 2 of `elabKernelTotal` from the arms' guarded decrease (`elabKernelInduction_of_stable`); the unguarded cycle `elabStmtP → elabStmt1 → elabStmtsP` (`rel_cycle_forT_blk`; one decrease proved from `Stable`, two `#guard`ed). |
| `Syntax/Elab/Guard.lean` | No output guard over the five fields: `hoistStmtWith` at `l = n;` is the record's `hoistAssign` (`hoistStmtWith_assign_num`), so a kept guard bounds nothing there (`ElabPreds.free_at_assign`); `stmtsArm_head_lt` under any guard; the shape at the knot's record (`OffFive`, `StableAt`). |
| `Examples/ElabTotal/Guard.lean` | The guarded cycle `elabStmtP → elabStmt1 → hoist → elabStmtsP` at `x = 0;` (`no_guard_cycle`; one decrease proved, three `#guard`ed); clause 2 of `elabKernelTotal` from the arms' decrease at the knot's record (`elabKernelInduction_of_stableAt`). |
| `Correctness/Elab/KnotStable/HoistArrayConditional.lean` | Conditional cut agreement for the `#array` and byte-literal Hoist arms, from decreases at reached statement callbacks only. |
| `Examples/ElabTotal/HoistArrayConditional.lean` | Controls for the array and byte-literal cut helpers: unreached tails, element order, zero-cut failure and exact refusals. |
| `Correctness/Elab/KnotStable/HoistAssignmentEntry.lean` | Conditional assignment entry-cut agreement from reached callback decreases. |
| `Examples/ElabTotal/HoistAssignmentEntry.lean` | These callback probes isolate the production assignment entry body. |
| `Examples/ElabTotal/HoistBytesIndexEntry.lean` | Kernel-checked executions of the actual byte-index entry through the production extraction and bounds guard. |
| `Correctness/Elab/KnotStable/HoistCompoundAssignmentEntry.lean` | Actual compound-assignment Hoist entry agreement from the exact singleton statement cut decrease, reusing effectful-target refusal. |
| `Examples/ElabTotal/HoistCompoundAssignmentEntry.lean` | Kernel execution controls for compound-assignment callback payload and count, strict cut refusal and effectful-target refusal. |
| `Correctness/Elab/KnotStable/HoistConversionConditional.lean` | Conditional cut agreement for the one-argument conversion arms of `hoistWith`: `address(a)` (`addressCapture`), an enum conversion (`enumCapture`) and an integer cast (`castCapture`). |
| `Examples/ElabTotal/HoistConversionConditional.lean` | Controls for the conversion arms of `hoistWith`: an address conversion, an enum conversion, an integer cast, arity refusals that reach no callback, the production branch priority, and the failure when the decrease is omitted. |
| `Correctness/Elab/KnotStable/HoistCallResultConditional.lean` | State-sensitive cut agreement for the production ordinary-call result continuation. |
| `Examples/ElabTotal/HoistCallResultConditional.lean` | Controls for primitive, storage, memory and refusing ordinary calls. |
| `Correctness/Elab/KnotStable/HoistFunctionValueConditional.lean` | Conditional cut agreement for the `#callValue` and named function-value Hoist arms at one complete state. |
| `Examples/ElabTotal/HoistFunctionValueConditional.lean` | Controls for the function-value Hoist arms: scalar call capture state, redirect, refusals without decreases, and the failure when the reached decrease is omitted. |
| `Examples/ElabTotal/HoistSliceCopyEntry.lean` | Kernel controls using the production knot bodies, with bounded unfolding only in this example module. |
| `Correctness/Elab/KnotStable/HoistSliceConditional.lean` | Conditional cut agreement for the Hoist slice family and byte indexing, at one complete initial state. |
| `Examples/ElabTotal/HoistSliceConditional.lean` | Controls for conditional cut agreement of the Hoist slice family: observed state and memo, exact fresh names, refusals before any callback, and the failure when a reached decrease is removed. |
| `Correctness/Elab/KnotStable/HoistStructConditional.lean` | Conditional cut agreement for the struct-constructor literal arm of `hoistWith`, in both evaluation orders. |
| `Examples/ElabTotal/HoistStructConditional.lean` | Controls for the struct literal arm: both evaluation orders with a value and a reference member, the member-count refusal, a failing member and the strict cut. |
| `Solidity/Semantics/Storage/TypeLayout.lean` | AST-only full-word sizes, member offsets and bounds; preserves the established `Solidity.Evm` definitions and equation lemmas. |
| `Solidity/Semantics/IntrinsicStorage/Layout.lean` | Typed full-word locations for dependent storage paths, nested hash ancestry, bounded keys and lossless byte encoding of preimages; reuses the shared type layout. |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Calls.lean` | The observed run with fuel of typed programs (`Observe.program`; its result is the actual fuelled typed run) and the completed typed-frame observers `Frame.call` and `Frame.create`: each finite observation approximates the actual frame result and keeps the inputs it hashed, also before a caught or uncaught revert. |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Calls/Checks.lean` | Regressions for the frame observers: a finished observation is the actual frame result; a failed frame is rolled back with its observed inputs kept. |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Frames.lean` | Structural storage cells and descendants, actual-world stored hash inputs, and aggregate value input coverage. |
| `Solidity/Examples/IntrinsicStorage/Preimages/Frames.lean` | Coverage regressions for nested live/shadow arrays, overwritten mapping entries, arbitrary defaults and installed account array fields. |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Ops.lean` | Audited storage operations; result preservation and slot-input retention, including failures. |
| `Solidity/Examples/IntrinsicStorage/Preimages/Ops.lean` | Failed-read and retained old/new aggregate-input regressions through audited composition. |

These modules also provide audited expression observers and regressions for their
composition, error propagation, argument order, and returned storage and heaps.

| `Solidity/Semantics/IntrinsicStorage/Preimages/Run/Control.lean` | Observed control-flow steps (conditionals, internal calls, receiver operations and pushes, `try`/catch data, loops, blocks, sequencing, revert data); each result is the actual typed run result. |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Run/Control/Checks.lean` | Sequencing regressions for the observed control-flow steps: continuations see the actual typed result; failed steps keep their observed inputs. |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Run.lean` | Observed straight-line statement steps (assignments, declarations, op-assign, inc/dec, push/pop, transfer/send, memory moves, delete, new, require/assert); each result is the actual typed run result. |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Run/Checks.lean` | Sequencing regressions for the observed straight-line steps: continuations see the actual typed result; failed steps keep their observed inputs. |
| `Solidity/Correctness/IntrinsicSession/Run.lean` | The intrinsic session run: `run` iterates the one-action step along `SessionEnv.requests` from a fresh or boundary session world and gives one `Run` (prefix, boundary worlds, executed frames); `go` is the iteration from any boundary, with its unfolding lemmas. A larger bound extends all three (`run_mono`: `run_consistent`, `worlds_mono`, `frames_mono`); `directed`. |
| `Solidity/Examples/IntrinsicSession/Run.lean` | One-contract checks of a deployment followed by one determined request: both events, both boundary worlds and the create then call frame; a strict prefix of each at a smaller bound; the final outcome once no action follows; every larger bound keeps the smaller run in front. |
| `Solidity/Correctness/IntrinsicSession/Step.lean` | The intrinsic session's resource bound (order, admissibility, no failure), executed-frame record, strategy response table and one-action step: deployment and affordable requests as `World.transact` of the actual `World.create` / `World.call`, dropped requests, credits. |
| `Solidity/Examples/IntrinsicSession/Step.lean` | One-contract checks: an affordable request shows the outcome of `World.transact (World.call …)` with one call frame; a dropped request changes nothing; the deployment records one create frame. |
| `Solidity/Correctness/IntrinsicSession/Spec.lean` | The intrinsic session's hash accounting and concrete `IntrinsicSpec`: session starts (`Start`: a `Code`, fresh or resumed at a typed world), `runOf` (`run` at the code's catalog, empty response table `wire`), `Frame.inputs` (the inputs of `IntrinsicStorage.Frame.call` / `Frame.create` at a completing fuel), `slotHashed` / `hashed` (the resumed world's `stored`, then every executed frame's inputs) with `slotHashed_sub`, `slotHashed_mono`, `hashed_mono`; `lang` and `spec`. |
| `Solidity/Correctness/IntrinsicSession/View.lean` | The `View` of `spec`: `Start.typed`, `Start.initial`, `Start.resume`, `stored` of the typed world, and the `Boundary` relation read off `run` at the horizon of the actions issued (`Stands`), with `Boundary.unique`, `Boundary.code`, `Boundary.resume`, `stored_resume`. |
| `Solidity/Examples/IntrinsicSession/Spec.lean` | One-contract checks of the accounting: `hashed` / `slotHashed` contain the inputs of the request's `Frame.call`, a reverting transaction keeps its inputs, `slotHashed` contains `stored` of the resumed world, and a returning request shows its transaction. |
| `Solidity/Correctness/IntrinsicSession/Laws/Boundary.lean` | Seven fields of `IntrinsicSession.Laws F (spec F) (view F)` as theorems `Laws.<field>`: `starts`, `boundary_observed`, `boundary_code`, `listed_boundary`, `idle`, `dropped`, `credited`; with `outcomes_eq` (the laws' outcomes are `lastOutcome`'s) and `credit_credited` (a credit whose sum is a word leaves the world `Credited`). |
| `Solidity/Examples/IntrinsicSession/Laws/Boundary.lean` | The seven boundary laws on the one-contract resumed session: its start is an observed boundary in its code and not idle; listed worlds stand at observed boundaries; an ended boundary's history is complete and final; the affordable first request is not dropped, a later unaffordable one is; a credit is the next event and its sum the target's funds at the next boundary. |
| `Solidity/Correctness/IntrinsicSession/Laws/Frames.lean` | The determined-frame fields of `Goals.IntrinsicSession.Laws` at `spec F`, `view F`, each exactly its field: `Laws.transacts` (a resolved affordable request is `World.transact` of the actual `World.call`), `Laws.resumes` (every completed transaction of an affordable request is that request's and reaches a listed boundary). |
| `Solidity/Correctness/IntrinsicSession/Laws/Frames/Steps.lean` | Helpers of the frames lane: the step of a resolved affordable request at any bound as the frame with no answers (`callOf`, `request_eq`, `request_done`, `request_halts`, `request_fails`); silent walks are bound-independent (`step_silent`, `walk_quiet`, `walk_extends`) and the first transaction at a failing bound (`first_tx`). |
| `Solidity/Examples/IntrinsicSession/Laws/Frames.lean` | The theorems are the fields (by `rfl` against a `Laws` value); `transacts` and `resumes` on the one-contract resumed session: a returning frame shows `success d` first, any bound shows it or an empty revert; the first transaction is the request's. |
| `Solidity/Correctness/IntrinsicSession/Laws/Structure.lean` | The structural session laws of `spec` and `view`, one theorem `Laws.<field>` each: `fixed`, `precompiles`, `this`, `directed`, `worlds_consistent`, `hashed_consistent`, `slotHashed_sub`, `final_last`, `answered`, `typed_resume`, `initial_code`, `worlds_code`, `listed_resumes`, `stored_hashed`. A run at any bound shows only deployments at the computed address, transactions and credits, and is final only with the last outcome shown. |
| `Solidity/Examples/IntrinsicSession/Laws/Structure.lean` | The structural laws on the one-contract resumed session: no precompile call and the computed deployment address at any bound, the final observation as the last outcome, common good bounds extending worlds and preimages with the stored keys among them, and listed worlds keeping the code and resuming as themselves. |
| `Solidity/Correctness/IntrinsicSession/Laws/Common.lean` | Shared lemmas of the law lanes about `spec` and `view`: `walk` from a boundary and `walk_go` (the run is the walk, then `go`); `Walks` from a start's `origin`; the reachable-boundary invariant (`boundary_mk`, `boundary_iff`, `Boundary.observed`, `Boundary.reached`, `Boundary.below`, `Boundary.listed`); the one-action decomposition at `act` (`Boundary.next`, `next_events`, `events_cases`, `stops`, `idle`, `dropped`, `credited`, `request_events`, `deploy_boundary`, `deploy_stops`); unfolding of `sem`, `worlds`, `hashed`, `slotHashed`, `Forward`, `Guard`, `NoFail`; good bounds (`Bound.upto`, `good_eq`, `good_directed`); listed worlds (`listed_resume`, `listed_boundary`). |
| `Solidity/Examples/IntrinsicSession/Laws/Common.lean` | The shared boundary lemmas on the one-contract resumed session: its start is an observed, listed boundary; a completed request shows one transaction and reaches a listed boundary; drops, credits, ends and stops; a stopped deployment lists nothing; listed worlds resume as themselves and are boundaries. |
| `Solidity/Correctness/IntrinsicSession/Storage/Fuel.lean` | State-dependent eventual convergence of finite observations; bind and map closure, finite loop witnesses, and typed control composition. |
| `Solidity/Correctness/IntrinsicSession/Storage/Frames.lean` | Retention of canonical callee frames through origins, reachable boundaries, and completed transaction events. |
| `Solidity/Correctness/IntrinsicSession/Storage/Session.lean` | Assembly of all unchanged intrinsic session laws for the storage-accounting witness. |
| `Solidity/Examples/IntrinsicStorage/Accounting.lean` | Nested-control fuel convergence and concrete resumed storage, constructor, and transaction input accounting. |
| `Solidity/Correctness/IntrinsicSession/Storage/Control.lean` | Finite-fuel convergence through self-call catches and byte-data handlers, preserving divergence. |
| `Solidity/Correctness/IntrinsicSession/Storage/Program.lean` | Structural statement/program convergence and completion of the concrete preimage observer. |
| `Solidity/Correctness/IntrinsicSession/Storage/Complete.lean` | Eventual equality and completing fuel for actual call and constructor frames, before rollback. |
| `Solidity/Correctness/IntrinsicSession/Storage.lean` | Proves the exact registered intrinsic storage accounting goal, retaining every session law, and pins the theorem's standard axioms. |
| `Correctness/IntrinsicSession/Main.lean` | Binds the registered intrinsic-session goal to the existing `spec`, `view`, and `storage_session_laws` witness for each fixed parameter. |
| `Examples/ElabTotal/UncheckedNegationProducerV2.lean` | Reservation-only controls for the candidate API. |
| `Syntax/Elab/UncheckedNegationProducerV2.lean` | Unchecked negation producer v2: candidate API Additive production helper for H8461/H8489. |
| `Examples/ElabTotal/UncheckedQuotRemProducerV2.lean` | Candidate uint256 quotient public-route controls. |
| `Syntax/Elab/UncheckedQuotRemProducerV2/CaptureLaws.lean` | Closed signed quotient capture computations through the existing producer actions. |
| `Syntax/Elab/UncheckedQuotRemProducerV2/WideningCaptureLaws.lean` | Signed widening capture queries, scheduling and selected outer conversion laws. |
| `Syntax/Elab/UncheckedQuotRemProducerV2/WideningReceiptLaws.lean` | Signed widening assignment hoisting and preprocessing laws; public receipt composition remains open. |
| `Syntax/Elab/CallFrameIntegrationV2.lean` | Traced call core and memo wrapper integrating lowering snapshots and checked recursive-frame events. |
| `Examples/ElabTotal/CallFrameIntegrationV2.lean` | Fresh/reused recursive-frame and failure checks for traced call integration. |

Coverage of the traced-integration obligations (declaration level, on master
source only; `S` = `Syntax/Elab/CallFrameIntegrationV2.lean`, `E` =
`Examples/ElabTotal/CallFrameIntegrationV2.lean`, `P`/`R` =
`Correctness/Lowering/Sim/Match/AssociationV2/{Provenance,Recursive}.lean`).
This is an index for the parent's acceptance, not a P3 acceptance claim.

Unconditional theorems (any callback record, no state premise):

- Whole-computation erasure, failures and both final states: `S`
  `elabCallRetCoreTraceV2_erase`, `elabCallRetWithTraceV2_erase` (equalities of
  `ElabM` computations); restated as callback-parametric `example`s in `E`.
- Original core/wrapper success iff traced success, same output and states:
  `S` `elabCallRetCore_eq_ok_iff_traceV2`, `elabCallRetWith_eq_ok_iff_traceV2`
  (event existential, possibly `none`).
- Shared-call predicate, `CallMemo.enter`, `CallMemo.leave`: the `shared` let in
  `S` `elabCallRetWithTraceV2`; decomposition `elabCallRetWithTraceV2_eq_ok_iff`;
  exact bodies `elabCallRetCoreTraceV2_integration_eq`,
  `elabCallRetWithTraceV2_integration_eq`; consumer chain is the last `example`
  in `E`.
- Actual-event provenance: `P` `core_event_input_links`,
  `core_event_header_provenance`, `wrapper_event_input_links`,
  `wrapper_event_header_provenance`, `wrapper_reused_or_constructor_no_event`,
  `core_event_occurrence`, `wrapper_event_occurrence` (premise: a traced run, not
  a supplied event header); `caller_event_input_links`, `caller_event_provenance`,
  `caller_event_occurrence` start from an original `elabCallRetWith` success.

Conditional exports (premise `hk : Solidity.Goals.elabKernelTotal`): `R`
`public_call_eq`, `public_trace_erase`, `public_success_iff_trace` (public
`elabCallRet` identified with `elabCallRetWith C (elabRec C ())`).

Concrete controls (`#guard`s in `E`, finite runs of Lean's model):

- First recursive entry: event fields, frame-local memo, counter escape.
- Local restoration: callback replacing its context (`replacingCallbacks`).
- Reused frame: no callback, no event, unchanged state; scalar fresh slots
  consumed only on first entry.
- Shared memo: first entry records the start; re-entry reuses it with both arms
  of `leave`'s counter maximum (higher caller, higher body).
- Exact early refusals: missing function, arity, wrong reused-frame context
  (callback not run); checked-frame failure propagates unchanged.

Obligation map, declaration by declaration (`S` only; all unconditional, any
`rc : ElabRec C`, standard axioms `propext`, `Quot.sound`):

| Declaration | Original obligation discharged |
|---|---|
| `elabCallRetCoreTraceV2_erase` | Core erasure over the whole computation: success, every failure, final `ECtx × Nat` and memo. |
| `elabCallRetWithTraceV2_erase` | Wrapper erasure, same coverage, including `enter`/`leave`. |
| `elabCallRetWithTraceV2_eq_ok_iff` | Traced wrapper success iff exact shared predicate's `CallMemo.enter`, traced core, `CallMemo.leave`. |
| `elabCallRetCore_eq_ok_iff_traceV2` | Original core success iff traced success: same output and both final states. |
| `elabCallRetWith_eq_ok_iff_traceV2` | Same for the memo wrapper. |
| `elabCallRetWith_eq_ok_iff_traceV2_decomp` | Additive: original wrapper success iff `enter`, traced core with the same output, `leave` (both directions). |
| `elabCallRetCoreTraceV2_integration_eq`, `elabCallRetWithTraceV2_integration_eq` | Exact bodies for occurrence and projection proofs. |

Every failure path (same message, any start state) is the pointwise instance
of the two `_erase` equalities, so no separate failure lemma is exported.
"Locals restored" and "fresh counter" are discharged only as equality with the
original final states; no separate restoration theorem is proved here.

Gaps (open, not claimed): actual-event provenance beyond `P` (an event's
presence on a given success is not asserted; it may be `none`); runtime/cache
validation, compiled-cache identity and measurement stay with the parent; the
finite controls do not prove production event occurrence or external EVM
behaviour; the public identification holds only under `hk`; native and
full-assignment acceptance stay with the parent. Historical evidence for the
original P3 wording was not rechecked: UNVERIFIABLE (H151).

Traced-integration regression coverage (`ls3v-traced-regression-validation`;
reconciles the rescued `ls3v-traced-regression-validation-rest` remainder with
source already on master, landed at `6b9b0128d54d`; rescue head `9b41673e64ce`
on `rescue/plan-ls3v-traced-regression-valid-1203-3/ls3v-traced-regression-validation-rest`
is preserved, not merged). `E` =
`Examples/ElabTotal/CallFrameIntegrationV2.lean`, `S` =
`Syntax/Elab/CallFrameIntegrationV2.lean`; a check is named by the leading
comment above it in `E`. Index only, not a P3 acceptance claim.

Finite controls (`#guard`, concrete contracts, `FreshNames` prefixes `se/sp/ie/mv`):

| Obligation | Covering check in `E` |
|---|---|
| First shared entry records the memo start; counter 7 → 9 | `#guard` under "First entry records the start…": `st.2 == 9 && m.starts == (key, 7) :: memo.starts`, no event |
| Re-entry, caller counter dominates (20 restored) | same `#guard`, inner match: `final = ([], 20)`, `finalMemo.starts == m.starts` |
| Re-entry, body counter dominates (start 7, re-entry 8, final `([], 9)`, starts unchanged) | `#guard` under "Re-entry must retain fresh indices…": `final = ([], 9)`, `finalMemo.starts == m.starts` |
| Fresh recursive entry (event fields, frame-local memo, counter escape) | `#guard` under "A fresh recursive call retains…"; context replacement: `#guard` under "A callback may replace its local context…" |
| Missing callee refused before frame construction | `#guard` on `"missing"`: `"missing is not a function declared before this one"` (core `elabCallRetCoreTraceV2`) |
| Arity refusal | `#guard` on `[.num 1]`: `"f takes 0 arguments, not 1"` (core) |
| Wrong reused-frame context refused before callback | `#guard` under "A reused frame with the wrong intrinsic context…" |
| Checked-frame failure propagates | `#guard` under "Failure of the one eagerly checked frame…" (wrapper) |
| Reused frame is a no-op (no callback, no event, state `([], 7)`, starts unchanged) | `#guard` under "A reused frame performs no callback…"; scalar: "The corresponding reused scalar frame…" (`st.2 == 7`) |
| Parameter and return fresh names | `#guard` under "Scalar parameter and return slots…": `parameterNames == [Var.fresh "se" 7]`, `returnNames == [Var.fresh "se" 8]` |

General theorems (any callback record, no state premise):

| Obligation | Covering declaration |
|---|---|
| Erasure, wrapper | `S` `elabCallRetWithTraceV2_erase`; restated as the `example` under "The exported erasure applies…" in `E` |
| Erasure, core | `S` `elabCallRetCoreTraceV2_erase`; `example` under "Whole-core erasure…" in `E` |
| Symbolic transfer, original success → trace → enter/core/leave | last `example` in `E` (via `S` `elabCallRetWith_eq_ok_iff_traceV2`, `elabCallRetWithTraceV2_eq_ok_iff`, `elabCallRetCore_eq_ok_iff_traceV2`) |

Gaps (reported to `ls3v-p3-association-v2-rest`): the missing-callee and arity
refusals are checked on the core, not through the memo wrapper; the
reused-frame no-op does not check `memo.bodies`; the body-dominates re-entry
check does not assert the first exit counter is 9 (covered by the
first-entry check); no finite control pins a refusal through
`elabCallRetWith`'s erasure (the theorem covers it symbolically).
| Module | What it defines |
|---|---|
| `Syntax/QuoteMemoV2.lean` | Additive `QMemoV2 Body`: retained typed bodies, frames, context expressions and quoted results; list-model/explicit safe array-entrypoint agreement (no compiler override) for lookup, insertion and stateful operations in every monad, preserving append order and oldest matching entry. Body comparison is explicit and arbitrary; no consumer-correctness or expression-equality claim. V1 and both original consumers remain unchanged. The parent owns comparator soundness, cache validity, original consumer equality, other twin links and composition. |
| `Examples/Syntax/QuoteMemoV2.lean` | Kernel-checked generic representation examples and compiled checks of empty/missing keys, body/frame/context mismatches, oldest duplicate, comparator collisions, retention and stateful operations. These are intrinsic memo checks, not EVM tests. |
| `Correctness/Elab/KnotStable/StmtTraceExistence/IntermediateV2.lean` | Cut agreement for the exact production statement from one selected V2 trace and strict decrease on that trace’s sites; parent correspondence, rank discharge and H7210 composition remain external. |
| `Examples/ElabTotal/StmtTraceExistence/IntermediateV2.lean` | Kernel controls for production block reader/return behavior, inline-array target refusal and reached self-call refusal recovery with the original snapshot; no external EVM execution claim. |
The diagnostic generators `scripts/h62/item2/audit-v08-adapters/generate_mapped_census.py`
and `scripts/h62/item2/audit-v08-adapters/generate_calldata_census.py` accept
`--stream` to omit the global imported-constant sort. This still materializes
`toList`; it is not lazy or a bounded-memory guarantee. Default generated source
is unchanged. Source hashes, selected-module filtering, captured fields and
exclusive-write guards are retained. Bind any new capture to the current
collector/template hashes; do not relabel historical receipts. Sort captured
rows outside Lean when deterministic presentation is needed. Inventory and
name matching do not establish feasibility, statement fidelity or H68 adequacy.

`--result-shapes` optionally captures the conclusion head after all binders,
equality operand heads and their kernel defining modules, and syntactic
reflexivity. These are structural observations, without reduction or semantic
proof. A generated equation's defining module does not transfer ownership of
the referenced evaluator. Default captured fields remain unchanged unless the
option is enabled. Bind shaped captures to their own fresh generator hashes.
| `tests/h62/item4/generic-v08/IntrinsicWidthsV2.lean` | Explicit-mapFree fixed-bytes width consumers; isolated checker `scripts/h62/item4/generic-v08/check-width-v2.sh`. Frozen v1 headers remain unresolved; this test proves no historical correspondence or execution adequacy. |

Run the v2 checker with `--toolchain TOOLCHAIN_ROOT --output FRESH_ABSOLUTE_DIR`
outside the checkout. It explicitly requires master Lean4.24.0 commit
`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`; ambient Lake is not used. The frozen
v1 `reproduce-width.py` keeps its separate Lean4.35.0/archive pin unchanged.
The existing `bounded.py` runs every local import and the v2 test with `-j1`,
H232 cloud-VM isolation, a12GiB host reserve,
plus the existing address-space and sampled-RSS diagnostics, and a shared
300second execution deadline. No pass is accepted after the observed deadline;
monitor sampling is0.25seconds and failed-check termination has up to5seconds
grace. Runtime monitor exceptions/signals fail closed and clean the child
process group. Before/after hashes bind dependencies, target and helper scripts. Aggregate sampling is opt-in for v2; v1 defaults
remain unchanged. Existing output directories are refused to preserve receipts.
Its explicit `mapFree` consumers neither import nor certify the frozen original
module. Predicate independence compares two current-signature calls only.
The five original headers remain unresolved. Missing dirty work and unrecovered
historical validation remain UNVERIFIABLE under H151.

The driver forwards handled termination and waits for monitor cleanup while
holding the writer lock. The monitor also inherits the lock descriptor and
retains the original driver PID; parent loss stops the worker before ownership
is released. It never substitutes a new parent in resource measurements.
Kernel parent-ID discovery and live-owned status reads fail closed; missing
data is ignored only when process exit is confirmed. The guard regressions
use lightweight process fixtures and do not establish any Lean theorem.

Handled interruption is deferred across process creation until the child handle
is owned. Aggregate-mode workers inherit the writer lease and use a Linux
parent-death SIGKILL guard, including the parent-loss-before-registration race;
monitor SIGKILL therefore cannot leave an unowned worker running. Lifecycle
regressions separately cover the fork-to-assignment window and monitor death.
If required host-memory/no-swap observations are unavailable, those lifecycle tests report
NOT VALIDATED/skipped; that is not successful cleanup evidence. The public
checker itself still refuses unavailable resource observations.

Only on the authorized cloud VM, explicitly add `--cloud-vm-h232` to select
H232 admission. It is propagated explicitly to each monitor; absent that flag,
the driver and monitor require the strict12GiB/no-swap hard scope. No ambient
variable or ordinary-host fallback selects the cloud exception. Both modes
record actual unified cgroup membership and fail on observed migration.
H232 authorizes serial execution without a systemd scope: no systemd scope on
the cloud VM (H232). The VM is the isolation; the host pre-gate separately
enforces its16GiB/no-swap merge cap. Local checks retain one Lean process,
12GiB address-space and sampled aggregate-RSS bounds, no swap, the existing
host reserve and deadline. Local success does not certify the host pre-gate.
The separate strict scope verifier remains regression-tested and is the default admission route. Frozen v1 defaults remain unchanged.

Lifecycle regressions also default to strict host admission, including under
unittest discovery. On the authorized cloud VM run
`python3 -B tests/h62/item4/generic-v08/test_width_v2_lifecycle.py --cloud-vm-h232`.
Only this explicit test-runner option selects cloud admission and passes the
same option to its monitor fixtures; no environment fallback enables it.
| `Syntax/NumericV2.lean` | Additive full-domain signed-power range guard and statement/value pair; v1 remains unchanged. |
| `Syntax/NumericV2Correct.lean` | Exact mathematical range/value, guard-before-value execution and full Source arithmetic panic-payload proofs. |
| `Syntax/NumericV2Controls.lean` | Magnitude-overflow, signed-boundary, huge-exponent unit and unchanged successful-state regressions. |
| `Correctness/Elab/AbiDecodeCongruence.lean` | Run-level callback agreement for `abiDecodeWith`, preserving errors, programs, fresh state and memo; public rewriting uses its synthesized request; internal agreement relates byte sources and generated statements through preceding callback/helper outputs and allocator witnesses; malformed argument shapes refuse before callbacks; exact slice bytes/string paths bypass other callbacks. Helper agreement only, not elaborator totality. |
| `Examples/ElabTotal/AbiDecodeCongruence.lean` | Instantiated public, ordinary-memory source callback agreement, non-vacuous value statement agreement, scalar allocation order, successful calldata slice and offset refusal, malformed public arity and a malformed slice that must still hoist. |
| `Solidity/Correctness/Elab/HashCongruence.lean` | Run-level hash and ERC7201 callback congruences through actual intermediate outputs; helper agreement only. |
| `Solidity/Examples/ElabTotal/HashCongruence.lean` | Instantiated successful hash allocation, ERC7201 folding, and callback/arity failure boundaries. |
| `Solidity/Correctness/Elab/HoistCongruence.lean` | Complete call-arm run agreement from lower callbacks, integrating hash/ERC7201 and decoder agreements and exporting flat/nested encoder agreements. |
| `Solidity/Examples/ElabTotal/HoistCongruence.lean` | Scoped consumers of complete call-arm and flat/nested encoder agreements. |
| `Solidity/Correctness/Elab/HoistEncodeCongruence.lean` | Run-level nested/flat ABI encoding and call-arm congruences from lower callback agreement; builtin hash, ERC7201 and decode helper arms remain with the composing lane. |
| `Solidity/Examples/ElabTotal/HoistEncodeCongruence.lean` | Instantiated scoped encoder and array-call consumers with callbacks differing outside the run scope. |
| `Correctness/Elab/KernelAssembly.lean` | Assemble arm stability and transfer the measured equations and induction to the public elaborator. |
| `Examples/ElabTotal/KernelAssembly.lean` | Recover the public call equation and the fixed-point equation of the measured knot. |

The transfer takes rank stability and the two public equality proofs from the production swap. Its conclusion uses the original total-kernel goal and the existing helper laws.
| `Correctness/Elab/StmtCongruence` | Run-level statement callback congruence and capture traversal; the arms' recursive invocations by argument (`Site`, `HoistStmtSite`, `StmtPSite`, `Stmt1Site`) and the argument-local `hoistStmtWith_agree_at`, `elabStmtPWith_agree_at`, `elabStmt1With_agree_at` (the rewritten statements of `elabStmtPWith` unconstrained), with the cut bridge `Site.agree_cut` |
| `Examples/ElabTotal/StmtCongruence` | Scope-local callback replacement, capture order and failure boundaries; the measure cut (`ElabMeasure.cut`) as consumer of the argument-local congruences |
| `Correctness/Elab/CallBodyCut.lean` | Syntax-potential-independent body agreement and actual knotF Call stability under its weighted parent cut, conditional on the three dispatch agreements. |
| `Examples/ElabTotal/CallBodyCut.lean` | Cold-memo declared-call controls retaining observable body callback state effects. |
| `Solidity/Correctness/Elab/CallDispatchCaptures.lean` | Actual successful dispatch capture traces, both schedules, rewritten names, weighted statement bounds and validated prefix consequences; rank and Call owners remain unchanged. |
| `Solidity/Examples/ElabTotal/CallDispatchCaptures.lean` | Rooted source-order deferred storage alias/copy, ordinary and legacy capture controls, nonempty names and weighted bounds, and the separate empty memory-prefix path. |
| `Solidity/Correctness/Elab/KnotStable/CallDispatchConditional.lean` | Reached-site cut agreement for the memory, function-value, internal and external dispatch premises of `elabCallRetCore_agree`, at an arbitrary well-founded measure; decreases are required only after successful prefixes. |
| `Solidity/Correctness/Elab/KnotStable/CallDispatchConditional/Checks.lean` | Check that `dispatch_premises_cut` feeds `elabCallRetCore_agree` unchanged. |
| `Correctness/Elab/HoistArithmeticCongruence.lean` | Whole-run unary and ordinary binary agreement after exact source folding; binary coverage reuses power and short-circuit agreement. |
| `Examples/ElabTotal/HoistArithmeticCongruence.lean` | Unary and ordinary binary callback isolation, plus the empty pure folded-numeral result. |

Unary agreement requires `.ok (.unop op a)` and agreement at `hoist a`.
Ordinary binary agreement requires `.ok (.binop op a b)`, `op != .pow`, and
`op.shortCircuits = false`, then agreement at `hoistBinop op a b`.
The fallthrough theorem also permits power when the exact outer guard
`op == .pow && (sc.selfFrame || sc.retainFailureData) && !sc.unchecked && sc.overflow.isNone`
is false, or when the unsigned test
`(intTyOf C Γ a).all (fun (p, _) => p == .uint)` is false at every reached context.
The whole-binary theorem retains power's scope, overflow and unsigned-type
guards via the landed power proof, including its binary fallback, and uses the
landed short-circuit proof for `and`/`or`. Narrow capture remains production
code, preserving refusal and the empty pure result. These are rank-independent
callback agreements; V3 decreases, the remaining Hoist cases and final stability
remain separate obligations of the pending stability arm.
| `Correctness/Elab/HoistArrayCongruence.lean` | Whole-run agreement and exact successful-output witnesses for production inline arrays and recognized byte-literal calls. |
| `Examples/ElabTotal/HoistArrayCongruence.lean` | Allocation guards, type-check refusal and literal indexed-write checks for array callback agreement. |
| `Solidity/Correctness/Elab/HoistArrayMeasure.lean` | Exact array and recognized byte-literal callback loop counts and V2 statement-list heights. |
| `Solidity/Examples/ElabTotal/HoistArrayMeasure.lean` | Production callback measure guards, empty recognized bytes, and the height-one operand boundary. |
| `Correctness/Elab/HoistBasicCongruence.lean` | Callback agreement for field and index access, increment/decrement, array allocation, named construction and modular arithmetic. |
| `Examples/ElabTotal/HoistBasicCongruence.lean` | Guards on the original operands, generated call and both modular callback schedules. |

The comparisons retain the compiler's checks and refusal paths. Named construction compares the call with arguments in declaration order. Modular arithmetic compares the forward argument list or the modulus and reversed operands. These lemmas provide agreement at the named callbacks for the later V3 stability proof.
| `Correctness/Elab/HoistBranchCongruence.lean` | Callback agreement for short-circuit boolean operators and conditional hoisting. |
| `Examples/ElabTotal/HoistBranchCongruence.lean` | Guarded statement producers check the generated boolean and conditional bodies. |

`hoistWith_shortCircuit_agree` exposes the left operand and the guarded assignment of the right operand. `hoistWith_conditional_agree` exposes the condition, both branch probes and the exact generated statement-list forms. The effectful reference path uses separate callbacks for the destination declaration and the branch copies. Both lemmas retain the successful condition or operand run at the generated sites. The Hoist stability proof still needs the actual V3 decrease at every reached callback.
| `Correctness/Elab/KnotStable/HoistConditional.lean` | Conditional cut agreement for Hoist leaves, hashes, byte capture, decoding and non-call entries. |
| `Examples/ElabTotal/HoistConditional.lean` | Hoist cut controls retain complete stores and distinguish reached callbacks from refusals. |
| `Correctness/Elab/KnotStable/HoistDecodeConditional.lean` | Conditional cut agreement for the unchanged ABI decoder producers. |
| `Examples/ElabTotal/HoistDecodeConditional.lean` | Controls exercise actual decoder producers, with observable state and memo changes. |
| `Correctness/Elab/KnotStable/HoistHashConditional.lean` | Conditional cut agreement for the hash pipeline. |
| `Examples/ElabTotal/HoistHashConditional.lean` | Controls for conditional hash byte capture, including arbitrary incoming state and memo and the failure when its strict decrease is omitted. |
| `Correctness/Elab/HoistPowerCongruence.lean` | Callback agreement for the unsigned power rewrite and its ordinary binary fallback. |
| `Examples/ElabTotal/HoistPowerCongruence.lean` | A statement producer that refuses the wrong loop count checks the generated body. |

`hoistWith_pow_agree` exposes the two operands, the ordinary binary fallback and the statement callback after a successful two-operand capture. The guarded power body has one syntactic loop. Its callback still needs a concrete V3 decrease.
| `Correctness/Elab/HoistSliceCopyCongruence.lean` | Callback agreement at the opened prelude and generated allocation and copy loop. |
| `Examples/ElabTotal/HoistSliceCopyCongruence.lean` | A declaration callback guarded by the direct view and copy wrapper forms. |

The allocation comparison uses the successfully synthesized element type, the chosen raw type, the captures and the element-copy block. It preserves the production refusals. The Hoist stability proof still needs the applicable V3 decreases.
| `Correctness/Elab/HoistSliceIndexCongruence.lean` | Callback agreement for the direct and held branches of the slice index. |
| `Examples/ElabTotal/HoistSliceIndexCongruence.lean` | A refused declaration on the direct branch and a guarded declaration on the held branch. |

The agreement proof records the successful index hoist and the exact callback requests. The final addition uses either the directly readable index or the fresh name whose index declaration succeeded. The comparison preserves the existing bound check and its failure-data behavior. The Hoist stability proof still needs the applicable V3 decreases.
| `Correctness/Elab/HoistViewCongruence.lean` | Callback agreement for the shifted-byte expression and slice length, subscript and decode requests. |
| `Examples/ElabTotal/HoistViewCongruence.lean` | Refused descriptor openings and a guarded byte-hoisting callback. |

The three slice lemmas share the closed statement arm's opening and prelude. `sliceDecodeOpen_origin` recovers the fresh name and successful pure opening so consumers can apply the existing slice request bounds. `hoistWith_bytesIndex_agree` retains the operand and capture outputs at the shifted-byte callback. These are run-level comparisons. The Hoist stability proof still needs the applicable V3 decreases.
| `Correctness/Elab/HoistWriteCongruence.lean` | Whole-run assignment and compound-assignment callback agreement for production `hoistWith`, using successful RHS and capture outputs. |
| `Examples/ElabTotal/HoistWriteCongruence.lean` | Guarded singleton write callbacks and effectful compound-target refusal. |
| `Correctness/Elab/CallExternalDispatch.lean` | Exact external scalar-dispatch agreement: a checked production factorization exposes the callback-free prefix; `Out` witnesses its generated `pre`, `disp`, and saved context jointly. Only the successful `pre ++ disp` needs callback agreement. The external `fnDispatchWith` application uses member equations under `top := false`, via `elabStmtsPWith_agree`; call-return callbacks are independent. For the parent Call arm only, with no rank premise or Hoist/Stmt dependency. This extraction retains the parent `w1t-knot-stable` aggregate provenance and resource/growth allowances; it grants no independent allowance or reset. |
| `Examples/ElabTotal/CallExternalDispatch.lean` | External dispatch success and refusal checks, scoped statement callbacks, result declaration, context restoration, fresh counter, and complete memo/result equality. Synthetic callback checks concern elaboration, not external EVM behavior. |
| `Solidity/Correctness/Elab/CallInternalDispatch.lean` | Internal scalar-dispatch whole-run callback agreement at successful prefix outputs and exact capture/candidate sites; extraction from w1t-knot-stable with its aggregate provenance and budget, for Call only. |
| `Solidity/Examples/ElabTotal/CallInternalDispatch.lean` | Internal dispatch success, refusal, candidate/capture order, fallback bytes, reader scope, context restoration, fresh counter and memo checks. |
| `Solidity/Correctness/Elab/CallMemoryDispatch.lean` | Callback-free memory dispatch prefix, equation to production, and whole-run agreement at its two statement sites. |
| `Solidity/Examples/ElabTotal/CallMemoryDispatch.lean` | Memory-return preparation, candidate selection, signature/location/arity/parameter refusals and Panic(0x51) fallback checks. |
| `Solidity/Correctness/Elab/CallValueCongruence.lean` | `Solidity.ElabAgree.callValueWith_eq_select` equates the complete production computation with its callback-free selection and continuation; `callValueWith_agree` compares callbacks only at successful selections. `callValue_callbacks_agree` and `callValue_callbacks_hv` supply assembled-record agreement and the exact `elabCallRetCore_agree` premise. Apply `Agree.eq` for complete scoped computation equality and `Agree.out_iff` for bidirectional `Out` agreement. `elabBranchWith_agree` uses emitted statement membership at `top := false`, preserving errors, restored locals, counter and memo. |
| `Solidity/Examples/ElabTotal/CallValueCongruence.lean` | Direct call flags/projection, generated selection and complete generated-branch runs with and without the optional declaration, original fresh capture, branch scope, error propagation, restored locals, counter/memo effects, and the actual `hv` consumer. Executable guards supplement kernel proofs; no external EVM claim. |
| `Syntax/Elab/KnotV2.lean` | The three unchanged elaborator knot bodies closed by an arbitrary decidable well-founded measure; projections, structural hoisting and public recursion record. |
| `Examples/ElabTotal/KnotV2.lean` | Evaluation comparisons with the partial elaborator, including the documented ascent inputs, names, errors and timings. |
| `Correctness/Elab/KnotLaws/Fix.lean` | Defining equations of the measured elaborator, conditional only on stability. |
| `Examples/ElabTotal/KnotLaws/Fix.lean` | Consumer checks for the exact measured record. |
| `Correctness/Elab/KnotLaws/Induction.lean` | Successful-run induction for the measured elaborator record. |
| `Examples/ElabTotal/KnotLaws/Induction.lean` | Measured induction at a refusing measure and at the candidate call rank. |
| `Correctness/Elab/KnotLaws/Names.lean` | Naming equations for the measured knot. |
| `Examples/ElabTotal/KnotLaws/Names.lean` | Checks for measured naming projections, dependent receivers, and the stable call-return clause with every argument. |
| `Correctness/Elab/KnotV2.lean` | Assembles the measured elaborator's defining equations, naming laws, and induction. The defining equations and bundled naming law use stability, and the standalone induction theorem is unconditional. |
| `Examples/ElabTotal/KnotV2Laws.lean` | Checks induction with the zero measure and the measured naming law with the existing elaborator rank. |
| `Correctness/Elab/StmtClosureCongruence.lean` | Whole-run agreement for the exact closed statement slice prefixes: synthesized array base, fresh opened tuple assignment and tuple declaration. |
| `Examples/ElabTotal/StmtClosureCongruence.lean` | Slice refusal and untouched direct-self callback checks, without a rank or knot equation. |

The `w1t-knot-stable` Stmt arm can use
`elabStmtPClosedWith_sliceBase_agree`,
`elabStmtPClosedWith_sliceAssign_agree`, and
`elabStmtPClosedWith_sliceDecl_agree` in `Solidity.ElabAgree`.
Their `Out` premises refer to the actual base hoist/context prefix or actual
fresh opening/prelude prefix; the resumed argument is exactly `sliceViewName`
applied to the opened base, offset and length. The array premise uses
`rawTyW_array` at the synthesized element type and width path.

These exports compare both production closure layers, including refusal and
all returned states. They establish no rank decrease or knot stability.
External real-site rank obligations, statement-1 closure and non-slice dispatch
remain with that arm. `elabStmtPClosedWith_self_agree` separately erases an
arbitrary original direct self callback using the production independence theorem.

At the rewritten array or resumed `abi.decode` tuple, discharge the premise
about the inner `elabStmtPWith` using the Stmt arm's non-slice dispatch proof
at that exact statement. This is not a call to the original `rc.elabStmtP`
field, and does not ask for a synthetic self-callback rank decrease. The
actual `rc.elabStmtsP pre` invocation remains an external real site. Its
continuation premise is guarded by the whole opening/prelude prefix's `Out`,
so a refused opening or prelude needs no resumed-arm agreement.
| `Correctness/Elab/StmtClosureTry.lean` | Callback agreement for the closed statement arm and the checks generated ahead of a try success block. |
| `Examples/ElabTotal/StmtClosureTry.lean` | Closed require, signed try and decode height checks. |

The Stmt stability proof can apply `elabStmt1ClosedWith_agree_of_sites` to an outer arm and its direct rewrite. `elabStmt1With_tryCall_agree_decodePrefix` restricts the success callback to production range and enum checks followed by the original body. `tryDecodeCheck_height` bounds one such check. The concrete knot rank must still decrease at each reached callback.
| `Syntax/Elab/NarrowPreprocessingHeight.lean` | Weighted-height bounds for unchecked signed-division preprocessing, including the full-width rewrite that duplicates the denominator. |
| `Syntax/Elab/NarrowBounds.lean` | Context-independent bounds for successful narrow node rewrites and bottom-up preprocessing in the existing weighted call height; exports `ElabNarrowBounds.wrapOverhead`, `narrowWrapNode_height_le`, `narrowPure_height_le`, and `narrowPure_heights_le`. |
| `Examples/ElabTotal/NarrowBounds.lean` | Signed and unsigned producer checks, duplicated full-width division, nested named arguments, refusal boundaries, and intentionally opaque traversal forms. |
| `Syntax/Elab/NarrowPreprocessingTraversal.lean` | Uniform weighted-height bounds for successful narrow node rewrites and the actual bottom-up `narrowPure` traversal. |
| `Examples/ElabTotal/NarrowPreprocessingTraversal.lean` | The full-width signed-division expansion and its traversal as a call argument. |
| `Correctness/Elab/CaptureAtoms.lean` | Capture atoms and successful `forceArg` / paired `eagerArgsWith` capture facts, independent of the statement knot. |
| `Correctness/Elab/PowerBody.lean` | Guarded power body shape, exact loop count and height equation, and height bound from successful operand capture in either evaluation order. |
| `Syntax/Elab/MeasureV3/SlicePrelude.lean` | Local append bounds for slice-bound declarations and guards. |
| `Examples/ElabTotal/MeasureV3SlicePrelude.lean` | Production controls for local slice-bound declarations and guards. |
| `Examples/ElabTotal/KnotStableHoist.lean` | Kernel-checked production applications of decoder wrong-count stability. |
| `Syntax/Elab/StatementPreprocessingControl.lean` | `bytesStmt` preserves nested statements, loop count, and callee-side control weight, including when its last pass inserts an implicit byte conversion. |
| `Examples/ElabTotal/StatementPreprocessingControl.lean` | Fixed-byte assignment widening and the unchanged initializer and body of a `for` loop. |
| `Correctness/Elab/StmtClosureFallback.lean` | Run-level agreement for the closed statement arm when neither direct slice rewrite applies, using the existing statement callback sites. |
| `Examples/ElabTotal/StmtClosureFallback.lean` | Fallback checks for a block and a slice-decode call with no arguments, with the axiom inventory. |
| `Correctness/Elab/KnotStable/StmtTraceExistence/Hoist.lean` | Production witnesses for the preparation half of statement elaboration. |
| `Examples/ElabTotal/StmtTraceExistence/Hoist.lean` | Kernel-checked preparation controls; no claim about execution of generated EVM code. |
| `Correctness/Elab/KnotStable/StmtLoopConditional.lean` | Reached loop continuations, with an arbitrary measure. |
| `Examples/ElabTotal/StmtLoopConditional.lean` | Production loop controls with observable context, counter, memo and program outputs. |
| `Correctness/Elab/KnotStable/StmtReceiverPushConditional.lean` | Reached-call cut agreement for the single-argument receiver-return push. |
| `Examples/ElabTotal/StmtReceiverPushConditional.lean` | Model controls for receiver-return push; these do not execute external EVM code or establish the totality of the public partial elaborator. |
| `Correctness/Elab/KnotStable/StmtTryConditional.lean` | Fixed production receipts and conditional try/catch cutoff agreement. |
| `Examples/ElabTotal/StmtTryConditional.lean` | Production try/catch controls. |
| `Goals/Panic.lean` | `runCarriesPanicCodes`: conjunction of `panicRunOutcomes`, `panicCodeProvenance` and `panicSourceAssociation` (plan w3b-panic-bind). |
| `Correctness/Panic/Main.lean` | `Semantics.run_panic_codes` assembles the three component proofs; guarded axiom pin permits only `propext`, `Classical.choice` and `Quot.sound`. |
| `Examples/Goals/Panic.lean` | Roadmap pin and example of `runCarriesPanicCodes` proved by `Semantics.run_panic_codes`. |
| `Correctness/Panic/Guards/Arith.lean` | Origin equations for the remaining arithmetic and assertion panic guards: signed and `%` divisors, the `addmod`/`mulmod` modulus, the `assert` arm in both elaboration modes, and the `0x11` range guards of `+`, `-`, unsigned `*`, signed `/` and negation, each with its producer origin, V1 failure and emitted panic bytes. |
| `Examples/Panic/GuardsArith.lean` | Concrete failing evaluations of each guard family: signed division by zero, `x % 0`, `mulmod` by zero, a false `assert` in both modes, `x++` at the maximum, `MIN / -1` and `-MIN`, with the solc code derived from the site. |
| `Correctness/Panic/Guards/State.lean` | Origin equations of the generated state guards: storage and memory index (`Checked.idxPG`, `Checked.mIdxPG`, `0x32`) and empty pop (`0x31`), each with its guard list, producer origin, V1 revert and emitted panic bytes. |
| `Examples/Panic/GuardsState.lean` | Kernel-checked state guard regressions: indexes past dynamic and fixed storage and memory arrays, a pop of an empty array, with passing controls. |
| `Correctness/Panic/Capture.lean` | Capture linkage of source panics: a scalar capture's local reads the operand's value, `enumCapture`/`narrowCapture` output equations and their failed checks' origins at that value. |
| `Examples/Panic/Capture.lean` | Checks: an enum conversion of a compound operand failing with code 0x21 at the operand's value, in both modes, and the elaborator's emitted capture and check. |
| `Correctness/Panic/Dispatch.lean` | What the dispatch and self-call producers of `Syntax/Elab/Stmt.lean` emit, for an arbitrary `PanicProducerRec`, on every successful run (`Post`, `Hands`): `fnDispatchWith_fallback` (the chain's fallback is `Panic(0x51)` data exactly when `selfFrame \|\| retainFailureData`), `fnTupleDispatchWith_fallback` and `fnMemoryDispatchWith_fallback` (the raw dispatch handed to `rc.elabStmtsP` ends in `rawFallback`), `trySelfBodyWith_instrumented` and `receiveSelfBodyWith_plain` (the body is `Stmt.selfCall?` of the statement `rc.elabCallRet` returned, `Returns`; with `withPanics` exactly when the callee is not a compiler getter, and never for `receive`), and `dispatch_fallback_run` (the fallback's run when no arm matches). |
| `Goals/PanicSource.lean` | `panicSourceAssociation`, proved in the module by `Correctness.Panic.source_association` from named theorems: source association of the panic producers, a component of `runCarriesPanicCodes`. `PanicGuardSources` and `PanicCaptureSources` are the guard, capture and order theorems of `Syntax/Elab/Panic.lean` and `Correctness/Panic/{Guards/Arith,Guards/State,Capture}.lean`; `PanicDispatchProducers` is what the dispatch and self-call producers emit (`Correctness/Panic/Dispatch.lean`), their transfer to the public producers and `elabRec`, the `Panic(0x51)` fallback's run for every unmatched tag and the intrinsic origin of the zero tag only. |
| `Examples/Goals/PanicSource.lean` | Pin of `panicSourceAssociation` as proved with its axioms (`propext`, `Classical.choice`, `Quot.sound`), and checks of the panic dispatch producers: the fallback theorem at the public `fnDispatch`, and the axioms of the six theorems of `Correctness/Panic/Dispatch.lean`. |
| `Semantics/Panic/Eval.lean` | Panic-carrying evaluation of typed intrinsic producers, arithmetic and bounds helpers, mutually recursive paths and expressions, and assignment sources; retained producer operands and origin proofs, exact site codes, and local V1 projection laws. |
| `Examples/Panic/Eval.lean` | Kernel panic-evaluation boundary controls for all nine origin codes, signed overflow, short-circuiting, local V1 behavior, and the exported evaluator API. |
| `Semantics/Panic/Source.lean` | Additive V2 source producer interface retaining V1 origins exactly and width-aware narrowing results; local origin and boundary lemmas. |
| `Syntax/Elab/Panic.lean` | Exact equations for transparent generated guards, enum capture and narrowing producers, retaining emitted statement order and modes; separate local enum origin lemma. |
| `Examples/Panic/Source.lean` | Kernel-checked source panic regressions: signed/unsigned narrow boundaries, retained V1 origins, failure modes, divisor guard order, width bypass and enum capture data routes. |
| `Semantics/Panic/Result.lean` | Origin-parameterized panic-carrying typed results: full successes, intrinsic solc code and origin, external revert bytes, ordinary revert, exhaustion and divergence; local V1 projections and map/bind laws, without interpreter erasure. |
| `Examples/Panic/Result.lean` | Kernel-checked panic-result regressions: full typed outputs, all failure projections, code/origin and external-payload distinctions, continuation behavior and origin transport. |
| `Semantics/Panic/Origins.lean` | Typed W3 panic-site producers, code-indexed origins, and local links to intrinsic operations; independent of panic result transport. |
| `Semantics/Panic/Run/Loop.lean` | Panic-carrying loop execution, termination witnesses, induction and exact failure propagation. |
| `Semantics/Panic/Run/Calls.lean` | Typed call arguments, internal frames, external outcomes and lazy self-catch dispatch using the actual callee code. |
| `Semantics/Panic/Run/Control.lean` | Panic-carrying conditions, assertions, sequences and loops; assertion-origin and actual-code trust links. |
| `Semantics/Panic/Run/Tests.lean` | Countdown, nested failure, skipped-branch, external-panic-byte and resource-halt regressions; exported Run proof API checks. |
| `Semantics/Panic/Run/Checked.lean` | Typed compound arithmetic and increments with sound local V1 projections. |
| `Semantics/Panic/Run/Updates.lean` | Panic-preserving storage, memory, local and array updates. |
| `Semantics/Panic/Run/UpdateProofs.lean` | Update failure ordering, capacity exhaustion and actual empty-pop origin proofs. |
| `Semantics/Panic/Run/UpdateTests.lean` | Update API availability and concrete compound-arithmetic panic-code regressions. |
| `Semantics/Panic/Run.lean` | Complete panic-carrying statement and program execution, separate from V1. |
| `Semantics/Panic/Run/Receivers.lean` | Storage-returning calls and deferred operands with exact failure propagation. |
| `Semantics/Panic/Run/Data.lean` | Rich revert-data evaluation, byte literals and actual-outcome catch-data execution. |
| `Semantics/Panic/Run/Contracts.lean` | Full-run failure propagation, actual assertion origins and self-catch code/resource contracts. |
| `Semantics/Panic/Run/RunTests.lean` | End-to-end self/oracle code distinction, external calls, resource failures, loops and catch-data regressions. |
| `Correctness/Panic/Provenance.lean` | Panic code provenance of the actual runner (`code_provenance`, the goal `panicCodeProvenance`): the leaves of `Semantics/Panic/Run/{Receivers,Data}.lean` (`receiverOp`, `callReceiver`, `pushAfterPrefix`, `afterReceiverPrefix`, `callReceiverPush`, `revPart`, `revertData`, `litWrites`, `litBytes`, `catchData`), then one mutual induction over `Run.stmt` / `Run.program` (`Run.stmt_coded`, `Run.program_coded`) with one leaf per constructor; `siteCode_codes` (the nine solc codes of the sites) and `externalRevert_ne_intrinsic` (an external payload is never an intrinsic halt). |
| `Examples/Goals/PanicProvenance.lean` | Pin of `panicCodeProvenance` as proved, its axioms (`propext`, `Classical.choice`, `Quot.sound`), and the nine site codes. |
| `Correctness/Panic/Provenance/Eval.lean` | Panic code provenance, evaluator leaves: `Coded` (an intrinsic halt's code is its retained site's code), `ErrCoded` with its closure laws (ok, bind, map, ofOpt, non-intrinsic errors, `evalProducer`), and one leaf per panic evaluator, paths and expressions by mutual induction. |
| `Examples/Panic/ProvenanceEval.lean` | Checks of the provenance leaves: a checked addition overflow, a zero divisor and an out-of-range index, each code read off the retained failed site. |
| `Correctness/Panic/Provenance/Control.lean` | Panic code provenance, step leaves: `StepCoded` (a step coded from every state) and one leaf per function of `Semantics/Panic/Run/{Loop,Calls,Control}.lean` — the loop engine by `Loop.run_induct`, `args`, `decode`, `call`, `haltBytes`, `catchHalt` (a caught coded intrinsic halt reaches the panic handler as the word of its site's code), `tryCall`, `catchBytes`, and `ite`, `require`, `assert` (code 1 at the assertion site), `loop`, `block`, `seq`, `nil`; combinators taking steps are coded when their argument steps are. |
| `Examples/Panic/ProvenanceControl.lean` | Checks of the step leaves: `assert(false)` inside `while (true)` halts with code 1 read off the retained site, and a self-catch hands its panic handler the word 1. |
| `Correctness/Panic/Provenance/Updates.lean` | Panic code provenance, update leaves: `StepCoded` (every failure of a step is coded), `ErrCoded` for the checked helpers (`compound`, `bump`, `memoryWrite`) and the update helpers of `Run/Updates.lean` (`arhs`, `mrhs`, `opStore` … `opLocBump`, `Run.clear`), and one `Run.*_coded` leaf per update step. |
| `Examples/Panic/ProvenanceUpdates.lean` | Checks of the update leaves, each code read off the retained failed site: compound-assignment and decrement overflow (0x11), a `1 / 0` right-hand side of assignments, declarations, `push`, `transfer` and `send` (0x12), a receiver indexed at `1 / 0` under `delete`, storage and memory pointer binds, copies, `new`, `push()` and its compound forms (0x12), out-of-range memory write and `delete` (0x32), and `pop()` on an empty array (0x31). |
| Modules | Canonical fragment | Sources |
|---|---|---|
| `Bridge/SolidityBridge.lean` | [00-base.md](language.d/00-base.md) | [bridge.md](../bridge.md) [semantics-extensions.md](../feature-work/semantics-extensions.md) [hash-collision-bound.md](../feature-work/hash-collision-bound.md) [hash-collision-bound.md](../feature-work/hash-collision-bound.md) [storage-hashed-layout.md](../feature-work/storage-hashed-layout.md) |
| `Bridge/RuleCheck.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/Checks.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/PropertyChecks.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/Rewriting.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ProofTheory.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ModelTheory.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ModelTheory/LowenheimSkolem.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/Fresh.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/Loop.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/LoopFixpoint.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/WeakestPre.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/WeakestPreLaws.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/Arith.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/Arith/Basic.lean`, `Bridge/SolidityBridge/Arith/Checked.lean`, `Bridge/SolidityBridge/Arith/Wrapping.lean`, `Bridge/SolidityBridge/Arith/SignedWrapping.lean`, `Bridge/SolidityBridge/Arith/NarrowWrapping.lean`, `Bridge/SolidityBridge/Arith/Division.lean`, `Bridge/SolidityBridge/Arith/NarrowDivision.lean`, `Bridge/SolidityBridge/Arith/SignedDivision.lean`, `Bridge/SolidityBridge/Arith/Comparison.lean`, `Bridge/SolidityBridge/Arith/Bitwise.lean`, `Bridge/SolidityBridge/Arith/NarrowBitwise.lean`, `Bridge/SolidityBridge/Arith/Shifts.lean`, `Bridge/SolidityBridge/Arith/NarrowShifts.lean`, `Bridge/SolidityBridge/Arith/Casts.lean`, `Bridge/SolidityBridge/Arith/Widths.lean`, `Bridge/SolidityBridge/Arith/NarrowChecked.lean`, `Bridge/SolidityBridge/Arith/OverflowGuards.lean`, `Bridge/SolidityBridge/Arith/CheckedExecution.lean`, `Bridge/SolidityBridge/Arith/Modular.lean`, `Bridge/SolidityBridge/Arith/Signature.lean`, `Bridge/SolidityBridge/Arith/Lowering.lean`, `Bridge/SolidityBridge/Arith/Power.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/Arith/WidthsSyntax.lean`, `Bridge/SolidityBridge/Arith/WidthsSignedShift.lean`, `Bridge/SolidityBridge/Arith/WidthsObstructions.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/Arith/LoweringObstructions.lean`, `Bridge/SolidityBridge/Arith/GuardRetentionExamples.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/Evm.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/CompilerSimulation.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Environment.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/WordOps.lean`, `Bridge/SolidityBridge/ExternalEvm/SignedOps.lean`, `Bridge/SolidityBridge/ExternalEvm/Power.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Dispatch.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/StackOps.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Obstructions.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Memory.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/MemoryBytes.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/MemoryRefinement.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/MemoryComposition.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/tests/MemoryObserve.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/CodeLayout.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/LayoutChecks.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/Control.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/Loop.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/ControlChecks.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/Composition.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/Structured.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/Placement.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/CompositionChecks.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/StackLoopChecks.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/Static.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/StaticLoop.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/Automatic.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/Scanner.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/Scanned.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/Linked.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/Driver.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/AutoChecks.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/LinkedChecks.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/Termination.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/PureFetched.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/TerminationChecks.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeTrace.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeComposition.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeLocal.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeStructured.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/ResourceReady.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeFetched.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/ResourceChecks.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/NestedDivergence.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeDivergence.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/NestedDivergenceChecks.lean`, `Bridge/SolidityBridge/ExternalEvm/Assembly/SafeDivergenceChecks.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/LayoutFacts.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/Assembly/PopChecks.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/Adversary.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/AdversaryPolicy.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/CallbackTrace.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/CallbackModalTrace.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/Loom.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/LoomRules.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/LoomVCGen.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityBridge/LoomExamples.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/vendor/Loom/MonadAlgebras/WP/Tactic.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/vendor/CaseStudies/Velvet/Std.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityVelvet/Contract.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityVelvet.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityVelvet/TestSuite.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityVelvet/Bank.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityVelvet/Token.lean` | [00-base.md](language.d/00-base.md) |  |
| `Bridge/SolidityVelvet/Loops.lean` | [00-base.md](language.d/00-base.md) |  |
| `Frontend/Cli.lean` | [00-base.md](language.d/00-base.md) |  |
| `Tools/SolCases.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/SolCases.lean` | [00-base.md](language.d/00-base.md) |  |
| `KeySort.lean` | [00-base.md](language.d/00-base.md) |  |
| `Language/Features.lean` | [00-base.md](language.d/00-base.md) |  |
| `Language/FeatureInfo.lean` | [00-base.md](language.d/00-base.md) |  |
| `Language/FixedPoint.lean` | [00-base.md](language.d/00-base.md) |  |
| `Language/FixedPoint/Laws.lean` | [00-base.md](language.d/00-base.md) |  |
| `Language/FixedPoint/Literals.lean` | [00-base.md](language.d/00-base.md) |  |
| `Language/FixedPoint/Abi.lean` | [00-base.md](language.d/00-base.md) |  |
| `Language/FixedPoint/Storage.lean` | [00-base.md](language.d/00-base.md) |  |
| `Language/FixedPoint/Conformance.lean` | [00-base.md](language.d/00-base.md) |  |
| `Eqns.lean` | [00-base.md](language.d/00-base.md) |  |
| `AST.lean` | [00-base.md](language.d/00-base.md) |  |
| `TypeGraph.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RecursiveStorage.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RecursiveStorage/Values.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RecursiveStorage/Defaults.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RecursiveStorage/Paths.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RecursiveStorage/Clear.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RecursiveStorage/Arrays.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RecursiveStorage/Copy.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RecursiveStorage/Admission.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RecursiveStorage/Legacy.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RecursiveStorage/Observations.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Nondeterminism/Split.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Nondeterminism/Pipelines.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Nondeterminism/Source.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Nondeterminism/SourceWitness.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Nondeterminism/Fork.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Nondeterminism/ForkAgreement.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Nondeterminism/ForkStipend.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/CtxEquiv/Behav.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/CtxEquiv/Basic.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/CtxEquiv/Unify.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/CtxEquiv/StorageObs.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/CtxEquiv/Source.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/CtxEquiv/Controls.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/CtxEquiv/AdversaryControls.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/CtxEquiv/RevertFml.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/RecursiveCopy.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/RecursiveStorage.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Raw.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Grammar.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Contract.lean` | [00-base.md](language.d/00-base.md) |  |
| `Scope.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Scoped.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/DispatchChain.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Checked.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/CheckedExact.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/PushSource.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Join.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Inlined.lean` | [00-base.md](language.d/00-base.md) |  |
| `Keccak.lean` | [00-base.md](language.d/00-base.md) |  |
| `Hashes.lean` | [00-base.md](language.d/00-base.md) |  |
| `Hash/Adaptive.lean` | [00-base.md](language.d/00-base.md) |  |
| `Hash/CollisionBound.lean` | [00-base.md](language.d/00-base.md) |  |
| `Storage/HashedLayout.lean` | [00-base.md](language.d/00-base.md) |  |
| `Storage/HashedLayoutEvm.lean` | [00-base.md](language.d/00-base.md) |  |
| `Storage/HashedKeccak.lean` | [00-base.md](language.d/00-base.md) |  |
| `Storage/HashedSeparation.lean` | [00-base.md](language.d/00-base.md) |  |
| `ERC7201.lean` | [00-base.md](language.d/00-base.md) |  |
| `Secp256k1.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Elab.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Elab/Context.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Elab/Values.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Elab/Lower.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Elab/SliceCopy.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Elab/Arms.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Elab/Stmt.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Quote.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/LoopWarnings.lean` | [00-base.md](language.d/00-base.md) |  |
| `Syntax/Splice.lean` | [00-base.md](language.d/00-base.md) |  |
| `FreshNames.lean` | [00-base.md](language.d/00-base.md) |  |
| `SpecSyntax.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/NoPanic.lean` | [00-base.md](language.d/00-base.md) |  |
| `Calculus/SoundPush.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Value.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Ops.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Storage.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/NumericLowering.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Storage/Values.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Storage/Ops.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Storage/Anon.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/StorageWt.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Heap.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/State.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Run.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Termination.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/LexMetrics.lean` | [00-base.md](language.d/00-base.md) |  |
| `Calculus/LexVariant.lean` | [00-base.md](language.d/00-base.md) |  |
| `Calculus/LexVariantSound.lean` | [00-base.md](language.d/00-base.md) |  |
| `Calculus/LexDiamond.lean` | [00-base.md](language.d/00-base.md) |  |
| `Calculus/LoopInvariantWk.lean` | [00-base.md](language.d/00-base.md) |  |
| `Calculus/Sound/LoopLexDiamond.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/LexVariant.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/LexDiamond.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/LexRuleSyntax.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/LexTermSize.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/Tactics/LexDiamond.lean` | [00-base.md](language.d/00-base.md) |  |
| `Calculus/Preconditions.lean` | [00-base.md](language.d/00-base.md) |  |
| `Calculus/FiniteMembership.lean` | [00-base.md](language.d/00-base.md) |  |
| `Calculus/FilteredMembership.lean` | [00-base.md](language.d/00-base.md) |  |
| `Tools/Preconditions.lean` | [00-base.md](language.d/00-base.md) |  |
| `Tools/DirectArithmetic.lean` | [00-base.md](language.d/00-base.md) |  |
| `Tools/DirectRuntime.lean` | [00-base.md](language.d/00-base.md) |  |
| `Tools/SourceCounterexample.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/Termination.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/LexMetrics.lean` | [00-base.md](language.d/00-base.md) |  |
| `Calculus/Sound/LoopLexErase.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/Tactics/LexAnnotations.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/Preconditions.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/SourceCounterexample.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/Tactics/FiniteSets.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/Tactics/FilteredSets.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RevertMemory.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RevertData.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/AbiEntry.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/AbiEntryProofs.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/AbiEntryChecks.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/AbiAccess.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/AbiAccessChecks.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/AllocBytes.lean` | [00-base.md](language.d/00-base.md) |  |
| `RevertBytes.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Deploy.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Transient.lean` | [00-base.md](language.d/00-base.md) |  |
| `Calculus/Transient.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/Tactics/TransientStorage.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/Tactics/TransientSourceImport.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Lifetime.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/ContractWorld.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/ContractWorldCertificates.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/TransientWorld.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Ends.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RevertOnly.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/ContractTypes.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/ScopedRuns.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/Tactics/ReferenceParameters.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/Tactics/ArrayShapeCopy.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/Tactics/OwnStructs.lean` | [00-base.md](language.d/00-base.md) |  |
| `Examples/Tactics/Inheritance.lean` | [00-base.md](language.d/00-base.md) |  |
| `Calculus/RefInputs.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RunWk.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/Dispatch.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RunFrame.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/DeferredSource.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/DeferredCallback.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/DeferredCorrespondence.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/NativeDeferred.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/NativeDeferredCallback.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RunFuel.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/RunAccel.lean` | [00-base.md](language.d/00-base.md) |  |
| `Update.lean` | [00-base.md](language.d/00-base.md) |  |
| `Signature.lean` | [00-base.md](language.d/00-base.md) |  |
| `Theorems.lean` | [00-base.md](language.d/00-base.md) |  |
| `Semantics/StaticCallState.lean` | [00-base.md](language.d/00-base.md) |  |
| `Solidity/Syntax/StringLaws.lean` | [cs1-string-length-laws.md](language.d/cs1-string-length-laws.md) |  |
| `Solidity/Examples/StringLaws.lean` | [cs1-string-length-laws.md](language.d/cs1-string-length-laws.md) |  |
| `Examples/FreshNamesLaw.lean` | [e2h-freshnames-law.md](language.d/e2h-freshnames-law.md) |  |
| `Hash/Bridge.lean` | [e4-hash-bridge.md](language.d/e4-hash-bridge.md) |  |
| `Hash/CollisionBridge.lean` | [e4-hash-bridge.md](language.d/e4-hash-bridge.md) |  |
| `Hash/CollisionBridgeCompiler.lean` | [e4-hash-bridge.md](language.d/e4-hash-bridge.md) |  |
| `Hash/CollisionBridgeControls.lean` | [e4-hash-bridge.md](language.d/e4-hash-bridge.md) |  |
| `Hash/CompilerCorrect.lean` | [e4b-hash-compiler-close.md](language.d/e4b-hash-compiler-close.md) |  |
| `Hash/CompilerCorrect/Prefix.lean` | [e4b-prefix.md](language.d/e4b-prefix.md) |  |
| `Syntax/Elab/MeasureV2.lean` | [elab-knot-measure.md](language.d/elab-knot-measure.md) |  |
| `Examples/ElabTotal/MeasureV2.lean` | [elab-knot-measure.md](language.d/elab-knot-measure.md) |  |
| `Syntax/Elab/MeasureV3.lean` | [elab-weighted-rank.md](language.d/elab-weighted-rank.md) |  |
| `Syntax/Elab/MeasureV3/Foundation.lean` | [elab-weighted-rank.md](language.d/elab-weighted-rank.md) |  |
| `Syntax/Elab/MeasureV3/Narrow.lean` | [elab-weighted-rank.md](language.d/elab-weighted-rank.md) |  |
| `Examples/ElabTotal/MeasureV3.lean` | [elab-weighted-rank.md](language.d/elab-weighted-rank.md) |  |
| `Syntax/Elab/MeasureV3/Preprocessing.lean` | [elab-weighted-rank.md](language.d/elab-weighted-rank.md) |  |
| `Correctness/Elab/KnotEdges.lean` | [elaborator-knot-edges.md](language.d/elaborator-knot-edges.md) |  |
| `Examples/ElabTotal/KnotEdges.lean` | [elaborator-knot-edges.md](language.d/elaborator-knot-edges.md) |  |
| `Examples/ElabTotal/Stmts.lean` | [et1-elab-stmts-total.md](language.d/et1-elab-stmts-total.md) |  |
| `Examples/ElabTotal/Context.lean` | [et2-context.md](language.d/et2-context.md) |  |
| `Examples/ElabTotal/Lower.lean` | [et2-lower.md](language.d/et2-lower.md) |  |
| `Examples/ElabTotal/Values.lean` | [et2-values.md](language.d/et2-values.md) |  |
| `Examples/ElabTotal/AbiFnType.lean` (H1359) | [et2v-abifntype-total.md](language.d/et2v-abifntype-total.md) |  |
| `Examples/ElabTotal/AbiTyExpr.lean` (H1359) | [et2v-abityexpr-total.md](language.d/et2v-abityexpr-total.md) |  |
| `Syntax/Elab/Values.lean` (total helpers) | [et2v-values-helpers-total.md](language.d/et2v-values-helpers-total.md) |  |
| `Syntax/Elab/Values.lean` (total helpers, `bytesPure`) | [et2v-values-helpers-total.md](language.d/et2v-values-helpers-total.md) |  |
| `Syntax/Elab/Values.lean` (total helpers, `narrowWholeUse?`) | [et2v-values-helpers-total.md](language.d/et2v-values-helpers-total.md) |  |
| `Examples/ElabTotal/Values.lean` (H1359) | [et2v-values-helpers-total.md](language.d/et2v-values-helpers-total.md) |  |
| `Syntax/Elab/Values.lean` (total ABI helpers) | [et2v-values-helpers-total.md](language.d/et2v-values-helpers-total.md) |  |
| `Correctness/Elab/Total.lean` | [et3-elab-knot-total.md](language.d/et3-elab-knot-total.md) |  |
| `Syntax/Elab/CallMeasure.lean` | [et3-elab-knot-total.md](language.d/et3-elab-knot-total.md) |  |
| `Syntax/Elab/CallOutput.lean` | [et3-elab-knot-total.md](language.d/et3-elab-knot-total.md) |  |
| `Correctness/Elab/Congruence.lean` | [et3-elab-knot-total.md](language.d/et3-elab-knot-total.md) |  |
| `Correctness/Elab/Congruence.lean` | [et3-elab-knot-total.md](language.d/et3-elab-knot-total.md) |  |
| `Syntax/Elab/Measure.lean` | [et3a-elab-measure-spike.md](language.d/et3a-elab-measure-spike.md) |  |
| `Examples/ElabTotal/Measure.lean` | [et3a-elab-measure-spike.md](language.d/et3a-elab-measure-spike.md) |  |
| `Syntax/Elab/Guard.lean` | [et3b-elab-guard.md](language.d/et3b-elab-guard.md) |  |
| `Examples/ElabTotal/Guard.lean` | [et3b-elab-guard.md](language.d/et3b-elab-guard.md) |  |
| `Correctness/Elab/KnotStable/HoistArrayConditional.lean` | [hoist-array-cut-helper.md](language.d/hoist-array-cut-helper.md) |  |
| `Examples/ElabTotal/HoistArrayConditional.lean` | [hoist-array-cut-helper.md](language.d/hoist-array-cut-helper.md) |  |
| `Correctness/Elab/KnotStable/HoistAssignmentEntry.lean` | [hoist-assignment-entry-cut.md](language.d/hoist-assignment-entry-cut.md) |  |
| `Examples/ElabTotal/HoistAssignmentEntry.lean` | [hoist-assignment-entry-cut.md](language.d/hoist-assignment-entry-cut.md) |  |
| `Examples/ElabTotal/HoistBytesIndexEntry.lean` | [hoist-bytes-index-entry-cut.md](language.d/hoist-bytes-index-entry-cut.md) |  |
| `Correctness/Elab/KnotStable/HoistCompoundAssignmentEntry.lean` | [hoist-compound-assignment-entry-cut.md](language.d/hoist-compound-assignment-entry-cut.md) |  |
| `Examples/ElabTotal/HoistCompoundAssignmentEntry.lean` | [hoist-compound-assignment-entry-cut.md](language.d/hoist-compound-assignment-entry-cut.md) |  |
| `Correctness/Elab/KnotStable/HoistConversionConditional.lean` | [hoist-conversion-cut-helper.md](language.d/hoist-conversion-cut-helper.md) |  |
| `Examples/ElabTotal/HoistConversionConditional.lean` | [hoist-conversion-cut-helper.md](language.d/hoist-conversion-cut-helper.md) |  |
| `Correctness/Elab/KnotStable/HoistCallResultConditional.lean` | [hoist-declared-call-result-cut-helper-re.md](language.d/hoist-declared-call-result-cut-helper-re.md) |  |
| `Examples/ElabTotal/HoistCallResultConditional.lean` | [hoist-declared-call-result-cut-helper-re.md](language.d/hoist-declared-call-result-cut-helper-re.md) |  |
| `Correctness/Elab/KnotStable/HoistFunctionValueConditional.lean` | [hoist-function-value-cut-helper.md](language.d/hoist-function-value-cut-helper.md) |  |
| `Examples/ElabTotal/HoistFunctionValueConditional.lean` | [hoist-function-value-cut-helper.md](language.d/hoist-function-value-cut-helper.md) |  |
| `Examples/ElabTotal/HoistSliceCopyEntry.lean` | [hoist-slice-copy-entry-cut.md](language.d/hoist-slice-copy-entry-cut.md) |  |
| `Correctness/Elab/KnotStable/HoistSliceConditional.lean` | [hoist-slice-cut-helper.md](language.d/hoist-slice-cut-helper.md) |  |
| `Examples/ElabTotal/HoistSliceConditional.lean` | [hoist-slice-cut-helper.md](language.d/hoist-slice-cut-helper.md) |  |
| `Correctness/Elab/KnotStable/HoistStructConditional.lean` | [hoist-struct-literal-cut-helper.md](language.d/hoist-struct-literal-cut-helper.md) |  |
| `Examples/ElabTotal/HoistStructConditional.lean` | [hoist-struct-literal-cut-helper.md](language.d/hoist-struct-literal-cut-helper.md) |  |
| `Solidity/Semantics/Storage/TypeLayout.lean` | [is0c-h-typelayout.md](language.d/is0c-h-typelayout.md) |  |
| `Solidity/Semantics/IntrinsicStorage/Layout.lean` | [is0c-layout.md](language.d/is0c-layout.md) |  |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Calls.lean` | [is0c-pre-calls.md](language.d/is0c-pre-calls.md) |  |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Calls/Checks.lean` | [is0c-pre-calls.md](language.d/is0c-pre-calls.md) |  |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Frames.lean` | [is0c-pre-frames.md](language.d/is0c-pre-frames.md) |  |
| `Solidity/Examples/IntrinsicStorage/Preimages/Frames.lean` | [is0c-pre-frames.md](language.d/is0c-pre-frames.md) |  |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Ops.lean` | [is0c-pre-ops.md](language.d/is0c-pre-ops.md) |  |
| `Solidity/Examples/IntrinsicStorage/Preimages/Ops.lean` | [is0c-pre-ops.md](language.d/is0c-pre-ops.md) |  |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Run/Control.lean` | [is0c-pre-run-control.md](language.d/is0c-pre-run-control.md) |  |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Run/Control/Checks.lean` | [is0c-pre-run-control.md](language.d/is0c-pre-run-control.md) |  |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Run.lean` | [is0c-pre-run.md](language.d/is0c-pre-run.md) |  |
| `Solidity/Semantics/IntrinsicStorage/Preimages/Run/Checks.lean` | [is0c-pre-run.md](language.d/is0c-pre-run.md) |  |
| `Solidity/Correctness/IntrinsicSession/Run.lean` | [is0d-session-run.md](language.d/is0d-session-run.md) |  |
| `Solidity/Examples/IntrinsicSession/Run.lean` | [is0d-session-run.md](language.d/is0d-session-run.md) |  |
| `Solidity/Correctness/IntrinsicSession/Step.lean` | [is0d-session-step.md](language.d/is0d-session-step.md) |  |
| `Solidity/Examples/IntrinsicSession/Step.lean` | [is0d-session-step.md](language.d/is0d-session-step.md) |  |
| `Solidity/Correctness/IntrinsicSession/Spec.lean` | [is0e-session-spec.md](language.d/is0e-session-spec.md) |  |
| `Solidity/Correctness/IntrinsicSession/View.lean` | [is0e-session-spec.md](language.d/is0e-session-spec.md) |  |
| `Solidity/Examples/IntrinsicSession/Spec.lean` | [is0e-session-spec.md](language.d/is0e-session-spec.md) |  |
| `Solidity/Correctness/IntrinsicSession/Laws/Boundary.lean` | [is0p-laws-boundary.md](language.d/is0p-laws-boundary.md) |  |
| `Solidity/Examples/IntrinsicSession/Laws/Boundary.lean` | [is0p-laws-boundary.md](language.d/is0p-laws-boundary.md) |  |
| `Solidity/Correctness/IntrinsicSession/Laws/Frames.lean` | [is0p-laws-frames.md](language.d/is0p-laws-frames.md) |  |
| `Solidity/Correctness/IntrinsicSession/Laws/Frames/Steps.lean` | [is0p-laws-frames.md](language.d/is0p-laws-frames.md) |  |
| `Solidity/Examples/IntrinsicSession/Laws/Frames.lean` | [is0p-laws-frames.md](language.d/is0p-laws-frames.md) |  |
| `Solidity/Correctness/IntrinsicSession/Laws/Structure.lean` | [is0p-laws-structure.md](language.d/is0p-laws-structure.md) |  |
| `Solidity/Examples/IntrinsicSession/Laws/Structure.lean` | [is0p-laws-structure.md](language.d/is0p-laws-structure.md) |  |
| `Solidity/Correctness/IntrinsicSession/Laws/Common.lean` | [is0p0-session-invariants.md](language.d/is0p0-session-invariants.md) |  |
| `Solidity/Examples/IntrinsicSession/Laws/Common.lean` | [is0p0-session-invariants.md](language.d/is0p0-session-invariants.md) |  |
| `Solidity/Correctness/IntrinsicSession/Storage/Fuel.lean` | [is1-storage-accounting.md](language.d/is1-storage-accounting.md) |  |
| `Solidity/Correctness/IntrinsicSession/Storage/Frames.lean` | [is1-storage-accounting.md](language.d/is1-storage-accounting.md) |  |
| `Solidity/Correctness/IntrinsicSession/Storage/Session.lean` | [is1-storage-accounting.md](language.d/is1-storage-accounting.md) |  |
| `Solidity/Examples/IntrinsicStorage/Accounting.lean` | [is1-storage-accounting.md](language.d/is1-storage-accounting.md) |  |
| `Solidity/Correctness/IntrinsicSession/Storage/Control.lean` | [is1-storage-accounting.md](language.d/is1-storage-accounting.md) |  |
| `Solidity/Correctness/IntrinsicSession/Storage/Program.lean` | [is1-storage-accounting.md](language.d/is1-storage-accounting.md) |  |
| `Solidity/Correctness/IntrinsicSession/Storage/Complete.lean` | [is1-storage-accounting.md](language.d/is1-storage-accounting.md) |  |
| `Solidity/Correctness/IntrinsicSession/Storage.lean` | [is1-storage-accounting.md](language.d/is1-storage-accounting.md) |  |
| `Correctness/IntrinsicSession/Main.lean` | [is2-session-semantics-close.md](language.d/is2-session-semantics-close.md) |  |
| `Examples/ElabTotal/UncheckedNegationProducerV2.lean` | [ls3u-negation-producer-semantic-repair.md](language.d/ls3u-negation-producer-semantic-repair.md) |  |
| `Syntax/Elab/UncheckedNegationProducerV2.lean` | [ls3u-negation-producer-semantic-repair.md](language.d/ls3u-negation-producer-semantic-repair.md) |  |
| `Examples/ElabTotal/UncheckedQuotRemProducerV2.lean` | [ls3u-unchecked-quotrem-producer-repair.md](language.d/ls3u-unchecked-quotrem-producer-repair.md) |  |
| `Syntax/Elab/UncheckedQuotRemProducerV2/CaptureLaws.lean` | [ls3u-unchecked-quotrem-producer-repair.md](language.d/ls3u-unchecked-quotrem-producer-repair.md) |  |
| `Syntax/Elab/UncheckedQuotRemProducerV2/WideningCaptureLaws.lean` | [ls3u-unchecked-quotrem-producer-repair.md](language.d/ls3u-unchecked-quotrem-producer-repair.md) |  |
| `Syntax/Elab/UncheckedQuotRemProducerV2/WideningReceiptLaws.lean` | [ls3u-unchecked-quotrem-producer-repair.md](language.d/ls3u-unchecked-quotrem-producer-repair.md) |  |
| `Syntax/Elab/CallFrameIntegrationV2.lean` | [ls3v-p3-traced-integration.md](language.d/ls3v-p3-traced-integration.md) |  |
| `Examples/ElabTotal/CallFrameIntegrationV2.lean` | [ls3v-p3-traced-integration.md](language.d/ls3v-p3-traced-integration.md) |  |
| `elabCallRetCoreTraceV2_erase` | [ls3v-p3-traced-integration.md](language.d/ls3v-p3-traced-integration.md) |  |
| `elabCallRetWithTraceV2_erase` | [ls3v-p3-traced-integration.md](language.d/ls3v-p3-traced-integration.md) |  |
| `elabCallRetWithTraceV2_eq_ok_iff` | [ls3v-p3-traced-integration.md](language.d/ls3v-p3-traced-integration.md) |  |
| `elabCallRetCore_eq_ok_iff_traceV2` | [ls3v-p3-traced-integration.md](language.d/ls3v-p3-traced-integration.md) |  |
| `elabCallRetWith_eq_ok_iff_traceV2` | [ls3v-p3-traced-integration.md](language.d/ls3v-p3-traced-integration.md) |  |
| `elabCallRetWith_eq_ok_iff_traceV2_decomp` | [ls3v-p3-traced-integration.md](language.d/ls3v-p3-traced-integration.md) |  |
| `elabCallRetCoreTraceV2_integration_eq`, `elabCallRetWithTraceV2_integration_eq` | [ls3v-p3-traced-integration.md](language.d/ls3v-p3-traced-integration.md) |  |
| Re-entry, body counter dominates (start 7, re-entry 8, final `([], 9)`, starts unchanged) | [ls3v-traced-regression-validation.md](language.d/ls3v-traced-regression-validation.md) |  |
| Reused frame is a no-op (no callback, no event, state `([], 7)`, starts unchanged) | [ls3v-traced-regression-validation.md](language.d/ls3v-traced-regression-validation.md) |  |
| `Syntax/QuoteMemoV2.lean` | [quote-memo.md](language.d/quote-memo.md) |  |
| `Examples/Syntax/QuoteMemoV2.lean` | [quote-memo.md](language.d/quote-memo.md) |  |
| `Correctness/Elab/KnotStable/StmtTraceExistence/IntermediateV2.lean` | [selected-statement-cut.md](language.d/selected-statement-cut.md) |  |
| `Examples/ElabTotal/StmtTraceExistence/IntermediateV2.lean` | [selected-statement-cut.md](language.d/selected-statement-cut.md) |  |
| — | [v08-audit-stream.md](language.d/v08-audit-stream.md) |  |
| `tests/h62/item4/generic-v08/IntrinsicWidthsV2.lean` | [v08-width-v2.md](language.d/v08-width-v2.md) |  |
| `Syntax/NumericV2.lean` | [vy1-words-numeric-v2.md](language.d/vy1-words-numeric-v2.md) |  |
| `Syntax/NumericV2Correct.lean` | [vy1-words-numeric-v2.md](language.d/vy1-words-numeric-v2.md) |  |
| `Syntax/NumericV2Controls.lean` | [vy1-words-numeric-v2.md](language.d/vy1-words-numeric-v2.md) |  |
| `Correctness/Elab/AbiDecodeCongruence.lean` | [w1-abi-decode-agreement.md](language.d/w1-abi-decode-agreement.md) |  |
| `Examples/ElabTotal/AbiDecodeCongruence.lean` | [w1-abi-decode-agreement.md](language.d/w1-abi-decode-agreement.md) |  |
| `Solidity/Correctness/Elab/HashCongruence.lean` | [w1-hash-callback-agreement.md](language.d/w1-hash-callback-agreement.md) |  |
| `Solidity/Examples/ElabTotal/HashCongruence.lean` | [w1-hash-callback-agreement.md](language.d/w1-hash-callback-agreement.md) |  |
| `Solidity/Correctness/Elab/HoistCongruence.lean` | [w1-hoist-arm-congruence.md](language.d/w1-hoist-arm-congruence.md) |  |
| `Solidity/Examples/ElabTotal/HoistCongruence.lean` | [w1-hoist-arm-congruence.md](language.d/w1-hoist-arm-congruence.md) |  |
| `Solidity/Correctness/Elab/HoistEncodeCongruence.lean` | [w1-hoist-encode-congruence.md](language.d/w1-hoist-encode-congruence.md) |  |
| `Solidity/Examples/ElabTotal/HoistEncodeCongruence.lean` | [w1-hoist-encode-congruence.md](language.d/w1-hoist-encode-congruence.md) |  |
| `Correctness/Elab/KernelAssembly.lean` | [w1-kernel-assembly.md](language.d/w1-kernel-assembly.md) |  |
| `Examples/ElabTotal/KernelAssembly.lean` | [w1-kernel-assembly.md](language.d/w1-kernel-assembly.md) |  |
| `Correctness/Elab/StmtCongruence` | [w1-stmt-arm-congruence.md](language.d/w1-stmt-arm-congruence.md) |  |
| `Examples/ElabTotal/StmtCongruence` | [w1-stmt-arm-congruence.md](language.d/w1-stmt-arm-congruence.md) |  |
| `Correctness/Elab/CallBodyCut.lean` | [w1t-call-body-cut-agreement.md](language.d/w1t-call-body-cut-agreement.md) |  |
| `Examples/ElabTotal/CallBodyCut.lean` | [w1t-call-body-cut-agreement.md](language.d/w1t-call-body-cut-agreement.md) |  |
| `Solidity/Correctness/Elab/CallDispatchCaptures.lean` | [w1t-call-dispatch-captures-bounds.md](language.d/w1t-call-dispatch-captures-bounds.md) |  |
| `Solidity/Examples/ElabTotal/CallDispatchCaptures.lean` | [w1t-call-dispatch-captures-bounds.md](language.d/w1t-call-dispatch-captures-bounds.md) |  |
| `Solidity/Correctness/Elab/KnotStable/CallDispatchConditional.lean` | [w1t-call-dispatch-cut-proof-adopt.md](language.d/w1t-call-dispatch-cut-proof-adopt.md) |  |
| `Solidity/Correctness/Elab/KnotStable/CallDispatchConditional/Checks.lean` | [w1t-call-dispatch-cut-proof-adopt.md](language.d/w1t-call-dispatch-cut-proof-adopt.md) |  |
| `Correctness/Elab/HoistArithmeticCongruence.lean` | [w1t-hoist-arithmetic-agreement.md](language.d/w1t-hoist-arithmetic-agreement.md) |  |
| `Examples/ElabTotal/HoistArithmeticCongruence.lean` | [w1t-hoist-arithmetic-agreement.md](language.d/w1t-hoist-arithmetic-agreement.md) |  |
| `Correctness/Elab/HoistArrayCongruence.lean` | [w1t-hoist-array-agreement.md](language.d/w1t-hoist-array-agreement.md) |  |
| `Examples/ElabTotal/HoistArrayCongruence.lean` | [w1t-hoist-array-agreement.md](language.d/w1t-hoist-array-agreement.md) |  |
| `Solidity/Correctness/Elab/HoistArrayMeasure.lean` | [w1t-hoist-array-callback-measures.md](language.d/w1t-hoist-array-callback-measures.md) |  |
| `Solidity/Examples/ElabTotal/HoistArrayMeasure.lean` | [w1t-hoist-array-callback-measures.md](language.d/w1t-hoist-array-callback-measures.md) |  |
| `Correctness/Elab/HoistBasicCongruence.lean` | [w1t-hoist-basic-agreement.md](language.d/w1t-hoist-basic-agreement.md) |  |
| `Examples/ElabTotal/HoistBasicCongruence.lean` | [w1t-hoist-basic-agreement.md](language.d/w1t-hoist-basic-agreement.md) |  |
| `Correctness/Elab/HoistBranchCongruence.lean` | [w1t-hoist-branch-agreement.md](language.d/w1t-hoist-branch-agreement.md) |  |
| `Examples/ElabTotal/HoistBranchCongruence.lean` | [w1t-hoist-branch-agreement.md](language.d/w1t-hoist-branch-agreement.md) |  |
| `Correctness/Elab/KnotStable/HoistConditional.lean` | [w1t-hoist-cut-conditional.md](language.d/w1t-hoist-cut-conditional.md) |  |
| `Examples/ElabTotal/HoistConditional.lean` | [w1t-hoist-cut-conditional.md](language.d/w1t-hoist-cut-conditional.md) |  |
| `Correctness/Elab/KnotStable/HoistDecodeConditional.lean` | [w1t-hoist-decode-cut-helper.md](language.d/w1t-hoist-decode-cut-helper.md) |  |
| `Examples/ElabTotal/HoistDecodeConditional.lean` | [w1t-hoist-decode-cut-helper.md](language.d/w1t-hoist-decode-cut-helper.md) |  |
| `Correctness/Elab/KnotStable/HoistHashConditional.lean` | [w1t-hoist-hash-cut-helper.md](language.d/w1t-hoist-hash-cut-helper.md) |  |
| `Examples/ElabTotal/HoistHashConditional.lean` | [w1t-hoist-hash-cut-helper.md](language.d/w1t-hoist-hash-cut-helper.md) |  |
| `Correctness/Elab/HoistPowerCongruence.lean` | [w1t-hoist-power-agreement.md](language.d/w1t-hoist-power-agreement.md) |  |
| `Examples/ElabTotal/HoistPowerCongruence.lean` | [w1t-hoist-power-agreement.md](language.d/w1t-hoist-power-agreement.md) |  |
| `Correctness/Elab/HoistSliceCopyCongruence.lean` | [w1t-hoist-slice-copy-agreement.md](language.d/w1t-hoist-slice-copy-agreement.md) |  |
| `Examples/ElabTotal/HoistSliceCopyCongruence.lean` | [w1t-hoist-slice-copy-agreement.md](language.d/w1t-hoist-slice-copy-agreement.md) |  |
| `Correctness/Elab/HoistSliceIndexCongruence.lean` | [w1t-hoist-slice-index-agreement.md](language.d/w1t-hoist-slice-index-agreement.md) |  |
| `Examples/ElabTotal/HoistSliceIndexCongruence.lean` | [w1t-hoist-slice-index-agreement.md](language.d/w1t-hoist-slice-index-agreement.md) |  |
| `Correctness/Elab/HoistViewCongruence.lean` | [w1t-hoist-view-agreement.md](language.d/w1t-hoist-view-agreement.md) |  |
| `Examples/ElabTotal/HoistViewCongruence.lean` | [w1t-hoist-view-agreement.md](language.d/w1t-hoist-view-agreement.md) |  |
| `Correctness/Elab/HoistWriteCongruence.lean` | [w1t-hoist-write-agreement.md](language.d/w1t-hoist-write-agreement.md) |  |
| `Examples/ElabTotal/HoistWriteCongruence.lean` | [w1t-hoist-write-agreement.md](language.d/w1t-hoist-write-agreement.md) |  |
| `Correctness/Elab/CallExternalDispatch.lean` | [w1t-knot-call-external-dispatch-agreement.md](language.d/w1t-knot-call-external-dispatch-agreement.md) |  |
| `Examples/ElabTotal/CallExternalDispatch.lean` | [w1t-knot-call-external-dispatch-agreement.md](language.d/w1t-knot-call-external-dispatch-agreement.md) |  |
| `Solidity/Correctness/Elab/CallInternalDispatch.lean` | [w1t-knot-call-internal-dispatch-agreement.md](language.d/w1t-knot-call-internal-dispatch-agreement.md) |  |
| `Solidity/Examples/ElabTotal/CallInternalDispatch.lean` | [w1t-knot-call-internal-dispatch-agreement.md](language.d/w1t-knot-call-internal-dispatch-agreement.md) |  |
| `Solidity/Correctness/Elab/CallMemoryDispatch.lean` | [w1t-knot-call-memory-agreement.md](language.d/w1t-knot-call-memory-agreement.md) |  |
| `Solidity/Examples/ElabTotal/CallMemoryDispatch.lean` | [w1t-knot-call-memory-agreement.md](language.d/w1t-knot-call-memory-agreement.md) |  |
| `Solidity/Correctness/Elab/CallValueCongruence.lean` | [w1t-knot-call-value-agreement.md](language.d/w1t-knot-call-value-agreement.md) |  |
| `Solidity/Examples/ElabTotal/CallValueCongruence.lean` | [w1t-knot-call-value-agreement.md](language.d/w1t-knot-call-value-agreement.md) |  |
| `Syntax/Elab/KnotV2.lean` | [w1t-knot-def.md](language.d/w1t-knot-def.md) |  |
| `Examples/ElabTotal/KnotV2.lean` | [w1t-knot-def.md](language.d/w1t-knot-def.md) |  |
| `Correctness/Elab/KnotLaws/Fix.lean` | [w1t-knot-laws-fix.md](language.d/w1t-knot-laws-fix.md) |  |
| `Examples/ElabTotal/KnotLaws/Fix.lean` | [w1t-knot-laws-fix.md](language.d/w1t-knot-laws-fix.md) |  |
| `Correctness/Elab/KnotLaws/Induction.lean` | [w1t-knot-laws-induction.md](language.d/w1t-knot-laws-induction.md) |  |
| `Examples/ElabTotal/KnotLaws/Induction.lean` | [w1t-knot-laws-induction.md](language.d/w1t-knot-laws-induction.md) |  |
| `Correctness/Elab/KnotLaws/Names.lean` | [w1t-knot-laws-names-rest.md](language.d/w1t-knot-laws-names-rest.md) |  |
| `Examples/ElabTotal/KnotLaws/Names.lean` | [w1t-knot-laws-names-rest.md](language.d/w1t-knot-laws-names-rest.md) |  |
| `Correctness/Elab/KnotV2.lean` | [w1t-knot-laws.md](language.d/w1t-knot-laws.md) |  |
| `Examples/ElabTotal/KnotV2Laws.lean` | [w1t-knot-laws.md](language.d/w1t-knot-laws.md) |  |
| `Correctness/Elab/StmtClosureCongruence.lean` | [w1t-knot-stmt-slice-agreement.md](language.d/w1t-knot-stmt-slice-agreement.md) |  |
| `Examples/ElabTotal/StmtClosureCongruence.lean` | [w1t-knot-stmt-slice-agreement.md](language.d/w1t-knot-stmt-slice-agreement.md) |  |
| `Correctness/Elab/StmtClosureTry.lean` | [w1t-knot-stmt-try.md](language.d/w1t-knot-stmt-try.md) |  |
| `Examples/ElabTotal/StmtClosureTry.lean` | [w1t-knot-stmt-try.md](language.d/w1t-knot-stmt-try.md) |  |
| `Syntax/Elab/NarrowPreprocessingHeight.lean` | [w1t-narrow-division-height.md](language.d/w1t-narrow-division-height.md) |  |
| `Syntax/Elab/NarrowBounds.lean` | [w1t-narrow-preprocessing-bounds.md](language.d/w1t-narrow-preprocessing-bounds.md) |  |
| `Examples/ElabTotal/NarrowBounds.lean` | [w1t-narrow-preprocessing-bounds.md](language.d/w1t-narrow-preprocessing-bounds.md) |  |
| `Syntax/Elab/NarrowPreprocessingTraversal.lean` | [w1t-narrow-preprocessing-traversal.md](language.d/w1t-narrow-preprocessing-traversal.md) |  |
| `Examples/ElabTotal/NarrowPreprocessingTraversal.lean` | [w1t-narrow-preprocessing-traversal.md](language.d/w1t-narrow-preprocessing-traversal.md) |  |
| `Correctness/Elab/CaptureAtoms.lean` | [w1t-power-capture-producer-extraction.md](language.d/w1t-power-capture-producer-extraction.md) |  |
| `Correctness/Elab/PowerBody.lean` | [w1t-power-capture-producer-extraction.md](language.d/w1t-power-capture-producer-extraction.md) |  |
| `Syntax/Elab/MeasureV3/SlicePrelude.lean` | [w1t-slice-prelude-potential-rest.md](language.d/w1t-slice-prelude-potential-rest.md) |  |
| `Examples/ElabTotal/MeasureV3SlicePrelude.lean` | [w1t-slice-prelude-potential-rest.md](language.d/w1t-slice-prelude-potential-rest.md) |  |
| `Examples/ElabTotal/KnotStableHoist.lean` | [w1t-stable-hoist.md](language.d/w1t-stable-hoist.md) |  |
| `Syntax/Elab/StatementPreprocessingControl.lean` | [w1t-statement-preprocessing-control.md](language.d/w1t-statement-preprocessing-control.md) |  |
| `Examples/ElabTotal/StatementPreprocessingControl.lean` | [w1t-statement-preprocessing-control.md](language.d/w1t-statement-preprocessing-control.md) |  |
| `Correctness/Elab/StmtClosureFallback.lean` | [w1t-stmt-closure-fallback.md](language.d/w1t-stmt-closure-fallback.md) |  |
| `Examples/ElabTotal/StmtClosureFallback.lean` | [w1t-stmt-closure-fallback.md](language.d/w1t-stmt-closure-fallback.md) |  |
| `Correctness/Elab/KnotStable/StmtTraceExistence/Hoist.lean` | [w1t-stmt-hoist-trace.md](language.d/w1t-stmt-hoist-trace.md) |  |
| `Examples/ElabTotal/StmtTraceExistence/Hoist.lean` | [w1t-stmt-hoist-trace.md](language.d/w1t-stmt-hoist-trace.md) |  |
| `Correctness/Elab/KnotStable/StmtLoopConditional.lean` | [w1t-stmt-loop-cut-conditional-rest.md](language.d/w1t-stmt-loop-cut-conditional-rest.md) |  |
| `Examples/ElabTotal/StmtLoopConditional.lean` | [w1t-stmt-loop-cut-conditional-rest.md](language.d/w1t-stmt-loop-cut-conditional-rest.md) |  |
| `Correctness/Elab/KnotStable/StmtReceiverPushConditional.lean` | [w1t-stmt-receiver-push-cut-helper-rest.md](language.d/w1t-stmt-receiver-push-cut-helper-rest.md) |  |
| `Examples/ElabTotal/StmtReceiverPushConditional.lean` | [w1t-stmt-receiver-push-cut-helper-rest.md](language.d/w1t-stmt-receiver-push-cut-helper-rest.md) |  |
| `Correctness/Elab/KnotStable/StmtTryConditional.lean` | [w1t-stmt-try-cut-helper.md](language.d/w1t-stmt-try-cut-helper.md) |  |
| `Examples/ElabTotal/StmtTryConditional.lean` | [w1t-stmt-try-cut-helper.md](language.d/w1t-stmt-try-cut-helper.md) |  |
| `Goals/Panic.lean` | [w3b-panic-bind.md](language.d/w3b-panic-bind.md) |  |
| `Correctness/Panic/Main.lean` | [w3b-panic-bind.md](language.d/w3b-panic-bind.md) |  |
| `Examples/Goals/Panic.lean` | [w3b-panic-bind.md](language.d/w3b-panic-bind.md) |  |
| `Correctness/Panic/Guards/Arith.lean` | [w3c1-panic-guards-arith.md](language.d/w3c1-panic-guards-arith.md) |  |
| `Examples/Panic/GuardsArith.lean` | [w3c1-panic-guards-arith.md](language.d/w3c1-panic-guards-arith.md) |  |
| `Correctness/Panic/Guards/State.lean` | [w3c2-panic-guards-state.md](language.d/w3c2-panic-guards-state.md) |  |
| `Examples/Panic/GuardsState.lean` | [w3c2-panic-guards-state.md](language.d/w3c2-panic-guards-state.md) |  |
| `Correctness/Panic/Capture.lean` | [w3c3-panic-capture-order.md](language.d/w3c3-panic-capture-order.md) |  |
| `Examples/Panic/Capture.lean` | [w3c3-panic-capture-order.md](language.d/w3c3-panic-capture-order.md) |  |
| `Correctness/Panic/Dispatch.lean` | [w3d-panic-dispatch.md](language.d/w3d-panic-dispatch.md) |  |
| `Goals/PanicSource.lean` | [w3d-panic-dispatch.md](language.d/w3d-panic-dispatch.md) |  |
| `Examples/Goals/PanicSource.lean` | [w3d-panic-dispatch.md](language.d/w3d-panic-dispatch.md) |  |
| `Semantics/Panic/Eval.lean` | [w3e-panic-eval.md](language.d/w3e-panic-eval.md) |  |
| `Examples/Panic/Eval.lean` | [w3e-panic-eval.md](language.d/w3e-panic-eval.md) |  |
| `Semantics/Panic/Source.lean` | [w3p-panic-source.md](language.d/w3p-panic-source.md) |  |
| `Syntax/Elab/Panic.lean` | [w3p-panic-source.md](language.d/w3p-panic-source.md) |  |
| `Examples/Panic/Source.lean` | [w3p-panic-source.md](language.d/w3p-panic-source.md) |  |
| `Semantics/Panic/Result.lean` | [w3r-panic-result.md](language.d/w3r-panic-result.md) |  |
| `Examples/Panic/Result.lean` | [w3r-panic-result.md](language.d/w3r-panic-result.md) |  |
| `Semantics/Panic/Origins.lean` | [w3s-panic-origins.md](language.d/w3s-panic-origins.md) |  |
| `Semantics/Panic/Run/Loop.lean` | [w3u-panic-run.md](language.d/w3u-panic-run.md) |  |
| `Semantics/Panic/Run/Calls.lean` | [w3u-panic-run.md](language.d/w3u-panic-run.md) |  |
| `Semantics/Panic/Run/Control.lean` | [w3u-panic-run.md](language.d/w3u-panic-run.md) |  |
| `Semantics/Panic/Run/Tests.lean` | [w3u-panic-run.md](language.d/w3u-panic-run.md) |  |
| `Semantics/Panic/Run/Checked.lean` | [w3u-panic-run.md](language.d/w3u-panic-run.md) |  |
| `Semantics/Panic/Run/Updates.lean` | [w3u-panic-run.md](language.d/w3u-panic-run.md) |  |
| `Semantics/Panic/Run/UpdateProofs.lean` | [w3u-panic-run.md](language.d/w3u-panic-run.md) |  |
| `Semantics/Panic/Run/UpdateTests.lean` | [w3u-panic-run.md](language.d/w3u-panic-run.md) |  |
| `Semantics/Panic/Run.lean` | [w3u-panic-run.md](language.d/w3u-panic-run.md) |  |
| `Semantics/Panic/Run/Receivers.lean` | [w3u-panic-run.md](language.d/w3u-panic-run.md) |  |
| `Semantics/Panic/Run/Data.lean` | [w3u-panic-run.md](language.d/w3u-panic-run.md) |  |
| `Semantics/Panic/Run/Contracts.lean` | [w3u-panic-run.md](language.d/w3u-panic-run.md) |  |
| `Semantics/Panic/Run/RunTests.lean` | [w3u-panic-run.md](language.d/w3u-panic-run.md) |  |
| `Correctness/Panic/Provenance.lean` | [w3y-panic-provenance.md](language.d/w3y-panic-provenance.md) |  |
| `Examples/Goals/PanicProvenance.lean` | [w3y-panic-provenance.md](language.d/w3y-panic-provenance.md) |  |
| `Correctness/Panic/Provenance/Eval.lean` | [w3y1-provenance-eval.md](language.d/w3y1-provenance-eval.md) |  |
| `Examples/Panic/ProvenanceEval.lean` | [w3y1-provenance-eval.md](language.d/w3y1-provenance-eval.md) |  |
| `Correctness/Panic/Provenance/Control.lean` | [w3y2-control.md](language.d/w3y2-control.md) |  |
| `Examples/Panic/ProvenanceControl.lean` | [w3y2-control.md](language.d/w3y2-control.md) |  |
| `Correctness/Panic/Provenance/Updates.lean` | [w3y2-updates.md](language.d/w3y2-updates.md) |  |
| `Examples/Panic/ProvenanceUpdates.lean` | [w3y2-updates.md](language.d/w3y2-updates.md) |  |
