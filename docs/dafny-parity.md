# Dafny features relevant to Solidity

The audit pins [dafny-lang/dafny at `de36f2ec1f9c530080eff7929ae28229f45da069`](https://github.com/dafny-lang/dafny/tree/de36f2ec1f9c530080eff7929ae28229f45da069), inspected on 2026-10-26, and compares it with local baseline `c0a15907`, assessed on 2026-12-22.
The [machine-readable inventory](dafny-features.json) records 36 feature families,
23 inspected upstream files and their Git blob IDs, source sections, local
implementation evidence, assessments and next actions. `localBaseline` is
the checkout all 36 families were last assessed against (the first audit used
`23d23377`); [the implementation notes](feature-work/dafny-verification.md) record the first additions. Reference-manual
chapters 3–15 are represented; the types file also contains chapter 6.

This is a selected-section review of language, verification and tooling families.
It does not enumerate every Dafny AST constructor, establish semantic equivalence,
or assert that every feature has been implemented. Local evidence identifies
implementation or its boundary; a path by itself is not a proof of parity.
**Shown by** names the declarations and tests (`shownBy` in the inventory) that
show the supported part of a family; it does not claim the parts listed as open.
A cited JavaScript test may use a stub compiler, runtime or verifier; it then shows
the client's behaviour, not a Lean proof.
The separate [Solidity inventory](solidity-feature-inventory.md) remains the
source of truth for admitted Solidity syntax and runtime gaps.

[Supplementary specification research](dafny-specification-research.json) records
14 further pinned implementation/test inspections and proposed finite-domain
comprehension and predicate interfaces. Those proposals are planned work, with
explicit capture, snapshot and definedness boundaries.

`present` means the stated facility exists within its documented fragment;
`partial` includes restricted shape, different semantics or an incomplete source
interface; `missing` means the source facility is absent; `notApplicable` marks
Dafny facilities that are not Solidity runtime requirements. `host` relevance
means Lean already supplies proof infrastructure: it does not claim that Dafny
syntax is accepted by the Solidity importer. A source feature and a Lean proof
facility must not be conflated.

## Inventory

| Family | Relevance | Status | Upstream | Local assessment and next action |
|---|---|---|---|---|
| `preconditions` | specification | present | [Specifications.md:34](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Specifications.md#L34) | Requires clauses and imported NatSpec preconditions generate checked obligations, assumed at entry and proved by callers. Every non-proved row of the committed verify fixtures now has a source-level report (failure class, line and state names). **Shown by:** [`specObligation`](../Solidity/Calculus/Spec.lean), [`Fml.callPre`](../Solidity/Calculus/FunContract.lean), [`tally_pay`](../Solidity/Examples/Tactics/Specs.lean), [`fixtures_readable`](../Solidity/Examples/Goals/FailureReportsReadable.lean), [`every non-proved fixture row has a source-level report`](../scripts/verify.test.mjs). **Next:** Preserve argument binding and definedness; extend source-level failure reports beyond the committed fixture table. |
| `postconditions` | specification | present | [Specifications.md:65](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Specifications.md#L65) | Ensures, result values and contract invariants generate checked obligations for admitted source shapes. Failure reports name a source line and class, and a mutation report grades the strength of the fixture specifications. A function still has one combined obligation, not one verdict per ensures clause. **Shown by:** [`tally_inc`](../Solidity/Examples/Tactics/Specs.lean), [`ordered_order`](../Solidity/Examples/Tactics/Specs.lean), [`fixtures_readable`](../Solidity/Examples/Goals/FailureReportsReadable.lean), [`checked`](../Solidity/Examples/Goals/SpecStrengthChecked.lean), [`the report covers every fixture function and agrees with the recorded verdicts`](../scripts/spec-strength/spec-strength.test.mjs). **Next:** Report which ensures clause failed, and extend failure and strength reports beyond their fixtures. |
| `old-state` | specification | partial | [Expressions.md:677](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Expressions.md#L677) | Entry snapshots cover storage and ledger; there is no general labeled-state expression surface. **Shown by:** [`holds_snapOld`](../Solidity/Calculus/FunContract.lean), [`tally_pay`](../Solidity/Examples/Tactics/Specs.lean). **Next:** Add typed labeled snapshots and reusable two-state predicates if needed. |
| `quantifiers` | specification | partial | [Expressions.md:1266](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Expressions.md#L1266) | Both forall and exists are supported over primitive domains, including checked Presburger quantifier alternation and array-property fragments. General specification collection domains remain incomplete. The source compiler rejects snapshot/return binder capture and preserves primitive-binder shadowing of reference paths. **Shown by:** [`evenHyp_answers`](../Solidity/Examples/DecisionFeatureScalars.lean), [`countWithPrefix`](../Solidity/Examples/Tactics/Loops.lean), [`quantified_post`](../Solidity/Examples/Tactics/QuantifiedDiamond.lean), [`existing specification quantifiers preserve ordinary lexical shadowing and hidden references`](../scripts/spec-hygiene.test.mjs). **Next:** Extend typed specification domains and checked quantifier automation. |
| `function-frames` | specification | partial | [Specifications.md:633](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Specifications.md#L633) | Assignable syntax names roots, fields, indices and wildcard descendants, and becomes a final-state equality in the obligation. Certified call summaries carry a state frame determined by the callee's mutability; finer assignable facts reach callers only through the proved postcondition. Dafny write restrictions and local final-state framing differ. **Shown by:** [`assignableFml`](../Solidity/Calculus/SurfaceSpec.lean), [`tally_mark`](../Solidity/Examples/Tactics/Specs.lean), [`Specification.call_run_agrees`](../Solidity/Automation/Summary/Run.lean), [`unsupported ledger frames stay local and retain their caller gaps`](../scripts/test-solidity.test.mjs). **Next:** Carry precise assignable information, not only the mutability frame, into effectful contract application. |
| `loop-invariants` | verification | present | [Specifications.md:706](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Specifications.md#L706) | Supported invariant loop rules have soundness proofs, and imported loops with quantified invariants are proved under the scalar diamond. A Houdini runner filters candidate invariants, keeping only a set the verifier accepts. Present does not cover every memory or callback body. **Shown by:** [`Stmt.sound_loop`](../Solidity/Calculus/SoundLoops.lean), [`countToN`](../Solidity/Examples/Tactics/Loops.lean), [`quantified_post`](../Solidity/Examples/Tactics/QuantifiedDiamond.lean), [`invariant_candidates_filtered`](../Solidity/Tools/Houdini.lean). **Next:** Extend explicitly unsupported loop-body shapes. |
| `loop-frames` | verification | partial | [Statements.md:1592](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Statements.md#L1592) | Computed loop anonymisation tracks storage roots. Aliases, memory and finer locations remain conservative. **Shown by:** [`Prog.frame`](../Solidity/Calculus/Blocks.lean), [`untouchedRoot`](../Solidity/Examples/Tactics/Loops.lean). **Next:** Introduce typed finer location sets, alias-aware effects and memory frames. |
| `termination-metrics` | verification | partial | [Specifications.md:93](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Specifications.md#L93) | Unsigned scalar variants and typed NatSpec tuple measures are supported. Ordinary diamond loops with an admitted frame, no break flag and no quantified invariant clauses generate lexicographic VCs that require all components to be defined and a strict decrease after every successful body turn. Box and callback proofs retain partial-correctness erasure. Ordinary diamonds still accept exhaustion; separate statement-indexed SourceCertificate values certify successful runs of the exact declared tuple. Signed/general source metrics and total recursive termination remain open. **Shown by:** [`countToNDiamond`](../Solidity/Examples/Tactics/Loops.lean), [`pairCountdown`](../Solidity/Examples/Tactics/LexDiamond.lean), [`diamondStep_sound`](../Solidity/Calculus/Sound/LoopLexDiamond.lean), [`phase_source_certificate`](../Solidity/Examples/LexMetrics.lean), [`tuple annotations preserve safety proofs and prove the supported ordinary diamond`](../scripts/lex-metrics.test.mjs). **Next:** Broaden admitted frames, invariant clauses and metric sorts; add checked first-iteration reasoning for do-while; connect automatic VCs to strict successful-termination certificates and establish callback and recursive total termination. |
| `modular-calls` | verification | partial | [Specifications.md:731](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Specifications.md#L731) | UseContract applies callee contracts. Certified function specifications are reused at call sites, including effectful storage-writing call chains, with a soundness theorem. A Lean-only total specification pairs a normal with a revert postcondition; exhaustion is still accepted and there is no NatSpec form. Automatically inferred summaries remain restricted to value computations. **Shown by:** [`call_summary_sound`](../Solidity/Automation/Summary/Sound.lean), [`outerCertified`](../Solidity/Examples/Summaries/StorageChain.lean), [`totalFunctionSpecs_proof`](../Solidity/Calculus/TotalSpec/Goal.lean), [`burn_total`](../Solidity/Examples/TotalSpecs/Benchmarks.lean). **Next:** Infer effectful summaries with checked frames and explicit read dependencies; expose the normal/revert specification pair in source annotations. |
| `recursive-contracts` | verification | partial | [Specifications.md:93](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Specifications.md#L93) | Recursive contracts, including callbacks, are proved by induction over bounded unrolling with accepted exhaustion. This is not Dafny total-termination parity. **Shown by:** [`rec_auto`](../Solidity/Calculus/Recursion.lean), [`sumSpec`](../Solidity/Examples/Tactics/Recursion.lean), [`payDownAuto`](../Solidity/Examples/Tactics/Recursion.lean), [`recursion: calls by their contracts, proved by induction over the frames`](../scripts/test-solidity.test.mjs). **Next:** Add a separately stated total-correctness result with genuine decreases. |
| `ghost-variables` | host | partial | [Topics.md:193](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Topics.md#L193); [Programs.md:92](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Programs.md#L92) | Lean supplies ghost proof variables, a host ledger of ERC-20 token moves used by the external-call patterns, and mapping sums stated without a ghost total. A source-level ghost declaration, update and erasure discipline is absent. **Shown by:** [`TokenMove`](../Solidity/Calculus/CallPatterns/ERC20Ledger.lean), [`externalCallPatterns_sound`](../Solidity/Calculus/CallPatterns/Sound.lean), [`mapping_sum_invariants`](../Solidity/Examples/Goals/SumInvariants.lean). **Next:** If adding source ghost state, prove noninterference with runtime state. |
| `lemmas-predicates` | host | partial | [Types.md:4324](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Types.md#L4324) | Lean definitions and theorems provide reusable predicates and lemmas, such as the mapping-sum invariant and its preservation. The source specification language has no general named predicate or lemma-call layer. **Shown by:** [`Keeps`](../Solidity/Calculus/Sum/Spec.lean), [`sumInvariant`](../Solidity/Calculus/Sum/Formula.lean), [`mapping_sum_invariants`](../Solidity/Examples/Goals/SumInvariants.lean). **Next:** Expose checked reusable specification predicates without new trusted axioms. |
| `proof-blocks` | host | present | [Statements.md:2365](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Statements.md#L2365) | Lean tactic blocks and checked calculus chains provide proof authoring facilities; Dafny source syntax is not implemented. **Shown by:** [`sol_chain`](../Solidity/Calculus/RewriteChains.lean), [`guardedCopy`](../Solidity/Examples/ProofTree.lean). **Next:** Only add source-associated proof syntax for a concrete authoring need. |
| `opacity-reveal` | host | partial | [Statements.md:2047](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Statements.md#L2047) | Lean abstraction and explicit rewriting cover host proof control; there is no Dafny reveal statement in Solidity specs. **Shown by:** [`Fml.rwEqC_holds`](../Solidity/Calculus/SeqRewrite.lean), [`holds_upd_rwC`](../Solidity/Calculus/SeqRewrite.lean). **Next:** Use explicit checked rewrite lemmas; optional source proof surface remains separate. |
| `assert-assume` | runtime | partial | [Statements.md:1851](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Statements.md#L1851) | Solidity assert panics at runtime whereas Dafny assert is erased. Verification rows that state an obligation record its assumptions, and the CLI can require or deny them. There is no source ghost assertion or assumption. **Shown by:** [`falsePost_panics`](../Solidity/Examples/Tactics/QuantifiedDiamond.lean), [`assumption policy: parsing, the shared decision table, and refusal reasons`](../scripts/solidity-lean.test.mjs), [`verify rows that state an obligation carry their record; every source row its profile`](../scripts/solidity-lean.test.mjs). **Next:** Keep ghost assertions distinct from runtime assert if a source form is added; keep reporting unchecked assumptions. |
| `spec-collections` | specification | partial | [Types.md:1259](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Types.md#L1259) | Explicitly typed finite equality-membership and literal-domain filtered membership are admitted in source specifications. Filter keys must denote values and guards use a typed inner scope; the existing equality-membership semantics for halting terms is unchanged. Mathematical sums over a mapping exist only as Lean statements. First-class collections, cardinality, sequences, multisets and mathematical maps remain absent from the source interface. **Shown by:** [`holds_finiteMember`](../Solidity/Calculus/FiniteMembership.lean), [`echo_correct`](../Solidity/Examples/Tactics/FiniteSets.lean), [`finite primitive membership compiles source specifications into checked proofs`](../scripts/finite-spec-sets.test.mjs), [`filtered finite membership preserves typed binders, snapshots and checked source proofs`](../scripts/filtered-spec-sets.test.mjs), [`mapping_sum_invariants`](../Solidity/Examples/Goals/SumInvariants.lean). **Next:** Add reusable collection models and operations with explicit definedness and typed denotation, including a source form for mapping sums; preserve the distinction from finite equality-membership. |
| `comprehensions` | specification | partial | [Expressions.md:1298](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Expressions.md#L1298) | Source specifications support finite literal-domain identity filters with a genuine typed guard binder. The key stays in the outer scope and must denote a value; every operand is checked even for an empty domain. Domains are primitive literals, guard equality retains existing KeY semantics, constants are handled conservatively and the new form is explicitly unsupported in loop annotations. Aggregation exists only as the Lean mapping sum. General images, multiple binders and first-class collection values remain open. **Shown by:** [`holds_filteredMember`](../Solidity/Calculus/FilteredMembership.lean), [`echo_correct`](../Solidity/Examples/Tactics/FilteredSets.lean), [`filtered finite membership preserves typed binders, snapshots and checked source proofs`](../scripts/filtered-spec-sets.test.mjs), [`mapping_sum_invariants`](../Solidity/Examples/Goals/SumInvariants.lean). **Next:** Extend domain and image fragments with typed denotation and explicit definedness; implement first-class collections and reusable source predicates separately. |
| `numeric-types` | runtime | partial | [Types.md:219](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Types.md#L219) | Solidity bounded signed/unsigned arithmetic, checked at narrow widths and wrapping in unchecked blocks, and mathematical KeY int exist. In Lean, ensures clauses can opt in to an unbounded integer reading (spec_int!); source verification keeps the checked one. These semantics deliberately differ from Dafny unbounded numeric defaults. **Shown by:** [`overflowBox`](../Solidity/Examples/Tactics/Checked.lean), [`uncheckedWrap`](../Solidity/Examples/Tactics/Checked.lean), [`divisionByZeroBox`](../Solidity/Examples/Tactics/Values.lean), [`average_int_valid`](../Solidity/Examples/Tactics/SpecUnbounded.lean), [`source types preserve overflow and declaration scope`](../scripts/test-solidity.test.mjs). **Next:** Preserve widths, checked overflow and division failures when extending admitted arithmetic. |
| `floating-real-ordinal` | notApplicable | notApplicable | [Types.md:349](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Types.md#L349) | Dafny floating-point, real and ordinal runtime types are not Solidity runtime types. Host mathematical models are separate. **Next:** No runtime implementation required for Solidity parity. |
| `refinement-types` | host | partial | [Types.md:1935](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Types.md#L1935) | Dependent contexts and bounded values encode invariants; Solidity value types follow Solidity semantics rather than Dafny subset/newtype rules. **Shown by:** [`PrimTy.Denote`](../Solidity/Semantics.lean), [`reachable_canon`](../Solidity/Typing/Reachability.lean), [`finite nominal declarations and nested tuples retain identity, snapshots and failures`](../scripts/test-solidity.test.mjs). **Next:** Use host refinements for proof invariants; source refinements need their own checked interface. |
| `algebraic-datatypes` | host | present | [Types.md:3355](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Types.md#L3355) | Lean inductive families already model syntax and proof data. Solidity enum and struct behavior remains separate. **Shown by:** [`RefTy`](../Solidity/AST.lean), [`Fml`](../Solidity/Calculus/Fml.lean), [`namedLiteral`](../Solidity/Examples/Tactics/OwnStructs.lean). **Next:** No new runtime syntax required; optional ghost model types can remain host Lean. |
| `arrays-aliasing-allocation` | runtime | partial | [Types.md:2712](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Types.md#L2712) | Typed storage, memory and aliases are implemented with explicit remaining source and recursive-type gaps. Fresh/allocated specification expressions are not generally exposed. **Shown by:** [`memoryDeclFreshAlloc`](../Solidity/Examples/Tactics/Memory.lean), [`memoryAliasWrite`](../Solidity/Examples/Tactics/Memory.lean), [`memoryNewArray`](../Solidity/Examples/Tactics/Memory.lean), [`pushRead_fails_dangling`](../Solidity/Examples/Tactics/Reachable.lean). **Next:** Add typed allocation observations and complete reference-bearing source shapes. |
| `functions-lambdas-generics` | host | partial | [Types.md:3123](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Types.md#L3123) | Lean provides higher-order models. Solidity function values are separately inventoried; Dafny generic/lambda runtime semantics do not transfer directly. **Shown by:** [`apply_`](../Solidity/Examples/Tactics/FunctionTypes.lean), [`compose_`](../Solidity/Examples/Tactics/FunctionTypes.lean), [`finite function values preserve source proofs and false obligations`](../scripts/test-solidity.test.mjs). **Next:** Separate higher-order ghost models from Solidity function-value execution. |
| `classes-traits-inheritance` | runtime | partial | [Types.md:2379](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Types.md#L2379) | Contract inheritance, overrides and libraries already have a Solidity feature inventory; Dafny classes/traits are analogues, not equivalent semantics. **Shown by:** [`diamond_initialization`](../Solidity/Examples/Tactics/Inheritance.lean), [`base_constructors`](../Solidity/Examples/Tactics/Inheritance.lean), [`inheritance resolves super in the most-derived C3 order`](../scripts/test-solidity.test.mjs). **Next:** Follow solc declaration identity, initialization and dispatch requirements. |
| `modules-refinement` | host | partial | [Modules.md:1](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Modules.md#L1); [Refinement.md:1](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Refinement.md#L1) | Lean modules organize proofs; Solidity imports are modeled as multi-file compilation units with source identities. Correctness relations are stated as explicit theorems. Dafny abstract/export/refinement modules have no direct Solidity counterpart. **Shown by:** [`compilation provenance preserves every original source and compiler identity`](../scripts/source-units.test.mjs), [`partialVerificationSound_proof`](../Solidity/Frontend/SolcJson/HavocSound.lean). **Next:** Express contract refinement as explicit correctness theorems when required. |
| `iterators-coinduction` | host | notApplicable | [Types.md:2910](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Types.md#L2910) | Solidity has no Dafny yield/iterator construct. Lean can represent coinductive or trace models without changing Solidity runtime syntax. **Next:** Add trace abstractions only for a concrete verification claim. |
| `control-flow` | runtime | partial | [Statements.md:984](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Statements.md#L984) | Assignments, calls, branches, loops and break/continue already exist; admitted shapes and remaining gaps are in the Solidity inventory. Tuple annotations survive loop-local scope, renaming, nested loops and break/continue/return lowering. Declaration-ID renaming preserves lexical shadowing, specification bindings, named call labels and counterexample source positions. Dafny match/binding guards are separate constructs. **Shown by:** [`breakKeepsBound`](../Solidity/Examples/Tactics/Loops.lean), [`doWhileFalseRunsBodyOnce`](../Solidity/Examples/Tactics/Loops.lean), [`source shadowing preserves reads, writes, source contracts and lexical scope`](../scripts/source-shadowing.test.mjs). **Next:** Complete admitted Solidity shapes rather than introducing unrelated Dafny syntax. |
| `nondeterminism-havoc` | verification | partial | [Statements.md:200](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Statements.md#L200) | Typed havoc and external response/callback abstractions exist, with a sound external-call pattern library. A semantic theorem lets havoced import gaps transfer proofs, but no import mode uses it yet. Such-that assignments and arbitrary ghost nondeterminism lack a general source surface. **Shown by:** [`withdrawUnsafe_withCallback`](../Solidity/Examples/Tactics/Callback.lean), [`reentrancy_showcase`](../Solidity/Examples/Goals/ReentrancyShowcase.lean), [`externalCallPatterns_sound`](../Solidity/Calculus/CallPatterns/Sound.lean), [`partialVerificationSound_proof`](../Solidity/Frontend/SolcJson/HavocSound.lean). **Next:** Retain explicit typed models and abstraction premises; connect the proved havoc transfer to an opt-in import mode. |
| `automation-budgets` | tooling | partial | [Attributes.md:401](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Attributes.md#L401) | Bounded search, heartbeat limits, chunked proofs and runner timeouts exist. Function reports can carry elapsed time, and tests cover cancellation of queued, running and detached jobs. There are no per-assertion budgets or source budget attributes. **Shown by:** [`bounded`](../Solidity/Calculus/Budget.lean), [`proveChunked`](../Solidity/Calculus/ProveChunked.lean), [`cancellation kills detached backend descendants`](../vscode/test/backend.test.cjs), [`cancelling stops queued and running tasks of a concurrent pool`](../vscode/test/worker-pool-concurrency.test.cjs), [`lenses retain overload identity and project result timing and status`](../vscode/test/code-lens.test.cjs). **Next:** Expose stable per-obligation timing and budgets, and prove the stated budget goals. |
| `triggers-induction` | host | partial | [Attributes.md:883](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Attributes.md#L883); [Topics.md:1150](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Topics.md#L1150) | Lean induction, recursive-contract induction and checked certificate replay provide host proof automation; loop invariant candidates can be filtered but not invented. Dafny SMT trigger syntax is not implemented or necessary for existing kernel proofs. **Shown by:** [`rec_auto`](../Solidity/Calculus/Recursion.lean), [`check_sound`](../Solidity/Automation/Certificate/Sound.lean), [`invariant_candidates_filtered`](../Solidity/Tools/Houdini.lean). **Next:** Prefer checked reusable lemmas and bounded replay to unchecked solver claims. |
| `counterexamples` | tooling | partial | [UserGuide.md:1048](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/UserGuide.md#L1048) | The opt-in source pipeline exposes a kernel-certified refutation of the exact original Fml.Valid obligation with the same typed model prestate: arguments, transaction, storage, ledger and balance, under source names. Every refuted row of the committed scalar fixture table is replayed as solc 0.8.38 bytecode on the repository's EthereumJS machine, and a Foundry test reproducing it is generated (its suite compiles but does not run it). An optional z3-guided refuter, outside verify, replays models on the interpreter and can refute pending direct-check rows. The editor shows model states at top-level statements. Positions inside nested statements and loops, reference-typed inputs, constructor reachability and general callback or recursive witnesses remain open. **Shown by:** [`refuteSource?`](../Solidity/Tools/SourceCounterexample.lean), [`counterexamples_replayed`](../Solidity/Examples/Goals/CounterexamplesReplayed.lean), [`traceString`](../Solidity/Tools/PositionedTrace.lean), [`run`](../Solidity/Examples/Tactics/PositionedTrace.lean), [`certified source counterexamples preserve exact overloads, model values and source names`](../scripts/counterexamples.test.mjs), [`every refuted fixture row replays on solc 0.8.38 and matches the Lean goal table`](../scripts/verify-foundry.test.mjs), [`a refuted function gives positioned items that validate() accepts and the view shows`](../vscode/test/features/trace/trace-wiring.test.cjs), [`refute`](../Solidity/Tools/SmtRefute/Run.lean). **Next:** Extend positioned states into nested statements and loops, and replay beyond the scalar fragment; refute more pending rows. |
| `audit-vacuity-dead-code` | tooling | partial | [UserGuide.md:418](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/UserGuide.md#L418) | Axiom and trusted-surface checks exist. Entry-condition auditing retains kernel-checked certificates of impossibility or possibility tied to the original scoped obligation; bounded failure is unknown. CLI and editor auditing are opt-in and impossible/unknown checks cannot pass strict suites. The specification-strength report flags vacuous fixture specifications by the precondition audit and weak ones by surviving mutants. Reachability from construction can be proved in Lean but is not part of the source audit, and general dead-code analysis remains open. **Shown by:** [`auditPreconditions`](../Solidity/Tools/Preconditions.lean), [`source precondition audits retain kernel-checked possibility separately from postconditions`](../scripts/preconditions.test.mjs), [`trusted_surface_closed`](../Solidity/TrustSurface/Closed.lean), [`checked`](../Solidity/Examples/Goals/SpecStrengthChecked.lean), [`counter_entry`](../Solidity/Examples/Tactics/Reachable.lean). **Next:** Connect construction reachability to the source audit and cover unreachable branches; entry possibility alone does not establish a successful execution. |
| `unit-tests-generation` | tooling | partial | [UserGuide.md:601](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/UserGuide.md#L601) | Source verification runners and checked fixtures exist. Certified counterexamples in the scalar fragment are exported as Foundry regression tests, which the test suite compiles but does not run, and mutants measure specification strength. General Dafny-style coverage-guided test generation is not implemented. **Shown by:** [`every refuted fixture row replays on solc 0.8.38 and matches the Lean goal table`](../scripts/verify-foundry.test.mjs), [`counterexamples_replayed`](../Solidity/Examples/Goals/CounterexamplesReplayed.lean), [`every operator fires on a sample, and every mutant compiles`](../scripts/spec-strength/spec-strength.test.mjs). **Next:** Export counterexamples beyond the scalar fragment; add coverage-guided inputs only for a concrete need. |
| `cli-project-artifacts` | tooling | partial | [UserGuide.md:850](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/UserGuide.md#L850) | Lake artifacts, a solidity-lean CLI, versioned JSON reports and a persistent verify server exist. The server re-checks an edited function and its callers, or the whole contract after a contract-level edit; a committed transcript agrees with one-shot runs. Dafny project files and library artifacts have no direct counterpart. **Shown by:** [`native verification retains checked positives, open goals, and import gaps`](../scripts/solidity-lean.test.mjs), [`transcript_agrees`](../Solidity/Examples/Goals/AgentServerAgrees.lean), [`unit keys change only for the edited function and its callers`](../scripts/verify-server.test.mjs). **Next:** Preserve report status, source identity and configuration semantics across clients. |
| `ide-language-services` | tooling | partial | [VSCodeIDE.md:3](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/VSCodeIDE.md#L3) | The Solidity Lean extension provides a persistent LSP, original multi-file compilation units and scoped contract specifications, unsaved dependency snapshots, receiver completion, foreign navigation, workspace symbols, compiler-validated formatting, quick fixes and cross-file rename. Bounded workers schedule checked function selections. Diagnostics, Testing, entry audits, certified model prestates, top-level positioned traces and code lenses with timing are supported. Assertion splitting, specification-text refactoring, broader multi-source namespaces and nested positioned traces remain open. **Shown by:** [`real Solidity LSP keeps Lean warm and verifies versioned in-memory snapshots`](../vscode/test/lsp-real.test.cjs), [`real project compiler and LSP support imports, project services and dependency changes`](../vscode/test/project.test.cjs), [`run`](../Solidity/Examples/Tactics/PositionedTrace.lean), [`a refuted function gives positioned items that validate() accepts and the view shows`](../vscode/test/features/trace/trace-wiring.test.cjs), [`lenses retain overload identity and project result timing and status`](../vscode/test/code-lens.test.cjs). **Next:** Extend complex receiver inference, specification-text refactoring, multi-source global/nominal/loop namespaces, assertion splitting and nested positioned traces. |
| `plugins-backends` | notApplicable | notApplicable | [Plugins.md:1](https://github.com/dafny-lang/dafny/blob/de36f2ec1f9c530080eff7929ae28229f45da069/docs/DafnyRef/Plugins.md#L1) | Lean metaprogramming and optional Bridge provide extension points. Dafny compiler backends for other languages are not Solidity requirements. **Next:** Keep the core dependency-free; place optional adapters in separate packages. |

## Semantic boundaries that affect a port

Dafny `modifies` restricts **writes**, including a write of the existing value or
a write later undone. Its reference manual explicitly contrasts this with KeY's
final-state interpretation (`Specifications.md`, lines 686–704). Local
`assignable` obligations state final-state equality outside the allowed locations.
They cannot be called exact implementations of Dafny's write discipline.
Function specification syntax already names fields, indexed entries and wildcard
descendants; root-only precision is a computed **loop havoc** limitation.
Dafny itself does not provide an array-element frame-field form
(`Specifications.md`, line 447); quantified unchanged properties provide another
way to express preservation.

Dafny `assert` is a compiler-erased proof statement. Solidity `assert` has runtime
panic behavior. Solidity checked arithmetic, revert/rollback, aliases and external
callbacks retain their own semantics even where Dafny offers a similarly named
proof construct. An arbitrary assumption must never become a successful proof
without its premise appearing in the claim or trust report.

Dafny recursion termination is established with well-founded lexicographic
`decreases` metrics. Local recursive contracts are proved over bounded unrolling,
whose exhausted bottom frame is accepted by the modal policy. That correctness
result is useful but does not prove total termination. Loop variants and real
EVM gas or stack limits also remain distinct claims.

Lean already supplies inductive types, generic/higher-order definitions, lemmas,
modules and proof blocks. Adding another surface for these is an authoring
choice, separate from missing Solidity semantics. Dafny compiler backends,
iterators/yield and floating-point runtime types are not automatic implementation
requirements for a Solidity verifier.

## Remaining semantic work

The main reusable directions are inferred effectful call summaries and read
frames (certified effectful specifications already compose); finer computed loop frames through aliases and memory; strict tuple termination certificates from automatic VCs and total recursive
termination; typed ghost collections, comprehensions and reusable source
predicates; labeled old-state and fresh/allocated observations; and evidence for
reachability from construction and unreachable branches in the source audit. Each needs a separately
stated invariant, denotation and soundness proof. Existing contracts, quantifiers,
recursive contracts, loop invariants and certified counterexamples should be
extended from their current implementations.

The source is authoritative where older prose differs. In particular,
`Solidity/Calculus/RecursionCallback.lean` and
`Solidity/Examples/Tactics/Recursion.lean` already provide recursive callback
contracts and `rec_auto_c`; the older open-items list in `function-specs.md`
does not reflect that implementation.

## Editor and test requirements

Dafny's inspected verification-diagnostics, cancellation and document-edit suites
show useful integration boundaries. Its reference manual lists diagnostics,
quick fixes, completion/navigation, counterexamples, ghost highlighting and
verification gutter status. Those are a tool inventory, not evidence that the
corresponding Solidity extension is complete.

The initial audit predates the Solidity extension. The current persistent LSP
and real editor evidence are recorded in [the implementation record](feature-work/solidity-lsp.md)
and [editor comparison](dafny-editor-parity.md). Required checks include:

- UTF-8 solc byte offsets converted to UTF-16 editor positions, including non-ASCII text.
- Unsaved documents and suppression of results for an obsolete document version.
- Cancellation on edits, close, rerun and deactivation, including subprocess cleanup.
- Distinct proved, pending, skipped, unsupported and process-error results; an import gap must not appear verified.
- Multiple contracts, overloaded function signatures and source paths containing spaces.
- Retained batch progress and partial reports after interruption.
- Real extension-host activation, commands, diagnostics, save behavior and disposal, in addition to unit tests.

A mocked VS Code API or a simulated verifier tests controller behavior. It does
not establish that a real installed extension or the Lean prover succeeds. State
these validation levels separately.

## Validation and review

Run offline from the repository root:

```sh
node scripts/check-dafny-features.mjs
node --test scripts/check-dafny-features.test.mjs
```

The checker fixes the 36-family vocabulary and inspected upstream path set,
checks the upstream commit pin, inspection date, source blob identifier format,
reference chapter and inspected-source citation coverage, nonempty assessments
and local evidence files. Every `present` or `partial` family must name a Lean
declaration or JavaScript test that its evidence file states, and the table above
must match the inventory. The name check is textual: it runs neither Lean nor
the named test. Negative tests reject undeclared names, table drift,
dropped/duplicated families, unreviewed references, unsafe or stale local paths,
unsupported statuses and malformed entries. It does not download or rehash
upstream blobs, verify remote line bounds, or establish semantic completeness.
Repinning upstream requires a new source review.

The inventory and its tests pass offline. The inventory-only
audit introduces no Lean source change, core dependency, proof axiom or semantic
parity theorem. At the first audit, the repository-wide documentation-path checker reports 13 existing
missing references in vendored metadata and an external Mathlib reference;
none names the new audit files. The focused evidence checker and diff whitespace
check pass.

Read-only finder and skeptic reviews checked the inventory, evidence, validator
and tests without invoking Lean. Neither found a blocking parity or validation
issue. The skeptic suggested validating the inspection date; this is now checked,
including an impossible-date regression. All 18 sources inspected at that stage were explicitly
cited by a feature. The scope remains a family audit, not full Dafny implementation.

## Source verification extension

The first extension milestone added [a VS Code extension](../vscode/README.md)
for this repository. It provides verify/discover/cancel commands, optional
verification on save, per-signature Test Explorer runs, diagnostics and proof
status hover. It preserves the backend's proved/pending/import-gap/process-error
distinctions. That milestone did not add Solidity completion, source ghost syntax
or counterexample presentation; subsequent additions are recorded below.

The importer retains solc declaration IDs through `SolcFun`, `ImportRow` and
the testing JSON. The file runner associates exact function ranges by those IDs,
converts UTF-8 bytes to UTF-16 positions, and checks the compiler header's source
hash. This handles overloaded/renamed declarations without name guessing.
Synthesized constructors point to their contract. The editor rejects obsolete
document versions and mismatched hashes; BOMs and CR/CRLF/LF positions are
covered. Backend execution is asynchronous and bounded, and cancellation also
terminates detached descendant tool processes.

Validation on 2026-10-26:

- 35 offline inventory, source-location, controller and subprocess tests pass.
- Real solc/Lean integration checks pass for overload/source metadata, the
  Runner fixture and selection/listing; inline assembly retains its current
  source-policy verdict `excluded` (an older test expected `unsupported`).
- The 236-job `Solidity.Frontend.Testing` build passes.
- Full `./run-lean.sh` passes: 622 default-target jobs, the 247-job
  TestSuite target, and all 131 read-bearing annotations from 377 solkey taclets.
  A concurrent TestSuite attempt hit this environment's 16 GiB memory limit;
  retrying with `LEAN_NUM_THREADS=1 lake build SolkeyTestSuite` succeeded before
  the final wrapper run completed.
- A real VSCodium 1.143.17183 extension host passes ten checks: activation,
  command dispatch, a backend process, Test Explorer items, hover, diagnostics,
  edit invalidation, actual solc/Lean proof, an actual pending obligation and
  compiler declaration ranges. This uses Code's extension API; the CI job
  separately configures Microsoft's VS Code through `@vscode/test-electron`.
- Packaging produces an installable VSIX; installation in an isolated editor
  profile succeeds. Core layering, module reachability and both feature
  inventories pass their offline checks.

The finder and skeptic independently reproduced a file-run loop caused by
publishing results into the collection being iterated. File runs now snapshot
their children and a regression requires each function to run once. Their
position findings led to the BOM/CR fixes. A final launcher review found stale
caller-supplied success files could produce a false pass; every launch now uses
a fresh temporary report and only copies checked evidence to the requested
output. Tests cover both stale rejection and fresh success. Workspace discovery
also drops its silent 200-file cap, and cancellation stops its queued files;
regressions cover that queue boundary, opening a document, and saving a dirty
file before a backend starts.

The final source review also confirmed existing Presburger quantifier alternation in
`Solidity/Calculus/QuantArithmetic.lean` and its decision examples; the quantifier
family now records that supported fragment explicitly.

The remaining semantic work above is still open. No semantic parity or new
verification soundness claim follows from adding this editor interface.

## Verification and model-prestate additions

The [implementation notes](feature-work/dafny-verification.md) describe the
dependency-free well-founded and lexicographic loop theorems, typed finite
primitive membership, certified entry-condition audits, and opt-in exact-goal
source refutations with editor model-prestate display. The audit now records
23 upstream blobs, including the pinned counterexample request, handler, response
and regression tests. These additions retain the partial assessments and
remaining work in the current inventory; they do not establish full Dafny parity.
