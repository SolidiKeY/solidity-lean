# Finish-line theorem premises and input filters

Audit target: `967b1638b7713b210ade47dfda18375b050a3a26`. The inventory retained from `e684dc5dd42ebed6fea35a46e975dad1717d7d5e` originally covered `203da071f130006167665108435788785007c44e`; the continuation below covers the intervening additions without replacing that analysis. This is a read-only semantic audit: no Lean, goal, plan, premise, semantics or registration changes. The explicit read-only restriction of this audit takes precedence over the generic instruction to state `soundnessRedTeam`; that goal and `lowerLoopsCorrect` remain `Unstated`.

## Method and evidence boundary

Read definitions and proof text with `rg`; use master history with `git log -S/-p` to distinguish introduction from narrowing. Solidity meaning is judged against external specifications, never inferred from agreement between this repository's compiler and interpreter. Existing red-team/differential witnesses and documented deviations are reused, not counted as new findings without an additional hidden bug.

`docs/audits/direction.md`, `docs/audits/prior-art-lowering.md` and `docs/solc-alignment.md` supply previous scope analysis. The requested `docs/audits/semantic-fidelity.md` is absent at the assigned base and has no path history in the fetched master: its contents are UNVERIFIABLE. Absence of a discovered counterexample does not establish semantic fidelity.

Axioms boundary: Lean/Lake were absent from PATH; discovery found `/workspace/.setup/tools/lean-4.24.0-linux/bin/`. Actual version commands report Lean 4.24.0 (commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b) and Lake 5.0.0-src+797c613. This audit builds nothing. No KeySort run is claimed. Existing `#print axioms` assertions are source evidence, not newly executed kernel checks. Runtime axiom verification is UNVERIFIABLE; no RUNTIME_GATE_PASS is claimed.

## External semantic reference

[Solidity 0.8.30 control structures](https://github.com/ethereum/solidity/blob/v0.8.30/docs/control-structures.rst): lines 13–16 give usual while/do/for/break/continue/return semantics; lines 525–566 require checked overflow by default, lexical unchecked wrapping, no inheritance by called functions, and division-by-zero checks even in unchecked blocks; lines 633–643 enumerate panic codes. A bounded source horizon is not Solidity gas and syntactic output acceptance alone is not source-to-bytecode correctness.

## Inventory coverage

The inventories below cover the seven finish-line components and the named draft boundaries. The recursive representation, memory-certificate and Source-assumption inventories appear below. Finder and then skeptic review have been completed; their corrections are incorporated. UNVERIFIABLE means the specific claim is not established by this audit.

## Loop family boundary

`Solidity/Goals/Finish.lean:projectFinished` conjoins all seven components; it supplies no new premise. `Solidity/Goals/Loops.lean:lowerLoopsCorrect` remains opaque `Unstated`, introduced by `98942e2bf` when goals were split. It is not a theorem proved by assuming false.

`Solidity/Correctness/Lowering/Loops/Statement.lean:LoopFamilyCorrect` conjoins `NormalFamilyCorrect` and `ReturnFamilyCorrect`. These are explicitly family theorems, not the finish-line producer theorem. The family statements were introduced by `106fdcedae5c020360af76a1dacefdfc36897b76`.

- `NormalFamilyCorrect`: arbitrary shape, Source environment/context, return types, mutability/loop/unchecked flags, intrinsic contract/context, context map, Boolean position pair, shape-specific extra data, fresh names and output; requires `Accepts`, exactly output equality with the constructed family program. Shapes: while-break, for-break, while-continue, do-break, while-reset, do-continue.
- `Pair`: Boolean Source indices `i/a`, Boolean target slot types `hi/ha`, and map equations `mapI/mapA`. No distinctness assumption is present. Fresh names are unconstrained intrinsic names.
- `Endpoint`: arbitrary Source globals/frame/fuel/placeholder count/optional placeholder, initial Source/target state and value relation R; requires related initial locals, Boolean reflection (`R v b → v = bool b`) and a related false literal at every heap type. Concludes existence of normal Source and successful target results, related final locals, unchanged target globals and an empty Source journal at the shape's horizon offset. Neither global storage correspondence nor physical gas is claimed.
- `ReturnFamilyCorrect`: four shapes (while-return, do-return, return-flag, while-return-then), arbitrary typed contexts, context map, pair, extra data and fresh names. It directly selects the constructed target program, embedding and witness; `RetAccepts` is an equality predicate used separately for producer samples, not an additional premise of this theorem.
- `RetEndpoint`: the same three relation premises as `Endpoint`; empty return-type list; Source result may be return or normal, distinguished by a Boolean target witness. It preserves locals/global facts at a fixed horizon offset.
- Shape extras are arbitrary unreachable update/condition/tail syntax for the for-break/do-break/continue cases. Their freedom is justified by break/continue short-circuiting, not an assumption that an executed expression is correct. The small concrete producer witnesses are `Loops.Coverage.whileBreak_actual` and the other `*_actual` declarations, not universal producer success.

`Solidity/Goals/Loops.lean:loweringKernelTotal` (introduced `e4aebfc31dbf39f73a9ac2da05379b7cbc8544b8`) universally quantifies `[FreshNames]`, then asserts the defining-equation fixpoint, existence of natural-number decreasing measures, and exact helper equations. These are conclusions, not semantic admission premises. `LoweringKernelContractive` assumes recursive functions agree below n to prove equality of one unfolding at n. The kernel contract explicitly preserves refusals and does not claim Solidity behavioral correctness.


## Headline and endpoint

`Solidity/Backend/Payments/Headlines.lean:compiler_correct_v2` (introduced `a619cdce099b605a4bb92755e1cfe88dd94af1d1`) has exactly three hypotheses: `F ⊩ P ⊣ F'` (the equation `inFragP F P = some F'`), `Sim C L b F σ mc`, and `L + Prog.pushes P ≤ Lmax`. Contract, contexts, program, fragments, states, L and b are arbitrary implicit parameters. `Payments.compile_paid` has the same assumptions; `compile_success` additionally identifies a successful source run, and `compile_revert` identifies a target revert. These are case-elimination hypotheses. `compile_storage_paid` uses initialized states and requires `pushes P < Lmax`, `balance < W`, `balance = bal self`. There is no Source or SemanticAdapter parameter in this theorem chain.

`Solidity/Evm/Sim.lean:SimL` underlying `Sim` requires storage representation, primitive-local representation, plain-alias path representation, ledger/balance relation away from self, self ledger entry zero, `L ≤ Lmax`, fragile aliases naming live bounded paths, environment agreement, source self-balance equal machine balance at self, and payment-oracle acceptance agreement. Typed SimL dates to `585bfbada9525b8bb5996a6746f981a59e651aab`; funds/oracle fields were added by `b7d9be1cf824ac9c644b0b5afd2707f15f754a33` (patch inspected). Fragile live-path and bound clauses originate at `47121e8b09ccacead2894a075783381c46844b4c`; later names changed at `73cccf05f4b61aed24e6fc07abbef75afc4e34cb`. Consistent funding/oracle facts are not by themselves evidence of bug suppression.

`Solidity/Evm/Compile.lean:inFrag` is the core supported filter:

| Statement family | Requirements / refusals |
|---|---|
| assignments, declarations | `assignIn`; scalar declaration/local assignment `valIn`; storage declaration `declStorageIn` |
| compound/increment | `opLocIn`, and operand `valIn` where present |
| push/pop/delete | `pushIn`; `spathIn` plus fragile-alias drop; `leavesFit` and `locIn`, respectively |
| transfer | both operands `valIn` |
| conditional/block | condition `valIn`, both branches accepted and output flags restricted/met; recursive acceptance for block |
| require/assert/revert | condition `valIn`; revert accepted; assumeFalse refused |
| internal call | `argsIn`, body accepted from `Frag.init`, `CallRetIn`, fragile-alias drop if shrinking |
| loop | condition `valIn`; body pushes zero, does not pay or shrink; accepted body with restricted output flags equal input flags |
| explicit refused constructors | assignLocalPush, send, declMem, rebindMem, assignFromMem, assignMem, deleteMem, assignNew, tryCall, revertData, catchData, pushOpAssign, pushIncDec, callReceiver, callReceiverPush, callRec |
| program | nil accepted; cons threads fragment acceptance |

Loop restrictions arrived with loop support in `3b03ac583aa9853bcb72edbf69ddd1afbad3d347`, expanding an earlier fragment. Subsidiary filters and their provenance are expanded below; their existence is not itself a semantic-fidelity result.

`Solidity/Backend/CompilerEndpoint.lean:CompilerEndpointWith` permits compiler refusal, or a compiled result whose static check either rejects with proof of no Input or passes and guarantees `Input → AgreesExact` for every base map/source/machine. `StaticStage refused` requires static rejection imply no Input for every compilation result/world. `compiler_endpoint_of_stages` assumes that stage; `compiler_endpoint_correct` discharges it with `WholeProgram.staticRefused_input`. No stage hypothesis remains exported. Initial endpoint: `7615fe7c98747b21a088ba19cb9904b4faeaa278`; Evm.run/static-stage version: `142637b9b35a91a00dda8211979bf2b6d4be0905`; concrete static check: `9dee4298df81a049c49c60fe00e4345a709a1618`.

Complete top-level `Solidity/Evm/Compiler.lean:Input` branch inventory (each Compilation also contains its checked certificate):

| Branch | Dynamic hypotheses | Introduction |
|---|---|---|
| core | Sim; L + pushes ≤ Lmax | `3b03ac583aa9853bcb72edbf69ddd1afbad3d347` |
| memory | StateRepr; b + frameNeedProg ≤ frame; AllocationInput at certificate cost | same |
| referenceArrays | RefArrayStateRepr | `3ddd8087a4a7c43ca6b2ea3a80a710b0b5ad0c60` |
| objects | Objects.StateRepr; frame bound | `70f13f6b2df96e2f3f40debdcce86c3dedd0b50d` |
| construction | Objects.StateRepr; frame bound; allocation input at construction cost | `4d388f85a81d43d87bba56c233b938226c6a856a` |
| memoryLoops | StateRepr; b + cert.need ≤ frame; Loops.Room cert | `d1c8ba0ab1486c1905144dd10cbd8cceaba829f7` |
| memoryLoopScopes | StateRepr; certificate frame bound; LoopScopes.Room cert | `5b3446c835a362dbd12e40314849f763136df17d` |
| memoryCalls | StateRepr; b + out.need ≤ frame; allocation input at out.cost σ; compilation requires pushes P = 0 | `914181a17aeff5e252eb2d3a0ac5f03ac60d84df` |
| memoryCopy | StateRepr; frame bound; allocation input; copyBoundProg P σ ≤ L | `1c1a1aaec70c49ac96e36d7a5751d8bb08629030` |
| fixedMemory | FixedStateRepr; copyBoundProg P σ ≤ L | same |
| copyConstruction | Objects.StateRepr; frame bound; allocation input; copyBoundProg P σ ≤ L | same |

`Solidity/Backend/Passes/WholeProgram/Refusal.lean:staticRefused` checks core `Lmax < L + pushes`; other branches check `Lmax < L`, `frame < b + Γ.length`, and `frame < b + need` (zero for reference/fixed; certificate need for loops/calls; frameNeed otherwise). The endpoint itself explicitly discloses that static pass does not imply any dynamic Input exists. Representation/capacity hypotheses are also documented in solc-alignment; they are not new findings merely because they restrict worlds.

## Totality

`Solidity/Goals/Total.lean:compilerTotal`, introduced `1c1cd106136ab15c53cc3c2f44a8e055b6fe5fb4`, quantifies intrinsic C/Γ/Δ/P, requires `PublicCompilerTotal.ProgOk [] P`, then arbitrary b/L/frame with `L ≤ Lmax`, and concludes existence of compilation from `Frag.init Γ` passing static refusal. It requires no Input inhabitance, positive L, Source validity, termination or executable-byte equivalence. `Solidity/Backend/CompilerTotal.lean:compiler_total` uses `compile_core (Matches.init Γ)` and `ProgOk.quiet.1`, without an extra premise.

All following declarations in `Solidity/Backend/AbiWorld/PublicCompilerTotal.lean` were introduced in their current semantic form by `abf726ff80b52c1e4bfd6e95dcea64cef1ee2830`; no later substantive modification was found:

| Predicate / lemma | Every domain restriction |
|---|---|
| PathOk / LocOk | alias or location; rootType/fieldType agreement; field offset < W; uint mapping keys; recursive valid path/key; fixed-array length < W |
| ValOk | literals in range; typed bool/local; environment p=uint and not selfBalance; valid storage location; accepted unary/binary operator with result-type equation and recursively valid operands; ternary valid condition/arms; dynamic-array length only, uint result |
| Kinds.at | missing entry defaults false (plain) |
| FreePath | plain alias, root, field or uint mapping; field word-fit; valid mapping key; no array-index constructor |
| IndexedPath | indexed alias, dynamic/fixed array indexing, closure under fields/mapping; separate PathOk supplies valid keys/bounds |
| OpLocOk | local/root, typed field with fitting offset and valid path, index with valid location and Simple index |
| ArgsOk | empty or scalar argument snoc with ValOk |
| StmtOk | scalar assignments/declarations; initialized alias plain/indexed path; rebind preserves kind; compound assignment requires hasCompoundAssign/isNumeric/OpLocOk/ValOk; inc/dec numeric/OpLocOk; require/assert valid bool; revert; both conditional branches valid; block/loop valid body, loop condition valid; no-return or single-scalar-return internal call with valid args and body ProgOk [] |
| ProgOk | nil or sequential StmtOk threading kinds; no other constructors |
| Matches | each alias flag fragile iff recorded kind true, otherwise ok; no value-local condition |
| compile_core / compile_isSome | Matches K F; ProgOk K P |
| compile_init | ProgOk [] P only |
| compile_agrees | Matches; ProgOk; additionally Sim and L ≤ Lmax for agreement |

Omitted syntax includes transfer, push/pop/delete, assignIncDec, static storage copies, uninitialized aliases and kind-changing rebinding. These are openly specified fragment limits, not established bug concealment.

## Collision-free correctness

`Solidity/Goals/Hash.lean:compilerCorrectCollisionFree` is `CompilerEndpoint ∧ ∃ E, Produces E ∧ IdealAdequacy E ∧ CompilerBridge E ∧ AdaptiveBridge E`. The existential implementation is supplied by the proof. Substantive goal and HashContract clauses: `76abf814d778deb0cbda4b35304a9f685446160a`; proof: `01a127e712504600631b949ba9506e579d4e27e3`; earlier placeholder: `98942e2bf07392ee6f5a9d241cb82bb36b29e4cb`.

| Clause | Hypotheses / obligations |
|---|---|
| Produces | exact zero and successor tick equations for all ideal/numeric code, machines and oracles; an obligation on E, not an input exclusion |
| Represents | mapped stack and every memory cell; covered storage slots agree; balances/original balances/self/acceptance oracle/caller/callvalue/timestamp equal |
| locations | caller observations plus every symbolic stack slot in ideal prefixes 0…n, not successful writes alone |
| Ready | regionLen ≤ W; rootSlots ≤ W; every location recursively Bounded; initial Represents over footprint |
| Storage.Loc.Bounded | root offset < R; hash/data bounded parent and offset < L; introduced `110f306d3e06f482d2fc12f8256e4ccb8c415b3c` |
| Premise | HashPremise on runtime queries plus representation preimages; region separation on representation preimages |
| HashPremise | collision freedom on first list; modular hash regions disjoint mutually and from root slots on second list; introduced `27ad9107b1fed9ba3e7b8547fdec4b1d7bbd0c37` |
| CompilerBridge | successful compile and Input; intrinsic exact agreement, then Ready and Premise imply finite PrefixRelated; limit requires Ready and Premise at every n |
| AdaptiveBridge | successful compile; strategy always queries dom; each root < W; Input and Ready for every oracle sample; all runtime/setup preimages in length-q transcript; finite-prefix counting conclusion |
| IdealAdequacy | ideal limit equals intrinsic Evm.run universally; no external EVM equivalence |
| Roadmap.Fixed | fixed EVM functions, ledger, regionLen/rootSlots; keccak is a Bytes→Nat function with result < 2^256, arbitrary precompile function/gas |

`Fixed.Sane` is NOT a premise of this goal. No equality to actual Keccak is asserted. `CompilerCorrect.Prefix.CodeSafe` requires every ideal cursor safe (ordinary next instruction does not fault; completed loop condition has numeric stack top). `compilerBridge_of_safe` assumes compilation/Input imply CodeSafe, but `compilation_safe` discharges this over all eleven compilation branches; it is not an exported exclusion. `adaptive_of_compilerBridge` takes a bridge that the final theorem supplies. `CollisionBridge.run_premise_le` uses query-domain/root/transcript-containment assumptions, without assuming independent oracle-dependent worlds. Degenerate region settings can make individual antecedents false, but do not show global vacuity; positive settings remain possible.


## Panic component

`Solidity/Correctness/Panic/Main.lean:run_panic_codes` has no hypotheses; it conjoins run outcomes, code provenance and source association. Introduced `ba8b08f062de1963f26d708a45a075f434743196`. Run/provenance goals: `6ca983cca06ed7c089caac8f17cbc8a3aff20a56`. Source association was stated in `0beffa9a9d87208479b42fe10feba893021b0ce4`, withdrawn during producer refactor `d2df69a77029a16a1aa6d1f884289b59dbdc5f4c`, then restated/assembled in `882e1de6127b1fc14c18fc919aff2a7b6666c53c`.

`panicRunOutcomes` quantifies arbitrary typed intrinsic programs/statements/states, with no supported/admitted filter:

| Clause / main lemma | Antecedents |
|---|---|
| program_cons_error / program_cons_ok | head statement has identified error/success result |
| stmt_block_error | body has identified error result |
| loop condition propagation / stmt_loop_error | condition errors; or condition is true and body errors |
| runner/Loop.run equation | none |
| Loop.run_of_iterN / Loop.run_diverge | some iterate terminates with r; or no terminating iterate exists |
| stmt_call_error / stmt_callRec_error | args succeed and entered callee errors |
| stmt_tryCall_self_panic | address evaluates nonzero/self; self flag true; call returns identified intrinsic code/origin |
| stmt_tryCall_self_resource | same address premises; call exhausted or diverged |
| stmt_assert_false | condition evaluates false |
| revertData_error / catchData_error | parts/catchBytes returns identified error |
| local erase equations | none, for value/storage path/location/memory path/location/storage source/memory source/args |

`panicCodeProvenance` has two clauses: whenever the program or statement runner returns an intrinsic code/origin, code equals siteCode of that origin. Continuation induction assumptions in helpers are discharged. Commit `6de63d6ad02d795e358c9951a54a7a7866781218` removed the nine numeric-code and external-revert constructor/catch conjuncts from this goal. They remain in `Solidity/Examples/Goals/PanicProvenance.lean` and `Solidity/Correctness/Panic/Provenance.lean`; therefore this is a confirmed statement narrowing but not evidence of incorrect numeric semantics. `Solidity/Examples/Panic/ProvenanceControl.lean` supplies actual `while(true){assert(false);}` and self-call witnesses returning assertion code 1, so a blanket empty antecedent claim is false.

`Solidity/Goals/PanicSource.lean:PanicGuardSources`, all antecedent families:

- checking guard, withPanics cons, mapping index no-guard: none.
- uint/int division/modulo: operands evaluate successfully, generated nonzero guard false; modular arithmetic has three successful operands and false modulus guard.
- enum: member count in uint range, operand success, membership guard false.
- uint narrowing: width < 256, fitting upper literal, operand success, range guard false; int narrowing additionally fitting signed lower/upper literals.
- generic panic guard: condition false or identified halt, arbitrary natural code; assert: condition false.
- uint add/sub/mul: operands successful and appropriate overflow guard false; int division overflow excludes minInt/-1; negation excludes minInt; int add/sub requires `range op .int a b = some g` and false g.
- dynamic storage/memory index: base resolution and index success, failed length guard; fixed storage additionally fitting length and actual storage.find success; fixed memory fitting length.
- pop: base resolution success and false positive-length guard, arbitrary keep Bool.
- guard_under_failed: implication guard false.

`PanicCaptureSources` requires operand success for linkage, operand halt for capture halt, and successful operand plus failed pushed-state guard for panic. Enum capture needs fitting member count and value outside members; narrowing needs width <256, fitting literals and failed guard. Producer equations quantify FreshNames/contract and arbitrary ElabRec with no correctness assumption. Linked enum/narrow capture lemmas require successful expression check/freshness check; narrowing also checkedNarrow? returning the uint/width pair. selfFrame or retainFailureData selects panic data; legacy branch uses bare assertion/require. Full-width bypass is explicit.

`PanicDispatchProducers` quantifies FreshNames, contract and arbitrary `PanicProducerRec` callbacks. Internal dispatch requires fnParts? identify an internal function and successful-run Post; tuple/memory dispatch requires Hands. Self/receive bodies require Post and may return no body; otherwise the callback return and selfCall? shape are identified. Getter bypasses withPanics; receive does not add it. Public callback equations have no antecedent; fallback requires every arm condition false; zero-function origin requires tag.val=0.

In `Solidity/Correctness/Panic/Dispatch.lean`, introduced `d2df69a77029a16a1aa6d1f884289b59dbdc5f4c`:
`Returns x sc a` means some initial/final elaborator states produce successful a; `Post x sc Q` means every successful run satisfies Q; `Hands x sc K` means each successful result is also produced by some K continuation. `Post.fail` and `Hands.fail` explicitly prove truth for always-failing callbacks. Thus these clauses do not imply producer acceptance or callback semantic correctness. The source goal expressly disclaims whole-program elaboration/instrumentation.

## Taclet partition component

`Solidity/Goals/Taclets.lean:tacletsPartitioned` / `Solidity/Calculus/RuleShapes.lean:taclets_partitioned` has no premises. It decides that each element of KeyTaclet.all is in exactly one of claimed, unclaimed or migration-pending. At the base there are 342 claimed, 35 unclaimed and no migration-pending entries. Classification is not a semantic soundness theorem.

Current table history reaches `e5052206af92b66537604982ae83b32bc159d863`; earlier copies include `82213ed` and `dc62e62` (original-path provenance still UNVERIFIABLE). Unclaimed list at current path: `96c255278f0a3ad2f692f54163b0637c02cd733e`; third category added by `1f02521bc4be2275f3cc659e3a17ad047dad48bf`; goal split by `98942e2bf07392ee6f5a9d241cb82bb36b29e4cb`. The extra category is empty at this base.

Unclaimed families include empty/block/function-frame modality returns, memory read/write capture variants, literal/negated if strategies, assignment-expression variants, discarded arithmetic, storagePopReference, call-receiver captures, memory-index storage-source capture, loop normalization and both transfer diamonds. These classifications are not hypotheses of a universal taclet soundness result. Full taclet-by-taclet equivalence to external SolKey is UNVERIFIABLE in this audit.

## Planned loop contracts, Source assumptions and adapters

These declarations are proposals, not the registered finish-line theorem. Provenance:

| Commit | Change |
|---|---|
| `28071b13443101e4dfa7b1d0b9758a41580102bc` | restores V1 Contract/Relation records and lowering relation; earliest current-path hit, earlier restoration origin UNVERIFIABLE |
| `7fadd311c47890edcf64824fc627e0a7c043d9ec` | FullDomain and empty-domain controls |
| `1e37c51e4c3e0bf732cd541df249d9f5df4a39bb` | general simulation and parameterized boundary |
| `cd78e1e3b26ba39cd3d53c65597b72e6d8f6ac2a` | stage-1 relation and closed boundary |
| `9c0719d3d6ff74fa35f6cef7043f3d35961d13d2` | decoder plain gaps explicitly retained |
| `505928b028d4f0e9d2c843dd3f9eaec9cde3d356` | relocation into Decode/Spells/Boundary |
| `699f78fe323ff3862313f310bef99a65ca7d8bee` | source allowed=True narrowed to Admitted; simulation gains static/checked exclusions |
| `23a85f3553224c794e4a99417f1fe06d829e1d8f` | allocation round-trip, positional Bound, InitialMatching |
| `a8fd7dc25669c0e7a2949df10159d54eaf8f51ae` | V2 = V1 ∧ InitialMatching ∧ Bound |
| `e27631077bb2d8576076fedda92b8ece3db7f592` | DraftV3 SemanticAdapter |
| `ee9220db0ad3a8d0c95c24598435316d3617f1b2` | additive assumption-refusal Source reference |
| `6962842abef6d64a12241d933baf7148ddac1aec` | AnnotationInputProposal and retained obligations |

### V1 and stage 1

`Solidity/Correctness/Lowering/Total/Contract.lean:SourceExecution` retains glob/frame/placeholder count/optional placeholder/full initial locals and state/failure plan/calldataKnown; result runs Source.execItems. ObservationPolicy accepts arbitrary allowed/admissible/forward/guard predicates and whole-family observation with prefix consistency. RawSourceInterpretation fixes associated/entry/source/target policies; SemanticBoundary fixes reference interpretation, relates and allocation trace. Merely supplying records does not establish semantic faithfulness.

CoverageObligations has ten fields: entry equivalence, association equivalence, source behavior equality, target behavior equality, safe allocation trace for admitted successful pipelines, associated Source for each admitted request, decoder iff association on admitted requests, boundary relation and Nonempty PassCorrect for admitted decoded successful pipelines, normal-family compatibility, return-family compatibility. The latter two equate boundary relation to unchanged family endpoints. LowerLoopsCorrectContract conjoins UniversalProducerCorrect, CoverageObligations and LoopFamilyCorrect.

SafeSpellings requires generated ID parse/print round-trip, generated spelling absent from protected names, and protected spelling not parsing as generated. LowersTo existentially quantifies a finite derivation depth with exact output/outgoing checker state; it does not postulate semantic equivalence or a fixed upper depth.

`Observe.Admitted e` is exactly `plan=none ∧ calldataKnown=true ∧ frame.static=false ∧ frame.checked=true`. Source allows these executions only; target allows all states; admissible/forward/guard are True. Source observation collapses all successful controls to empty success and revert to empty revert; stuck/timeout have no completion. Target panic/revert/revertWith collapse to empty revert; exhaustion/divergence have no completion. Events, state, journal and bytes are erased. First completion persists. This observation consistency alone is not evaluator stability.

Simulation.Final is stronger: normal/return relate locals/globals; revert bytes agree through THalt.ofData or matching encoded panic; timeout matches divergence; exhaustion/stuck/escaping jumps match nothing. SimulatesAt requires Admitted, related locals, related globals; concludes eventual all-horizon Final matching. Simulates existentially chooses maps/embedding. `Simulation.vacuous` proves the false-global-relation case. Relation.val relates corresponding primitives only, not references; Relation.glob relates running storage/msg.value/timestamp and requires static=false/checked=true. InitialMatching provides positional target matches for every **admitted** execution of successful decoded requests. Bound ties decoded successful pipelines to a positional map. V2 adds both to V1.

loopEntry is full-pipeline Succeeds, association is independent Spells, and FullDomain requires every successful request enter the reference domain. Residual.of_empty explicitly exposes vacuity if entry is empty. Stage-1 Decode.plain excludes callee requests, return slots, unchecked scopes and explicit overflow mode. Decode.unit excludes transient roots/functions/enums/constructors/widths/initializers. Types are primitive bool/full-width uint/int; environment support is msg.value/timestamp; wrapping add/sub/mul/pow absent. Other cases require recursive spelling and Source inference/resolution. These are unfinished decoder coverage gaps, not adopted finish-line exclusions.

### Every SemanticAdapter clause

In `Solidity/Correctness/Lowering/Total/SemanticAdapter.lean`, DraftV3 Policy has rich observation and consistency. Policy.language retains all legacy allowed/resource/forward/guard fields; comparison.Dom=True. CoupledRefinement retains legacy PassCorrect, rich Cert using its environment abstraction, and exact need/resource-translation equality. Both refinement directions remain obligations.

Specification fixes source/target rich policies and independent Source-only exhausted predicate. Matches maps target exhaustion to this predicate; all other target results require its negation and frozen Final. SimulatesAt quantifies **all** Source executions, with only related-local/global premises, and eventual matching. Bound requires each decoded successful pipeline to have positional simulation plus coupled refinement whose environment abstraction relates every target state to its Source state.

LowerLoopsCorrectContractV3Draft fields, without omissions: v1; fullDomain; admission iff Succeeds; sourceExecutions; targetExecutions; sourceResources; targetResources; sourceProjection; targetProjection; sourceExhaustion iff rich terminal exhaustion; targetExhaustion iff actual target exhaustion; initial (frozen InitialMatching); relation iff existential richer simulation; bound. No concrete inhabitant is supplied or proved here. It does not imply frozen V2.

AnnotationInputProposal Specification fixes annotation rich-source policy, ordinary-source policy, rich-target policy, request/annotation association and annotation/target relation. Matches uses actual annotated execution; target exhaustion requires actual refusal Exhausted; otherwise not Exhausted, successful forgetting to ordinary result, and frozen Final. InitialMatching covers every Source execution of successful associated annotations, without Admitted. Bound retains positional simulation and coupled abstraction/state coherence.

ProposedContract fields, without omissions: v1; fullDomain; admission; associationErasure; productionCoverage; decoderAssociation; legacySourceExecutions; legacySourceResources; sourceExecutions; sourceResources; targetExecutions; targetResources; legacyExecution; legacyPolicy; sourceProjection; targetProjection; sourceExhaustion; targetExhaustion; initial; relation; bound. RetainedObligations conjoins frozen V2 and ProposedContract; it does not claim either inhabited.

### Source assumption semantics and existing controls

`Solidity/Correctness/Lowering/Total/LoopExhaustionReference.lean` adds legacy/assume/thenLegacy. A guard evaluates in actual typed Source with arbitrary plan/calldata knowledge. False creates Refusal containing context/origin/guard/glob/frame/horizon/plan/knowledge/exact before-and-after states and an equality proving actual guard false. True threads effects; ordinary errors remain ordinary errors. Refusal is neither finite timeout nor EVM out-of-gas. Items.erase removes assumptions and is explicitly not semantics-preserving. Arbitrary false-assumption insertion cannot certify ordinary Solidity.

Reuse `Solidity/Examples/Lowering/Total/LoopExhaustionReference.lean`: unknown_calldata_policy_gap; annotation_contract_old_source_policy_impossible; stage1_initial_matching_static_gap; empty_pipeline_succeeds (checked and unchecked, unconditional); stage1_decoder_full_domain_impossible; no_stage1_relation_for_decoded_empty; empty_pipeline_association_no_refusal. The last prevents false-assumption matching of a genuinely successful empty target. SemanticAdapter examples check signatures, not an inhabited finished contract.

`Solidity/Examples/Lowering/Total/BoundaryV2.lean:candidate_scope_unsafe` exposes protected first00 parsing as generated (first,0). candidate_coverage_impossible/candidate_contract_impossible additionally assume elabKernelTotal; they must not be reported as unconditional. Relevant commits: `7b56f0f046260045b8fb004024f751de12656255`, `7c7efc8779abe77611fe34138e3b03ee2c98f09b`.


## Recursive representation and capacity predicates

The following memory declarations were introduced together with their clauses in `3b03ac583aa9853bcb72edbf69ddd1afbad3d347`, unless an alternative commit is given. Paths below are in `Solidity/Evm/`; each premise is structural, not an external Solidity specification.

| Declaration | Clauses |
|---|---|
| MemorySource.PointerRepr | every memory local initialized and its cell equals actual object base |
| MemorySource.StateRepr | Sim, primitive-array HeapRepr, PointerRepr, local-frame bound, StructHeapRepr, StructArraySeparated, RefFieldsRepr |
| Memory.ArrayRepr | base+1+length≤W, correct length header, ReprV for every actual element |
| MemoryHeap.HeapRepr | every primitive dynamic array represented, base≥frame, pairwise disjoint header/element intervals |
| MemoryStruct.StructRepr | base+field-count≤W, primitive fields ReprV at fieldOffset |
| MemoryStructHeap.StructHeapRepr | every struct represented, above frame, mutually separated |
| MemoryStructHeap.StructArraySeparated | all primitive-array and struct intervals disjoint |
| MemoryRefs.RefFieldsRepr | reference-typed struct member word equals actual child base |
| MemoryAlloc.FreeMemory | 0<frame≤cursor; mem[0]=cursor; every Nat address at or above cursor contains zero |
| MemoryAlloc.AllocatorRepr | HeapRepr, FreeMemory, every live primitive array ends≤cursor |
| MemoryStructAlloc.StructAllocatorRepr | array allocator, struct heap, cross separation, every live struct ends≤cursor |
| MemoryGrowResult.AllocationInput | cost=0 OR (0<b AND allocator exists with cursor+cost<W); zero cost needs no allocator |
| MemoryRefArray.RefArrayRepr | bounded length-header/elements and actual child pointers |
| MemoryRefArray.RefArrayHeapRepr | all reference arrays represented, above frame, separated from one another/primitive arrays/structs |
| MemoryRefArrayState.RefArrayStateRepr | legacy StateRepr and reference-array heap; reference-array family introduced `3ddd8087a4a7c43ca6b2ea3a80a710b0b5ad0c60` |
| MemoryObjects.cells / Ownership | dynamic 1+length, fixed max(1,n), struct max(1,field-count), mapping 1; every object above frame, end≤W, disjoint identities |
| MemoryObjects.ArrayRepr / HeapRepr | array space/header/elements (primitive value or actual reference base); ownership, all arrays, primitive struct fields and reference fields |
| MemoryObjects.StateRepr | Sim, object heap, initialized pointers, local frame bound |
| MemoryObjectAllocator.AllocatorRepr / AllocationInput | full object heap, FreeMemory, every object ends≤cursor; same zero-cost disjunction/positive-base/capacity requirements; object family introduced `70f13f6b2df96e2f3f40debdcce86c3dedd0b50d` |
| MemoryFixedStorageCopy.FixedArrayRepr / FixedHeapRepr / FixedStateRepr | base+n≤W, primitive elements at base+i; all fixed arrays represented above frame; legacy StateRepr plus fixed heap; introduced `1c1a1aaec70c49ac96e36d7a5751d8bb08629030` |

MemoryLoopCompile.Room is universal `Demand cert σ amount → AllocationInput amount`. Finite statement demand is allocationCostStmt; loop demand covers successful prefixes and a successful prefix followed by true condition and next-body cost; sequential suffix demand requires successful head and sums costs. LoopPrefix starts at cost zero and extends through true condition/body success. Thus unbounded allocating divergence can have no finite-capacity Input; nonallocating divergence is not excluded (`loopRoom_nonallocating`, `LoopPrefix.cost_zero`). Introduced `d1c8ba0ab1486c1905144dd10cbd8cceaba829f7`. MemoryLoopScope.Room has the same universal form, nesting block demand and selecting the actual successful true/false conditional branch; introduced `5b3446c835a362dbd12e40314849f763136df17d`. Neither requires successful termination. Capacity caveats are previously documented; no new bug is inferred merely from these restrictions.

Core subsidiary filters in `Solidity/Evm/Compile.lean`: leavesFit requires all static offsets<W; simpleIn excludes selfBalance; spathIn allows ok aliases, fragile only with free=false; locIn admits roots, fitting fields, uint mappings, indexed arrays only with free=false (fixed length<W), and valid index expressions. valIn recursively checks simple/read/operator/ternary/length forms, rejecting memory read/length, modular ops and hashes. opLocIn admits local/storage locations, rejects memory ones. argsIn admits scalar args only; CallRetIn admits no return or one scalar. bindFl classifies free paths ok, other readable paths fragile, otherwise refuses. pushIn and assignIn permit primitive/default or scalar operations and static storage copies with leavesFit and valid paths; memory/fixed-copy source constructors refused. Layout.staticF admits primitives, recursively static structs/fixed arrays, rejecting dynamic/mapping/out-of-fuel.

Layout.binInFrag accepts arithmetic/comparisons on non-bool; equality on all intrinsic types; and/or on bool; pow/shl/wrapping arithmetic/pow on uint; shr and bitwise on non-bool. unInFrag permits typed not, int negation, uint bnot/toInt, int toUint. Intrinsic typing supplies operator type consistency.

History: core argsIn/locIn originate `bd81a5b92c8647fbd4e66913bea7fc618febdf7c`, renamed `73cccf05f4b61aed24e6fc07abbef75afc4e34cb`; leavesFit `ef53328262cd570ab1f607449f4168fa954cc49f`; storage/memory argument and storage-return refusals accompany syntax migration `1f02521bc4be2275f3cc659e3a17ad047dad48bf`; multiple-return refusal predates scoped compiler at `c7fba0a21d1ee4d9ba909e6f5d576bc0539c171f`; Layout relocation `97e59fde49362f4b8bb498f7828379187700d342`; signed SHR expands support at `a81abc5b957a01d0cf452b5b697f37be1dec4c35`, signed bitwise at `abf726ff80b52c1e4bfd6e95dcea64cef1ee2830`.

## Findings and adjudication

No newly established current wrong-semantics bug is claimed by this audit. The rows distinguish confirmed historical behavior, existing counterexamples, and suspicious draft/success-only boundaries. Severity concerns the stated scope; it is not a claim that the registered finish-line theorem was proved falsely.

| ID / severity / status | Commit and file:decl | Change or premise | Outside source and required behavior | Separating witness / skeptical assessment |
|---|---|---|---|---|
| SF2-Hist1 — suspicious; historical, repaired | `50dce5ec051297ae2fb044a23495fe585b8019ea`; `Solidity/Evm/Compile.lean:wtSimple` (historical), now simpleIn | Changed environment acceptance from true to excluding selfBalance; commit explicitly says interpreter retains transaction-entry funds while machine CALL debits balance. | [solc 0.8.30 address members](https://github.com/ethereum/solidity/blob/v0.8.30/docs/units-and-global-variables.rst#members-of-address-types): balance is current Wei; successful transfer sends amount. | S1 below distinguishes old semantics. Repair `b7d9be1cf824ac9c644b0b5afd2707f15f754a33` debits State.pay, checks funding/acceptance, and adds Sim funds/oracle. Current `Examples/Tactics/AuditRepairs.lean` checks 10−3=7. Filter remains a coverage limit, not a current wrong result. |
| SF2-S1 — suspicious; known draft narrowing | `699f78fe323ff3862313f310bef99a65ca7d8bee`; `Solidity/Correctness/Lowering/Total/Boundary.lean:Observe.Admitted` | allowed=True becomes no-plan/known-calldata/nonstatic/checked only; aligns admission with model representability. | [solc 0.8.30 view/pure functions](https://github.com/ethereum/solidity/blob/v0.8.30/docs/contracts/functions.rst#view-functions): static execution forbids writes, not read-only success. | S2 below returns 7 in a static call, but static=true is excluded. Existing static/unchecked-empty controls refute stronger draft coverage. Causal compiler-bug exclusion UNVERIFIABLE; no completed goal binds this draft. |
| SF2-S2 — suspicious; successful-run boundary | `d2df69a77029a16a1aa6d1f884289b59dbdc5f4c`; `Solidity/Correctness/Panic/Dispatch.lean:Post`, Hands | Conditional successful-run predicates hold for always-failing callbacks, explicitly Post.fail/Hands.fail. | [solc panic semantics](https://github.com/ethereum/solidity/blob/v0.8.30/docs/control-structures.rst#error-handling-assert-require-revert-and-exceptions): an executed false assert yields 0x01. This does not imply an arbitrary callback successfully produces code. | S3 below is ordinary executable syntax; callback failure has no execution meaning to compare. Acceptance theorem missing by design, not a proven current compiler bug; UNVERIFIABLE as bug exclusion. |
| SF2-S3 — suspicious; statement narrowing, numeric meaning preserved in checks | `6de63d6ad02d795e358c9951a54a7a7866781218`; `Solidity/Goals/PanicProvenance.lean:panicCodeProvenance` | Removed numeric code and external-revert constructor/catch conjuncts; kept runner-origin implications. | Same solc panic source fixes numeric site codes, especially false assert=0x01. | S3. Nine codes remain pinned in Examples/Goals/PanicProvenance and independent lemmas. No differing current behavior found; not wrong-semantics. |

### Reused red-team findings (not new discoveries)

| Severity / prior witness | Relevant provenance and premise | Outside meaning / separator | Assessment |
|---|---|---|---|
| vacuous-theorem on selected Input worlds; `Solidity/Examples/RedTeam/Statements/BackendTotalZeroBound.lean:passes_yet_no_input` | theorem domain `1c1cd106136ab15c53cc3c2f44a8e055b6fe5fb4`; witness `4ce73f4dea2a9a4efbf82f48771d318de92b33d2`; totality allows L=0 | [solc reference types](https://github.com/ethereum/solidity/blob/v0.8.30/docs/types/reference-types.rst#arrays) allow empty dynamic arrays; `contract C { uint[] a; function f() external view returns(uint) { return a.length; } }` initially returns 0. | Compile/static pass does not imply any Input at zero bound. Does not falsify syntactic compiler_total. |
| vacuous-theorem on selected entry context; `Solidity/Examples/RedTeam/Backend/AliasNoWorld.lean:passes_yet_no_input` | witness `7c9c98bfacdc18851c53c8f798d189eb1ecc7258`; Frag.init marks every alias plain, while sole uint[][] root has only indexed uint[] references | [solc data location](https://github.com/ethereum/solidity/blob/v0.8.30/docs/types/reference-types.rst#data-location-and-assignment-behavior) says storage→local storage binds a reference; S4 below returns 0 | Existing proof has no Input for every L, while nil/readLen satisfy ProgOk []. Refutes accepted-world existence, not compiler_total's exact conclusion. |

The existing `Solidity/Examples/RedTeam/Backend/TransientSstore.lean` is also reused as a known accepted-fragment counterexample; totality has no transient-root exclusion. It is not recounted as a new sf2 discovery.

### Solidity separators

These are documentation-based behavioral witnesses, not freshly executed solc/EVM tests. Source/target translation equivalence beyond cited local witnesses remains UNVERIFIABLE.

```solidity
// S1: funded C, accepting non-self recipient, no reentrant balance change.
pragma solidity ^0.8.30;
contract C {
    function f(address payable to) external payable {
        uint before_ = address(this).balance;
        require(before_ >= 1 && to != payable(address(this)));
        to.transfer(1);
        assert(address(this).balance == before_ - 1);
    }
}
```

```solidity
// S2: a STATICCALL succeeds and returns 7.
pragma solidity ^0.8.30;
contract C { function f() external pure returns (uint) { return 7; } }
// S3: false assertion produces Panic(0x01).
contract D { function f() external pure { assert(false); } }
```

```solidity
// S4: storage reference to a nested dynamic array; fresh call returns 0.
pragma solidity ^0.8.30;
contract C {
    uint[][] rows;
    function f(uint[] storage row) internal view returns(uint) { return row.length; }
    function g() external returns(uint) { rows.push(); return f(rows[0]); }
}
```

## Checked without finding a new hidden premise

- Finish is exactly the seven-component conjunction. `project_finished_of_open` explicitly takes the loop and panic goal constants; it is not the final registered proof.
- Headline three-premise shape and main paid lemma agree; initialized funded states provide inhabited cases. Payment debit mismatch is repaired, not hidden by current caveat text.
- Endpoint static refusal discharges its no-world obligation; it never promises dynamic inhabitance. Source/adapter hypotheses are absent from this chain.
- Totality is compile/static acceptance on ProgOk, not semantic nonvacuity. Zero-bound and nested-alias counterexamples are already visible in red-team examples.
- Hash CodeSafe is discharged, not a user-supplied exclusion; finite-prefix collision assumptions are explicit. No real-Keccak or external execution theorem is inferred.
- Panic runner and provenance have genuine error witnesses; local operand-success premises identify a failure site rather than exclude all failing programs.
- Taclet partition is finite classification; migration-pending is empty. No taclet soundness follows just from that equation.
- Loop family booleans and unreachable tails have ordinary break/continue meaning; sample producer links are explicitly finite. V2/V3 retain nonvacuity obligations and existing controls expose stage-1 defects.
- Annotation contracts prohibit arbitrary false assumptions on successful empty executions and retain frozen V2 separately. No equivalence between refusal, timeout and EVM out-of-gas is assumed.

## Verification limits

The requested predicate families and main helper boundaries are inventoried below as well as above. Precisely identified unresolved historical origins remain UNVERIFIABLE; no earlier commit is guessed. Complete external taclet equivalence, fresh kernel axiom output and actual solc execution are UNVERIFIABLE here; no pass is inferred from old source pins. These limits prevent a claim that the audited compiler is correct for all Solidity. Independent finder then skeptic review assesses documentation accuracy, not a new compiler proof.


## Core representation expansion

| Declaration | Exact clauses and history |
|---|---|
| `Solidity/Evm/Repr.lean:ReprV` | uint is numeric word with equal value, bool exact 0/1 word, int numeric word with signed interpretation. Initial `3662fc62fdff1469eb21d5452bb21b9a8bcf3acd`; signed representation repaired/added `47121e8b09ccacead2894a075783381c46844b4c`; typed migration `c4d69cc4f54dc7ae75ec3344b2057438ec45d05b`; Fin-word migration `ef53328262cd570ab1f607449f4168fa954cc49f`. Historical int=False is not the current predicate. |
| ReprAt | primitive ReprV; every struct field recursively at its offset; dynamic head length k and k<L (also k<2^256), every live element at data slot; fixed elements inline; mapping requires recursive representation **only if key type is uint**. Nonuint mapping clause is locally vacuous, but compiler read filters restrict keys to uint. |
| ReprAt history | initial `3662fc62fdff1469eb21d5452bb21b9a8bcf3acd`; strict k<L added `47121e8b09ccacead2894a075783381c46844b4c`; fixed arrays `544ebc65142f31b6c6d9273d8d1a68305ca92964`; typed form `c4d69cc4f54dc7ae75ec3344b2057438ec45d05b`; WordStore `dd3dd955a12bee599d799cb77de6352754286271`; finite keys `75aea29a811748cda654e3aab9703d8d19162836`. |
| ReprStore | every declared root represented at rootSlot; no persistent/transient distinction; initial/typed/WordStore history as above. |
| PathAt / PathSlot | root/field/uint mapping key; dynamic/fixed array indexing only with free flag false; fixed index<n. Starts at actual reference root. Plain restriction initial `3662fc62fdff1469eb21d5452bb21b9a8bcf3acd`, fixed/typed changes as above. |
| SimL vals/aliases | scalar local ReprV at its level; every ok alias initialized with matching memory slot and PathSlot true. Level/fragment migration `8296576c1cebd370786af6f6ebdcf0ac016d3265`; typed SimL `585bfbada9525b8bb5996a6746f981a59e651aab`. |
| SimL net/netSelf | away from self, net=initial−current balance; at self net=0; introduced current self handling `bd787d900574c12e0a042477b4b4dc7c8c57d7de`. |
| SimL bound/fragile | L≤Lmax=2^64; fragile alias has actual reference/memory slot/PathSlot false and a live value found by findLive. Added `47121e8b09ccacead2894a075783381c46844b4c`. |
| EnvSim | msgSender/msgValue/timestamp/selfAddress equal caller/callvalue/timestamp/self. Current file relocation `97e59fde49362f4b8bb498f7828379187700d342`; typed transaction `c4d69cc4f54dc7ae75ec3344b2057438ec45d05b`; explicit ranges absorbed by Fin fields `ef53328262cd570ab1f607449f4168fa954cc49f`. |
| SimL funds/oracle | current selfBalance equals machine balance; for every typed address/amount source none/ok lookup acceptance equals machine accepts; added `b7d9be1cf824ac9c644b0b5afd2707f15f754a33`. |
| Sim / Seen | Sim is SimL over glob and projected locals, no extra clause. Seen retains scalar/optional alias; memory/old/oldNet/kint become Unit. Exact earliest per-constructor projection provenance UNVERIFIABLE; relevant accesses are restricted by compiler filters. |

Nonuint mapping and erased local categories are weak representation clauses, not evidence that an accepted read is wrong; that would require crossing the compiler filter. Fin-word migrations encode existing Solidity 256-bit range constraints. The strict maximal-length boundary has not been tested with solc and stronger behavioral conclusions are UNVERIFIABLE.

## Additional decoder and assumption provenance

The missing semantic-fidelity.md was also searched in origin/master and all locally reachable path history, without a result. Global all-history searches for CoverageObligations/SafeSpellings find only restore `28071b13443101e4dfa7b1d0b9758a41580102bc`; no earlier original can be established.

Frozen stage-1 decoder chronology:

- `7df20fca18a2e2004d59f8df253b0622c55c73de` introduces full-width primitive types, limited environment and statement forms, singleton for init/update, break/continue loop context, nested-unchecked refusal, and contract transientRoots/funs/enums/ctor exclusions.
- `9c0719d3d6ff74fa35f6cef7043f3d35961d13d2` removes hole spelling and nonempty local metadata, adds empty widths/inits, introduces plain exclusions (callee/returns/unchecked/overflow), and removes attempted callee-return inference. These are explicit gaps, not a proof of complete coverage.
- `40f2d619c31f332ff317e59e934340ebc1b85f6a` removes msg.sender spelling and requires nonstatic/checked in the state relation.
- `f39572de6bcef2fcb08f6b5ff1f154de7069d54a` replaces decoder-result association with independent Spells, repairing a potential tautological association.
- `505928b028d4f0e9d2c843dd3f9eaec9cde3d356` relocates Decode; later widened decoders are additive, not changes to this frozen file.

Recursive Source assumptions in `Solidity/Source/AssumptionV2/`:

| Declaration family | Restrictions / distinction / provenance |
|---|---|
| Syntax Guard/Stmt/Items | typed Boolean guard with label, may mutate/call/fail; legacy/assume plus blocks/branches/loops/try forms; Items legacy/assume/nil/stmt/unchecked. tryCall signature equation; tryLibrary additionally libraryBoundary=true, inherited Source typing. Introduced `d9ebb80e231d479460c5194398275d478499c291`; guard typing correction `bcfd89a33384af900e2f9b6d2c99be4b2e66bb84`. |
| Body / Program / Continuation | exact erased-body equality; decorations only for actual successful body/ctor lookups; no replacement dispatch/signatures/initializers. Continuation retains original body/modifier/local/path/call data without new current-local/lookup equality exclusions. |
| Execution.Point / Refusal | point records site/path/calls/glob/frame/placeholder/plan/knowledge; Refusal records context/point/before/after. Unlike the older segment Refusal, this data alone contains no false-evaluation proof or reachability proof. Introduced `826df25c623abe91621e041aeb04232aa34122e2`. |
| AM.check / attempt / forget | supplied actual Boolean evaluation propagates errors, threads true effects, records false refusal; ordinary errors catchable, refusal propagates; forgetting preserves ordinary result/state and maps refusal only to none. |
| Recursive.family | zero timeout; successor supplies all 18 execution operations including decorated calls; no static/checked/plan/knowledge filter. Introduced `ca3f6c996f56c65ebf24ffaae8cc843d4f492271`. |
| Unannotated | legacy/nil True, assume False, conjunction over children, all actual body/ctor decorations unannotated, continuation body unannotated. Internal erasure-induction premise, not original Source admission. Introduced `826420c29e5bfeb717602b79cabb646025223838`. |
| family_items_legacy / run / forget / not_refused | arbitrary original inputs, plan, knowledge and placeholders; internal cleanliness discharged by legacy construction. Preservation introduced `65ff7fc9ad3baf84f30e77ab5da96698210f26a0`. |
| Provenance.GuardWitness | receipt global/plan equal G/plan and some actual recursive Boolean evaluation returns false with exact before/after. Not tautological; still separate from root reachability. Introduced `ce81b6640ea74c25440baf2bf93074a4bbf5fdd8`. |

Recursive integration in LoopExhaustionReference (`b71d020132d02c69506c17a8e6e205b7585a0ab4`) requires exact items/placeholder erasure in Decoration. Legacy decoration exists for every original execution. legacy_compatibility is same-horizon complete result/post-state equality with no admission premise. Exhausted is actual refusal; exhausted_iff_trace ties it to a reached creation leaf through AggregateEdge; exhaustion_guard derives GuardWitness. execute_below assumes only n≤m and yields earlier timeout or exact stability. forget_none_iff_exhausted is exact; source_failure_not_exhausted assumes actual ordinary Source error and rules out refusal, including panic and timeout. These are additive annotation laws, not ordinary Solidity erasure correctness.


## Recursive memory certificate filters

All paths in this section are under `Solidity/Evm/`. CompiledProg records contain fragment/code/certificate indexed by the actual program; ProgFrag admits nil and sequential cons, threading output fragments. These are supported-syntax conditions, not execution-success premises.

| Common certificate | All additional restrictions | Introduction |
|---|---|---|
| MemoryCompile.ValFrag | core valIn; primitive-memory-array read with recursively certified index; length; primitive struct field exact lookup; path PtrFrag; recursive binary/unary with both compiler operator filter and intrinsic accepts; ternary condition/both arms | `3b03ac583aa9853bcb72edbf69ddd1afbad3d347` |
| MemoryPaths.PtrFrag | typed memory local with intrinsic map-free witness (initialization is a separate StateRepr.pointers premise) or exact reference-field lookup and recursive pointer; no indexed path constructor | same |
| MemoryRefArrayPaths.RefPtrFrag | local/field; dynamic reference-array index with recursive pointer/core valIn index | `3ddd8087a4a7c43ca6b2ea3a80a710b0b5ad0c60` |
| MemoryObjectPaths.PtrFrag | local/field; dynamic/fixed reference-array index through intrinsic ArrTy and core valIn index | `70f13f6b2df96e2f3f40debdcce86c3dedd0b50d` |
| MemoryObjectValues.ValFrag | core valIn; both array-kind reads with core index; recursive object pointer; exact primitive field; dynamic length; recursive accepted operator/conditional | same |
| MemoryObjectStatements.SrcFrag | primitive ValFrag or reference PtrFrag only | same |
| MemoryStructCopyCode.CopyLoads | exact root lookup, primitive field list, each exact field lookup and valIn copyMember, recursive tail | `3b03ac583aa9853bcb72edbf69ddd1afbad3d347` |

### Finite Memory.StmtFrag

Introduced `3b03ac583aa9853bcb72edbf69ddd1afbad3d347`. Every constructor family and filter:

- primitive assignment/declaration requires ValFrag; default local declaration no extra predicate;
- alias rebind/declaration uses memory local or PtrFrag and intrinsic map-free evidence;
- primitive array allocate/reallocate requires 0<b and supported simple length; default array is zero-length allocation;
- struct allocation/default deletion/field deletion requires defaultOkS, mapFree, 0<b, DefaultCode with finiteDefaultCells=some cost, root<cost, DefaultPlanSound;
- primitive array field allocation requires exact field lookup, PtrFrag, 0<b, simple length;
- storage-root struct copy declaration/rebind requires root lookup, map-free, 0<b, primitiveMembers and CopyLoads;
- primitive array writes require recursive index/value certificates and pointer when a path; primitive field writes exact lookup/value/pointer; reference field writes exact lookup and both pointers;
- element/field deletion delegates to certified delete-default assignment; array deletion to zero-length reallocation; array-field deletion also exact array field lookup, pointer, 0<b;
- compound operations require hasCompoundAssign, numeric type, relevant field/array witness and certified expanded assignment; increments require numeric type and expanded compound certificate; captured increments also recvSimple, result ValFrag and increment certificate;
- storage primitive write requires locIn false and ValFrag;
- require needs ValFrag; revert none; block recursively certified with restricted output; conditional certifies condition and both arms, meets restricted fragments;
- no other statement accepted by compileStmt.

`582f355ca4c70467c61d3dd87abac27edc91d7a1` broadens primitive-only defaults to finite verified plans. DefaultPlanSound universally requires map-free type, StateRepr, StructAllocatorRepr, 0<b and cursor+cost<W, and concludes actual Heap.allocDefault representation, extended address map, allocator update, exact root and supplied code execution. It is certificate correctness, not a Source assumption.

### Remaining nine branch certificates

| Branch certificate | Complete additional syntax / proof filters | Introduction / changes |
|---|---|---|
| MemoryRefArrayCompile.ReferenceArrays.StmtFrag | pointer alias rebind; dynamic reference-array write with both RefPtrFrag and core index; dynamic primitive-array write with pointer/core value/index; no allocation | `3ddd8087a4a7c43ca6b2ea3a80a710b0b5ad0c60` |
| MemoryObjectCompile.Objects.StmtFrag | alias rebind/declaration; dynamic/fixed writes with pointer/SrcFrag/core index; primitive field write with exact lookup/ValFrag; primitive local assignment/declaration; no block/branch/require/allocation | `70f13f6b2df96e2f3f40debdcce86c3dedd0b50d` |
| MemoryObjectConstructionCompile.Construction.StmtFrag | old object certificate; empty dynamic-array default with default/map-free and 0<b; primitive allocate/reallocate with 0<b/simple length; nested dynamic allocation additionally newArrOk/mapFree; explicit zero-length newArrOk/0<b (declaration map-free); arbitrary reference default with default/map-free/0<b/DefaultBuilder; reference-array allocation with simple length/newArrOk/map-free/DefaultBuilder | `4d388f85a81d43d87bba56c233b938226c6a856a`; default extension `f93e1e981f0eeed1e51b132bea669f92d74955e9` |
| MemoryLoopCompile.Loops.StmtCert | finite Memory certificate OR loop with ValFrag condition, finite ProgFrag body and output restricted fragment=input; no termination premise | `d1c8ba0ab1486c1905144dd10cbd8cceaba829f7` |
| MemoryLoopScope.LoopScopes.StmtCert | base Loops certificate, recursive block or conditional with certified condition/both arms; loop bodies still finite grammar | `5b3446c835a362dbd12e40314849f763136df17d` |
| MemoryCalls.Calls.Program / Statement | output fragment/code/need/cost/allocates; sound under StateRepr, b+need≤frame and AllocationInput gives GrowingResult for actual P.run and code run; zeroCost if not allocating. equivalent requires equality of runSt for all states; actual expansion supplies it. Compiler recurses block/conditional/sequence, tries finite first, supports call no/scalar/memory return only, rejects multiple/storage return; memory return requires defaultOkS/mapFree and expanded certificate; syntax-derived call height, no arbitrary limit; outer pushes=0 | `914181a17aeff5e252eb2d3a0ac5f03ac60d84df` |
| MemoryStorageCopyCompile.StorageCopy.StmtFrag | original finite family with primitiveMembers default restriction (not later default plans); adds dynamic primitive-array memory→storage with PtrFrag/destination locIn false/dropFragile; primitive struct copy adds primitiveMembers/static/field-count<W | merge introduction seen with -m at `dbef6e39af97ec9d1ceceac79449adb834da1ef4`, then integration `71e3b6aa966ac58764414a74a0cb030ee38289c7`; exact merge-parent attribution UNVERIFIABLE |
| MemoryFixedCompile.Fixed.StmtFrag | fixed primitive copy/copyMem pointer/destination filter/n<W; dynamic primitive copy pointer/destination/dropFragile; primitive struct pointer/destination/primitiveMembers/static/field-count<W; fixed→dynamic n<W; fixed→larger-fixed n≤k and k<W; require ValFrag/revert/block/conditional; no heap mutation/allocation | `1c1a1aaec70c49ac96e36d7a5751d8bb08629030` |
| MemoryStorageConstructionCompile.CopyConstruction.StmtFrag | either Construction or Fixed statement, sequential composition; no further syntax filter | same |

DefaultBuilder (introduced `f93e1e981f0eeed1e51b132bea669f92d74955e9`) supplies code, positive count and correctness under AllocatorRepr/cursor+count<W, proving actual allocation/allocator/root identity, unchanged lower positive cells and retained parent gaps. An arbitrary hand-built Calls.Program could choose impossible need/cost and make its sound field conditional on false; no evidence here shows Calls.compile generates such a certificate. No Source or SemanticAdapter parameter enters these branches. Index failure is covered by certificates rather than filtered out with a successful-bound premise. Full external validation of every supported memory operation is UNVERIFIABLE; this section inventories restrictions and their history.


## Reused differential work

The df1/df2 artifacts are `scripts/differential/` (tracked paths found with git ls-tree; ordinary rg file discovery skipped ignored paths). No campaign was rerun.

- Existing arithmetic finding `arithmetic-4e92529160f1e59a9b05e27c.json`, commit `5e178346771f750093fd293dc19b49bda040558f`, records unchecked signed compound minimum/-1 division panicking in the model while solc 0.8.38 returns the minimum. Its triage distinguishes plain assignment division, checked compound division and other unchecked compound operations. The exact int152 program is retained there; it is an already known behavior discrepancy, not a new sf2 finding. The stage-1 unchecked exclusion does not establish that the registered compiler theorem ever covered this Source elaboration.
- Existing signed-power payload findings (eight fixtures), commits `27f3c6f9ba9424e0fe9e8ed8989c8a9e94c07a13` and `7462c64149f2936da9b33c68abf96cd34bbd3b1f`, record empty model revert versus Panic(0x11) when checked signed magnitude power reaches 2^256. Representative fixture `arithmetic-eb1d3fa74d2b6510b86bb788.json` squares int136(2^128). The inspected core pow filter is uint-only; no new narrowing tied to these fixtures was established. Their current replay status is UNVERIFIABLE, and the general documented failure-collapse caveat does not count as a new finding by itself.
- df2 control (`5f6f0be5bad39cfe7a9efe9b76106dac4bded473`) records identity and replays local findings; storage (`86246c49dd6138d265df311fe84cbf96d1e89b93`) reduces observation expansion; ABI (`7bbe761b45bd443ec7ee7495911e6fc3d33094f3`) requires bilateral deployment context. The runners distinguish invalid/blocked/refused cases from actual mismatch/agreement. These campaign admissions are not finish-line theorem hypotheses.
- The differential-testing feature-work note for the differential goal separately reports 320 real comparisons and explicitly unsupported reference-only observations; it does not certify that full goal, gas, deployment or world correspondence. These are historical report claims, not fresh passes in this audit.

External Solidity 0.8.30 control-structures documentation independently requires unchecked arithmetic wrapping and checked overflow panic. Stored solc 0.8.38 observations are reused as prior external-behavior evidence only; this audit does not infer Solidity meaning from the repository compiler/lowering agreeing with its interpreter.


## Finder and skeptic adjudication

The finder challenged paths, declaration names, inhabited-versus-uninhabited wording, missing differential reuse, the distinction between pointer typing and initialization, and storage writes versus heap mutation. Corrections are incorporated. The subsequent skeptic challenged the historical-repair claim, static-call separator, successful-run predicates and prior vacuity findings, and required exact file:decl anchors for reused witnesses; those anchors are now included. Neither review established a new current semantic mismatch. Neither review upgrades source inspection to fresh kernel output or external execution equivalence. Detailed review and validation records are kept outside the code branch.


## Additive draft decoders at the assigned base

These components do not replace the frozen decoder or bind the registered
`lowerLoopsCorrect` goal. A refusal here is an unresolved coverage gap, not
permission to restrict the eventual full-domain obligation. None of the six
other finish-line component declarations changed between the retained audit's
target and the assigned base. The new production/counter/hoisting lemmas do
not change `SemanticAdapter`, `Observe.Admitted`, or `SourceExecution`.

| Declaration | Hypotheses, filters and narrowing history |
|---|---|
| `Decode/FullDomain/Checkedness.lean:admitted`, `finish`, `decode` | `admitted` requires no callee and no return slots; `finish` requires successful table context/local decoding, body spelling and Source inference. Introduced `a9bd968cb26023d1ae323b611662ea044ae57d2e`. `body` refuses `overflow=some ignoring`; checked scope uses plain reading, unchecked scope splits at top-level checked regions. |
| `Checkedness.Mode.arith`, `Mode.bumps`, `norm` (`Mode.compound` removed, H10233) | Scoped mode rejects checked add/sub/mul/pow and increments/decrements; compound div is read with the table of `/`, since the model now wraps a signed `/=` under `unchecked`. Guarded mode rejects wrapping add/sub/mul/pow, ordinary div and unary negation. Other nodes recursively normalize their children. Compound div refusal introduced `3c99bc905595260bd83b604b02de0b96c3173e57`; single unchecked Source block introduced `1eea1daae809d8f802e9db7d14c95966bb5690e7`; checked-region handling `bbc2b837074f0ca18272bd42ad8746a8722fb039`; guarded wrapping refusals `bf2a98e2f68a9ab104bcf16c3eb70e327961df21`. |
| `Checkedness.Mode.read`, `stmt`, `items`, `segments` | Plain mode uses frozen reading. Wrap mode tries frozen reading first, then normalized wrapping reading. Scoped/guarded modes use normalization. Checked regions below an unchecked position are refused; top-level checked segments are read at a checked Source position. Both branch bodies and loop components must spell; break/continue retain loop-context check. Frozen-first acceptance is not a semantic correctness theorem. |
| `Decode/FullDomain/Metadata.lean:retained`, `direct`, `Slots.read`, `finish`, `decode` | Introduction `5472bdc890d4af11548203515eff1a1499f9c87d`; narrowing `47aec996fe3dc5bd07b811d5c3c1664debcb55d5` refuses overloaded retained names and indirect callees. Metadata alias requires recorded source identity and a unique retained name. Direct callee requires all name pairs identical, no self frame, no modifiers, and no constructor with initializers. Caller return slots must be typed locals; callee declaration/frame must decode. Unit, locals, body and Source inference must succeed. `checkedScope` retains unchecked=false and overflow=none. |
| `Metadata.registry`, `lookup_registry`, `spell_alias`, `spell_overloaded` | Base registry precedes contract entries. Metadata lookup lemmas assume base registry has no entry for the alias. Alias equations assume exact contract lookup, retained source declaration and uniqueness; the refusal equation assumes nonuniqueness instead. These select lookup cases, not Solidity execution outcomes. Callee scope/start, declaration membership and local name shadowing are not established by these lemmas. |
| `Production.lean:derive_eq_production_below` and list/stmt/loop projections | Added `0ca01892bb1c996bb3589aa927a472dadd948729`: arbitrary `[FreshNames]`, depth, return slots and syntax; respective syntax measure must be below depth. Equality is of complete lowering computations, including refusal and every incoming flag/state. A larger depth exists for each finite measure; this is not a successful-input semantic exclusion. |

### Additional suspicious filter

| ID / severity / status | Commit and file:decl | Change or premise | Outside source and required behavior | Separating witness / skeptical assessment |
|---|---|---|---|---|
| SF2-S4 — suspicious; additive decoder gap tied to known arithmetic mismatch | `3c99bc905595260bd83b604b02de0b96c3173e57`; `Solidity/Correctness/Lowering/Total/Decode/FullDomain/Checkedness.lean:Mode.compound` | Adds scoped compound division refusal because the model checks `/=` even in an unchecked scope. Frozen-first wrap mode remains distinct and does not uniformly refuse raw unchecked blocks. | Solidity v0.8.30 [control structures](https://github.com/ethereum/solidity/blob/v0.8.30/docs/control-structures.rst), lines 557–566: `/=` wraps on overflow inside unchecked; division by zero still fails. | S5 below returns the signed minimum. Reuses the signed compound-division mismatch already reported by df1, rather than claiming another runtime discovery. The exclusion overlaps the bug, but no proof shows it excludes **exactly** all and only failing inputs. Adoption as a finish-line premise and current external replay are UNVERIFIABLE. **Resolved (H10233):** the elaborator wraps unchecked signed `/=` as `/`, `Mode.compound` is removed, and the fixture replays as agreeing (`scripts/differential/regressions/fuzzer-findings.lean.test.mjs`). |

```solidity
// S5: documentation-based separator; the assignment form matters.
pragma solidity ^0.8.30;
contract SignedDivision {
    function f() external pure returns (int256 x) {
        x = type(int256).min;
        unchecked { x /= -1; }
    }
}
```

The repository's raw scope representation is not itself Solidity syntax: S5
states the external behavior, not an asserted exact decoding of a complete
Solidity source file into a scoped request. Existing
`Solidity/Examples/Lowering/Total/FullDomainCheckedness.lean` anonymous examples at lines 51–56 and 74–76 pin the
operator/refusal equations; those equations do not prove execution agreement.
The metadata narrowing likewise prevents a guessed Source association; no
completed semantic theorem is strengthened by pretending these gaps are absent.

## SemanticAdapter clause formulas

All paths here refer to `Solidity/Correctness/Lowering/Total/SemanticAdapter.lean`.
The following expands the retained field-name inventory; these are universally
quantified obligations on fixed parameters, not extra per-execution assumptions.
V3 was introduced at `e27631077bb2d8576076fedda92b8ece3db7f592`, the annotation
proposal at `6962842abef6d64a12241d933baf7148ddac1aec`.

| V3 field | Exact logical scope |
|---|---|
| v1 / fullDomain / admission | Frozen V1 contract; `FullDomain b` means `∀ r, r.Succeeds → b.reference.entry r`; every request has `i.entry r ↔ r.Succeeds`. |
| sourceExecutions / targetExecutions | Every Source execution is allowed by its legacy source policy; every target program/state is allowed by its legacy target policy. No admitted subset here. |
| sourceResources / targetResources | Every execution and every natural horizon satisfies the respective legacy behaviour's Ready predicate. |
| sourceProjection / targetProjection | At every execution/horizon, forgetting rich observation equals legacy observation of the identical actual result family (Source `e.result`, target constant `p.run`). |
| sourceExhaustion / targetExhaustion | Rich final is `some exhausted` iff the independently supplied Source exhausted predicate holds; on target iff actual `p.run e = error exhausted`. |
| initial | Frozen `Simulation.InitialMatching rel decode`, which still quantifies admitted Source executions; this is not the annotation proposal's all-execution variant. |
| relation | For every source/program pair, `b.relates` iff there exist maps and embedding satisfying rich `SimulatesAt`. |
| bound | Every decoded successful pipeline has positional simulation and coupled refinement; its legacy environment abstraction maps every target state to related Source locals/globals. |

| Annotation ProposedContract field | Exact logical scope |
|---|---|
| v1 / fullDomain / admission | Same frozen V1, `∀ r, r.Succeeds → b.reference.entry r`, and `i.entry r ↔ r.Succeeds` obligations. |
| associationErasure | Every ordinary association iff an associated annotation exists whose erasure is that Source program. |
| productionCoverage | Every successful request has some associated annotation. |
| decoderAssociation | On every successful request, decoder returns s iff some associated annotation erases to s. |
| legacySourceExecutions / legacySourceResources | All legacy Source executions allowed, and all their horizons Ready. |
| sourceExecutions / sourceResources | All executions of every annotation allowed by `spec.ordinary`, and all horizons Ready. |
| targetExecutions / targetResources | All target states allowed and all horizons Ready in `i.target`. |
| legacyExecution | Forgetting actual execution of `Program.ofSource s` is `some (e.result n)` for every s/e/n. |
| legacyPolicy | Observation of the legacy annotation by `spec.ordinary` equals legacy Source observation at each horizon. |
| sourceProjection / targetProjection | Forget rich observations equals ordinary annotation / legacy target observations of the same actual execution families. |
| sourceExhaustion / targetExhaustion | Rich terminal exhausted iff actual annotation refusal / actual target exhausted error, respectively. |
| initial | Every successful request and **every** associated annotation has positional initial matching for **every** Source execution. |
| relation | For each annotation/target, `spec.relates` iff some maps/embedding satisfy annotated `SimulatesAt`. |
| bound | Every associated annotation and actual successful pipeline has positional simulation and coupled refinement with abstraction/local/global coherence for every target state. |

Neither table establishes an inhabitant. `RetainedObligations` still conjoins
frozen V2 with the annotation proposal. A valid obligation ledger is not a
completed ordinary-Solidity correctness proof.


Additional clean delta checks: `CaptureComponents/Function.lean:function_producer`
(`241ac2f69a33a601b80b8d6fb8052ad52870cc5e`, following
`9eaf61be8ccafe3be12f51703bda42296c01f603`) retains the enum-shadowing branch in
its conclusion; it does not exclude it with a semantic admission premise.
Loop-counter and loop-flag additions classify successful producer equations,
not execution validity. Neither the hoisting additions nor these producer laws
supply the missing ordinary-Solidity lowering correctness theorem.

The continuation's finder and subsequent independent skeptic both checked the
new decoder inventories and historical attribution. The skeptic upheld SF2-S4
only as a suspicious additive filter, and required the distinction between
`b.reference.entry` and `i.entry` and precise anonymous-example anchors above.
This review does not certify exhaustive historical provenance where the retained
inventory explicitly says UNVERIFIABLE, nor replace fresh kernel axiom output.
