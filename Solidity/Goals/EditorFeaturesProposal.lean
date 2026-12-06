/-!
Provisional semantics proposal P1; selected design directions, no closed-candidate approval.
Basis SHA256: 78c3006f0f320fe824d8a7806f69232d35843ea60ab5bd4b9e94b7f40a3ad25d.
Retains executable accounting of 0e71c9fc19e8ddff0f5ec1cbeb6b7160735a0e5f.
All 153 identities and exact binary64/signed-zero accounting remain; hashes are not equivalence.
checkAccounting checks supplied records only: twenty samples, ranks 9/18,
strict 300/1000/120000 ms bounds. It proves neither occurrence nor soundness.
Unknown failed-session artifacts remain unknown; missing history is UNVERIFIABLE.
PROPOSED SIGNATURES below are specification obligations, not Lean constants,
axioms, caller parameters or implemented interfaces. Every OPEN item requires
concrete definitions and proofs after separate semantic approval.
Future paths: Solidity/Editor/{Runtime,Contract,Observation}.lean and matching
Solidity/Examples/Editor/{Runtime,Contract,Observation}.lean; none is created here.
Design/review D-R -> D-C -> D-O precedes ALL implementation stages.
D-R resolves source/runtime semantics, D-C predicates/preconditions/progress,
D-O capture and closed-statement bridge; each requires independent review.
After approval: I-R -> I-C -> I-O, each with disjoint module/example ownership,
separately registered, unchanged budgets/gates; no stage grants another's lease.
RUNTIME (OPEN): fixedSource : SourceBundle; fixedRuntime : RuntimeIdentity.
Retained proposed source revision: 23ace465dcbd69c07f4f34f199bbaa5f32fa28c5.
Bundle contains exact production/loader/dependency/observer bytes, entrypoints
and resolution rules. Identity includes Node/ECMAScript engine, compiler/backend,
executable bytes and process birth identities; hashes alone do not interpret code.
State : Type contains heap/stack/continuations, jobs/microtasks, RPC byte buffers,
compiler/solver workers, document/source/dependency snapshots, pending requests,
proof cache and visible evidence. Effect : Type includes explicitly bound host scheduling,
reads/writes, spawn/exit, clocks and UI dispatch with exact bytes and process owners.
extractIR : SourceBundle -> Except ExtractionError IR; initial : Input -> State;
step : State -> Effect -> State -> Prop executes extracted IR under fixedRuntime.
finiteRun : Input -> List Effect -> Prop; infiniteRun : Input -> (Nat -> Effect) -> Prop;
maximal : Run -> Prop; observe : Run -> ObservationStream (finite OR infinite).
OPEN proofs: forward AND backward source/IR refinement for every used construct,
host-effect binding, initialization, step preservation and finite/infinite projection.
CONTRACT (OPEN): fixedRows : List Row; meaning : Row -> ObservationStream -> Prop;
progress : Row -> Input -> ObservationStream -> Prop; conforms : Prop.
All exact IDs/kinds/details from vscode/parity/row-probes/index.cjs remain required:
42 contributions, 123 mechanical, 233 scenarios, 93 capabilities (491 total).
Descriptor 1ddacb717df5751afe6865856f6980904a78be40a1cc95873fbca72ea2ae6dce
is an inventory anchor only. Neither descriptors nor probe verdicts define meaning.
OPEN translations: contributions/defaults/menus/keybindings/languages/grammars;
settings/commands/custom protocols/handlers and payload order; hover/completion/
signature/definition/codeLens/symbols/rename; diagnostics/proof/testing status;
views/rendering/navigation/help/documentation; project/source/dependency ownership;
cache migration/invalidation; lifecycle/cancellation/restart; bounded scheduling,
worker retention/disposal; every scenario's explicit aspects and audit families.
Each retains source/default/rendered/lifecycle/adversarial/performance requirements,
native paired correspondence and both independent original row judgments.
For each row enumerate admissible actions/environment states, required responses,
refusals and progress endpoints; unavailable inputs do not erase obligations.
admissible : Row -> Input -> Prop; refusal : Row -> Input -> ObservationStream -> Prop.
Outcomes must be exhaustive: failure/nontermination are not successful refusals.
conforms quantifies over ALL maximal fixed-source executions, including infinite
ones: silence/starvation cannot satisfy response obligations via publication safety.
Failures, unsupported inputs, cancellation and nontermination remain observable;
no unreviewed fairness, termination, hardware or already-successful-input premise.
Ownership binds URI/incarnation/version/bytes/declaration/span/dependency snapshot,
request/cancellation/backend epochs. Every publication rechecks live ownership.
Edit, close/reopen, dependency change, cancellation and restart retire authority;
identical-byte restoration never restores authority. Imports retain own URI/identity;
bounded workers and stale/display-only distinctions remain required.
OPEN proofs: every row translation, progress/refusal coverage, ownership preservation,
claim separation and full functional refinement. No full normative F is implemented.
OBSERVATION (OPEN): capture : CaptureInput -> IO CaptureResult;
decode : CapturedBytes -> Except CaptureError RecordedEvents;
bind : RecordedEvents -> Except BindingError SourceExecution;
extract : SourceExecution -> Except PrerequisiteFailure AccountingRecord.
External process/transport/clock tracing records actual events, with verified source/event
reconstruction and explicit capture-loss refusal, including compiler/view/backend ownership. It
cannot be replaced by a caller event list. Total decode rejects malformed, missing,
reordered/duplicated/substituted observations. bind checks exact executing bytes,
loader closure, runtime identity and event correspondence to source semantics.
OPEN: concrete tracer/reconstruction definitions, fidelity, binding, noninterference/completeness
and actual-occurrence evidence. Replay/hashes/signatures alone do not prove occurrence;
external observations stay external evidence, never Lean axioms or proof oracles.
extract preserves baseline dispositions, original bytes/membership/provenance,
closure/import hashes, compiler declaration IDs, byte/UTF16 spans and direct flow.
Preparatory callers never imply original equivalence, verifier or EVM execution.
Missing workload/unknown ledger/funding/unsupported address UI, aliases/casts,
undeclared imports, stale links and unsupported transformations remain refusals.
One unrecorded warmup precedes 20 actual operations per each of 153 x eight cells.
Timers: whole run before discovery/startup through completed shutdown/cleanup;
RPC features before invocation through awaited response; verify cache miss before
its timer, request/report overhead excluding Lean proof; view awaited activeView.show
including symbol/definition queries. Diagnostics starts before waiter/send and ends
inside matching URI/version compiled-notification callback, not promise resumption.
Retain separate cold didOpen->documentSymbol, first verify and first view observations.
Exact binary64 subtraction/decoding and raw summaries remain required; injected
backend is transport only, mock VSCode timing is not renderer/native proof timing.
OPEN bridge: extraction fidelity + full functional/prerequisite checks + authentic
full capture + checkAccounting soundness -> FullDP3Acceptance of that actual run.
Future closed candidate is fixed conforms AND ownership AND claim separation AND
existence of an authentic full run satisfying full acceptance; all are concrete
closed definitions, not caller success predicates or arbitrary transition witnesses.
This checkpoint supplies neither that candidate nor its implementation/proofs.
DESIGN DECISIONS: H7311 selects executable IR extraction with verified forward AND
backward source refinement for every used construct. H7313 selects explicit, bound
host-scheduling effects consumed by Runtime, preserving finite/infinite runs, responses,
refusals, starvation and nontermination without fairness premises. H7314 selects external
process/transport/clock tracing with verified source/event reconstruction and capture-loss
refusal. These design directions grant no implementation scope, premises or exclusions.
Review must precede implementation or closed-candidate reliance. Canonical goal/pin
remain read-only and Unstated; original full verification, measurements and final
acceptance remain open. No original queue, constraint or predecessor is discharged.
-/
namespace Solidity.Goals.EditorFeaturesProposal
inductive Feature where
  | hover | completion | signatureHelp | definition | codeLens
  | diagnosticsAfterEdit | counterexampleView | verifyFunction
  deriving DecidableEq, BEq, Repr
def features : List Feature :=
  [.hover, .completion, .signatureHelp, .definition, .codeLens,
   .diagnosticsAfterEdit, .counterexampleView, .verifyFunction]
def p95Limit : Feature → Nat
  | .verifyFunction => 1000
  | _ => 300
inductive Duration where
  | finite (numerator : Int) (denominator : Nat)
  | negativeZero | nan | positiveInfinity | negativeInfinity
  deriving DecidableEq, BEq, Repr
def decodeBinary64 (bits : UInt64) : Duration :=
  let word := bits.toNat
  let negative := decide (2^63 ≤ word)
  let exponent := word / 2^52 % 2048
  let fraction := word % 2^52
  if exponent = 2047 then
    if fraction = 0 then
      if negative then .negativeInfinity else .positiveInfinity
    else .nan
  else
    let mantissa := if exponent = 0 then fraction else 2^52 + fraction
    let numerator : Nat := mantissa * 2^(exponent - 1075)
    let denominator := 2^(if exponent = 0 then 1074 else 1075 - exponent)
    if negative && mantissa == 0 then .negativeZero else
      .finite (if negative then -(numerator : Int) else (numerator : Int)) denominator
def validDuration : Duration → Bool
  | .finite n d => decide (0 ≤ n ∧ 0 < d)
  | .negativeZero => true
  | _ => false
def durationLE : Duration → Duration → Bool
  | .finite a b, .finite c d => decide (a * (d : Int) ≤ c * (b : Int))
  | .negativeZero, .negativeZero => true
  | .negativeZero, .finite c _ => decide (0 ≤ c)
  | .finite a _, .negativeZero => decide (a ≤ 0)
  | _, _ => false
def sameDuration (a b : Duration) : Bool :=
  match a, b with
  | .negativeZero, .negativeZero => true
  | .negativeZero, _ | _, .negativeZero => false
  | _, _ => durationLE a b && durationLE b a
def below (a : Duration) (limit : Nat) : Bool :=
  validDuration a && match a with
    | .finite n d => decide (n < (limit : Int) * (d : Int))
    | .negativeZero => decide (0 < limit)
    | _ => false
structure Samples where
  raw : List Duration
  p50 : Duration
  p95 : Duration
  reportedSamples : Nat
  budgetMs : Nat
  deriving Repr
def samplesFromBinary64 (raw : List UInt64) (p50 p95 : UInt64)
    (reportedSamples budgetMs : Nat) : Samples :=
  ⟨raw.map decodeBinary64, decodeBinary64 p50, decodeBinary64 p95, reportedSamples, budgetMs⟩
def checkSamples (f : Feature) (s : Samples) : Bool :=
  let sorted := s.raw.mergeSort durationLE
  decide (s.raw.length = 20) && decide (s.reportedSamples = s.raw.length) &&
    decide (s.budgetMs = p95Limit f) && s.raw.all validDuration &&
    validDuration s.p50 && validDuration s.p95 &&
    sameDuration s.p50 (sorted[9]?.getD .nan) &&
    sameDuration s.p95 (sorted[18]?.getD .nan) &&
    durationLE s.p50 s.p95 && below s.p95 (p95Limit f)
def corpusRevision : String := "b8cea4f11a575cd9433973d2df2e58e7970da583"
structure OriginalInput where
  revision : String
  key : String
  sha256 : String
  deriving DecidableEq, BEq, Repr
def originalInputs : List OriginalInput := [
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Algorithms/BinarySearch.lean", "27960b0a507c79caf3289d474f85a0d20ff1bda959877b7e1b7bc3eba26b09d7"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Algorithms/Division.lean", "ad464716e44d1ed8db05330a993cb018f25f57ec5c3e4291047d0005ecbce561"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Algorithms/FastExponentiation.lean", "e3275b85c9f8f11d516bc3c901f00c47bc668bf001f6f87573019172ea518a62"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Algorithms/Fibonacci.lean", "4a2b4608e057ebb37e1e9d3d16f16718a84dfd99499202bafc57a31b43f88024"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Algorithms/FindIndex.lean", "4446ffc9356bc839976c75409a7325ea9e4e852f115487e416a20235a265a2d5"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Algorithms/Gcd.lean", "395e7a6189bdce0038b3420eaa328a1d6312d6526f13ed93e7d7e0876e0b782b"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Algorithms/InsertionSort.lean", "034aec928f919e450c8f3b011dbd823f39704496da395ce1e3894c56fad6a512"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Algorithms/LeafKit.lean", "42994f61d91e5ac6fbf8824998af0c89f7b006f27d52a0772eaed59be06e1643"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Algorithms/LinearSearch.lean", "d1e4a46ae40e21675dbeeffca4092713fdb8f73bf147eaad60dd7b3b755b3845"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Algorithms/Maximum.lean", "26e47a80d8c68fbb4ba2ded084d05b02db35c3ef31e3a8d33373f280f1054404"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Algorithms/Reverse.lean", "95842440439abad1b5d49c2f8df325d4ae7e7a6a171b807d34db5e4ed4f6c715"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Algorithms/Sum.lean", "fd68f23f00d9b86a18d8436742c82ccb53630eac3986cb90768b7b9b0cc7a1f6"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Bytes/ByteAt.lean", "78f2640ed6b3b986f900a62eacea3c982f682f7473fe38f0659c6b9505ffd718"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Bytes/Bytes32Cast.lean", "6c2082e13fd7863832a9441b3a29ff907d1f793db369d9311ce56d8b29db0c9b"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Bytes/ConcatLength.lean", "531060a23dab94d28e0078cefd7e630e6a37fb17963fc34e836fbd2a38d88813"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Bytes/EncodePackedLength.lean", "7d40522525b0f6e5c5d2499e84e95a002c59c175a0c037f093a1abe5225169bd"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Bytes/HexDigit.lean", "b1936d43386e5b3756ddbb2bab75a5c7cf3ab42cb1dfcaa8ccd7d764aaeb6c66"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Bytes/SliceCopy.lean", "4d49d0a47b280562cf6cd7785f1509b99dd04ba364970b582b3f73f730daa1c1"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Bytes/StringEquality.lean", "32adf271284872455b0d62a3b2f6957b0bfd2aba4514bfde679cca9378cb55d4"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/DataStructures/BitMap.lean", "d3feab9e6f1e006d93b250e9f89e8405d2a0e031e530c8e1f27af59062e3d405"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/DataStructures/EnumerableSet.lean", "893cd963ced2327332a7174c1f7680f9f21d25d744e37ad66165cadbd87e3a2a"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/DataStructures/LinkedList.lean", "94a8937e3b2baf3f6085f6e19a366eebb066ac9ce75bac4ec794fb5e445c7ccb"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/DataStructures/Queue.lean", "c200a74ee2b5fd8687dc1d5a559dbf10a00454d6e58576f64ea4e315f4952903"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/DataStructures/RingBuffer.lean", "8228d6dffc6c87eed240785d6519c51eee034c23d09aec03f31dcfad6e44409c"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/DataStructures/Stack.lean", "377a09ba452a58fda80978537f78a81ca420112eeaa0d06c5b929e4611648e14"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Defi/ConstantProduct.lean", "d1ce2fbccc9551997f7b33e0c156ab5cf66903543ee17e78c30e160b66825e82"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Defi/ERC4626.lean", "96f837e18ef5ddf691000c990a370b84f433165ff3f0864d87faa76516ae8bea"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Defi/Escrow.lean", "3e91de9eea63497a10433d0f25a24d2eba75ecf2d5fb19c4e4bb890bbdeb7c8a"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Defi/FixedRateVault.lean", "9dfba77dfa4039ed44b7a5bd5a1e533825e4f3eeda04a422318b216cf7fb2682"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Defi/PaymentSplitter.lean", "2cb1d77efd2b24e552ec73ff85146c8c5a030d3fdf6245e6b48dd92a356c2f9e"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Defi/RefundEscrow.lean", "cfd77ee57348e41f8eb85bf5718f367fa05a1eb7a3b33e6d109b658896bf6c37"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Defi/StakingPool.lean", "dcae8f76a14e0014fec63451638f7b5610338bd7b1a7aa50fe940090bbf39bd0"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Defi/StakingRewards.lean", "14f88358d4d0ddaf16aa9cb04e492d45ddca531cbceba911fb24acd6066be7c3"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Defi/UniswapV2Library.lean", "033be7dec6ef5168713843d513407fc80d39bd4b489e6722e4dbc2feaf1acf1f"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Defi/VestingWallet.lean", "ae8511e8ee0e820a5353f0d7d31266199f8b7971763c1a063c52007c7c6702e7"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Defi/WrappedEther.lean", "7e70a4a2f5fd0dae8eee4acdd92f0262737c948f6c159dd8b2fd601497c35593"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/FixedPoint/BondingCurve.lean", "358b52c5f3d8f918c4565f7f09f914a6e5eca127b65e7ae93a1b64c6b07247df"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/FixedPoint/FeeSplit.lean", "3aa04625c4993855df90f36cb9ae58165898f72a481f97cdde9459d34d732680"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/FixedPoint/LinearInterest.lean", "0eef116d948196c87dae89902869891dab4f4aef1e63ee003dbbea98948fe642"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/FixedPoint/RayMath.lean", "bf549bee80a232537a34ee9154ec78fbdebab5ad0e1c4003ffeb9f605a6b4656"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/FixedPoint/Vesting.lean", "981ffe72ed13f46b51a2a8e1fcb36f73edd9094ab9b11fb164a34a4f777906a3"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/FixedPoint/WadMath.lean", "2d2f6ae3759312de770a817d15ad056d2c8e9e717c35416e5efad58652005f23"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Governance/AccessControl.lean", "2393387ecb2de354f7856b383b42c793f671158f2fbc7a64ca5098152186823c"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Governance/DutchAuction.lean", "0451386c4473dda11bfcb94bde3aeea25163321f61e33a6576df02bd6b570d2d"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Governance/EnglishAuction.lean", "05cc06a9a7cf9e3c793c439e12ca03d95d6428108fb29c96dcfb634c734427a8"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Governance/GovernorCounting.lean", "4beb5f1dd0f0f8e48e73d5317b3132dd8e4eed8a1596c4d2dea58d2242d29dbe"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Governance/Multisig.lean", "64728da94ce6b92c186e2a0a46b223c9d2a1b1c4bd09dafa2df07842eaaaf0a4"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Governance/Ownable.lean", "2f4e2e735560dcbef67b961ae5812cb926d18fa60061dd585827d1ec1498c478"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Governance/Ownable2Step.lean", "d2fa3e0e45142ae71b90b2743d963d41c0a134a78873c0b72d25376676907ec4"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Governance/Pausable.lean", "19f230227f9f90c05bcca06a6dfe8eea137f055e3fd788188ae468e949304566"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Governance/Timelock.lean", "49a18417f6b3c3f576e5a686b7529f140227e5bb9ea44f4dbf0be170065c3404"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Governance/Voting.lean", "23fd265ab067d1bdc99aee5a634259723a126691d13fd8a3360e2640033a1387"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Inheritance/AbstractHook.lean", "49585e31db7b9f8bc22830bfb9999e5cb111af388d4ae1751ed0433e7354d10d"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Inheritance/ConstructorArgs.lean", "d753d82847a219a4da51ae5d777b74324b0aa6e180898f1716aca9909e6849b0"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Inheritance/ConstructorOrder.lean", "f42f669056c98752fdca25742626ed18df16206b5dba9ae2beee043722b33928"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Inheritance/ExplicitBase.lean", "b861d6bf31deaa3a99929cc8249f451a04ad053d74f07363514e4b00ba9a1b79"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Inheritance/ModifierOrder.lean", "0c1e87159e732c48f2950fbdc284838aa67d1074ca1091a684fa2ab0a47121cb"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Inheritance/ModifierOverride.lean", "6c1fe7ceb4f574ca0d4c502ce294bb3d7394173c85dd7ebab652c1adf2280416"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Inheritance/ModifierStacking.lean", "147cb6552e6954da2bbd5fe59280c7138fb9a31e1e8eace543f9a9f2ff6a1d24"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Inheritance/SuperInConstructor.lean", "ca7e8880e9a50b5e98224dc7a19e37ba2270bb388e7a5c242f3d7ed83633d66c"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Inheritance/UsingFor.lean", "923eed31bdeb670579cc1468795eefd182fbbf6c923fe56136984c8c27150131"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MathLib/Average.lean", "b719c5b7432f2ca2e301a889f70ce13696b07c0e6e8420d617a8e6b3db2e2b06"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MathLib/CeilDiv.lean", "695ee2e24e3d7630c71b28173aaf77c496be4f86ea0a83d5a34d72140ccab18d"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MathLib/Log2.lean", "9da3d73c23f456bba8a4ea4450c3c756b9d4886d157c1da1e726e2241a356bcc"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MathLib/MinMax.lean", "3723571b42210f7bfdee5b095dbf80afc310a4e89337b38282166006cac0c608"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MathLib/MulDiv64.lean", "d70dca47db836bdcc0b56c08794825c0a0eebe413d9a2ba4abad6ee6010c4154"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MathLib/Saturating.lean", "4b6995cb90842f61c0751a2ba89752796f0ec24839cb12a8fe7790cff64ad439"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MathLib/SignedAbs.lean", "1173e57cdf6ddc42ba5d971c9c4da7f830a51b885f5be1d90198554fa602fdeb"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MathLib/Sqrt.lean", "1e9d7de02a3d5b9901188e6d963004eb9eb5e63b2517dac5277681fe55839ea3"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MemoryAlgorithms/ArrayEquals.lean", "5addd0a022665ea7edabe5fd04eb3c263ce061170575b72edc5634d91183d5f7"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MemoryAlgorithms/BubbleSort.lean", "24fd2d77ba9373eba568748b62cf1e41e7b56d78730fbb16f4a331c528f14f4d"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MemoryAlgorithms/CountOccurrences.lean", "ef39cc98565a027bf3d6e061b68323ff8c8d4ff4a2315024304a953120b4bd28"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MemoryAlgorithms/Dedupe.lean", "0252dc8e83ed0c51fa240b0faa3ae6b1ad71eba31e520eb666afa4b1a72a64cd"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MemoryAlgorithms/IsSorted.lean", "8bd459426014d16701837f755f0e30d32bf602d382ed5bf2414b7e3ae63c1033"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MemoryAlgorithms/PairSum.lean", "9469a66c1fe1dc9dc37a6c02aa07ea8c4e94072eea213251946eac9ecc680e94"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MemoryAlgorithms/PrefixSums.lean", "74601c7c503757d1ba546116ffdb67014411a0c627a99d17c354d3c92a15beb5"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/MemoryAlgorithms/Rotate.lean", "14a23cf56ed2f29b490fe9197d6babe326908b0a3029a118985e59faad59ec7e"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Patterns/CircuitBreaker.lean", "2399e09d988ecf769e806d52b0e941b74226f4329eabd1fe3da3b85822d840ea"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Patterns/CommitReveal.lean", "489d00a6423cd86569d760c4b9070a53fc983b93e63659017156ae741dad6aa4"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Patterns/Mutex.lean", "f9182aa04ae192329ad1c09d6ac58ab468701125650e69e4fce3b810fe23c918"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Patterns/RateLimiter.lean", "094d586afcf88ff4d71f0bdc70f350cccb2694927f5d3be884ada6a07eb1f4d7"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Patterns/StateMachine.lean", "2a9741e502ccf32b6f5b682d5d2d8e13bd925886a597598234c8d98c3c059908"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Patterns/TwoStepOwnership.lean", "d340ab400f6d3c85ebb0fec3446d8fdc2c943fc36ccd8a2312dfeee00a8bd9ad"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Patterns/Withdrawal.lean", "4562dc59d12ae86177fe5b77e69872206b2f52c2c36fd9bf9af79ab9c1aa71ce"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Coin.lean", "48bc816c31d78106f666456e2c5d2d2fa2411852169bb5aeab0ce09707627daf"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Counter.lean", "e9d53bb1533dcec3468b23f417b66cf0e0cae8100d72accfaecd30301b98684b"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/ERC20.lean", "d5c27797cee4fd327475e45e7890af94a566a9b849c6f237f3900ed62741c808"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/EtherWallet.lean", "21e73b5a3c7f10301c69ae62eb43e97f15a640f944efc62a7aa0771afd28a803"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Mapping.lean", "412d45a9e2d9eb724c1a253dbe48e38d049944bdd66fb00f6056845855d036cc"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Purchase.lean", "f26224ef9c98cc11f3766c28d4985c7acb2e2c9123a4eb79c97985e53604ef3b"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SimpleStorage.lean", "394d7039960b8583d42272156b95975897d48d561d99a204e9202293289578a5"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Syntax.lean", "82a536b03567dedd51759eee43c8d31031dc6fee23de3882f7c303a3beb9b80c"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolcVerify/CaseAnalysisSimple.lean", "5c739f81683d06fb517cb0a4aebe29d682888219307cff08d301498dbd0809b9"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolcVerify/DoWhile.lean", "c59d96a8cca3ee5c1f3285751e6351d3686f8b82f5eeb19bfd8cc9bff6760da0"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolcVerify/LoopInvar.lean", "c90e646ece3b04b8ba194262e9044bdf68a08ba3c5013da108062678242c7af8"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolcVerify/OldExpr.lean", "ef81ddc18d8af28e201ea1347e6d7dd36e23e9a71051afbda74a06c0f136cf00"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolcVerify/OverflowSpec.lean", "ea3c80aa148587eeb588b721fe6c8204faafc2bedd46cb5b19d83482dd209566"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolcVerify/Simple.lean", "bba2eab4d04320eab93c53ffc351baee4a4b54abfc9bf64854c35995ffd1b7bf"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolcVerify/Storage.lean", "b4eaf01e334367a4fdd03b6bfbc5e0e09009f75e7d552e49dfac0546ea995657"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolcVerify/StructMapping.lean", "3f573f73d2d26dd8632414897e697bcb3ccb189183a8dac9c71701f4bb0dae86"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyBench/AccessRestriction.lean", "498c2f1fbcc33fff4e4397edefa81bc02366b8b42e5426498f68a6910728c60f"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyBench/Fund.lean", "cf4434adcbe66d39cf428e37dd1f61f7d56934859932a14966d240e9c457a3f8"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyBench/SendContract.lean", "165eb0c39c7cfae34f2f01745251c759297993f3d46e8abc88fdfc9db94b709d"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyBench/SendingEther.lean", "c975cc91bbc26efcd76752967c637de27e8051848ce796ce735b24f663d39caf"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyBench/SimpleAuction.lean", "946a40e7e82cef8d13872edaa46ce030c58461ea09e8df6433141c7b0c60585b"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyBench/Todos.lean", "b933ed26306745a7f2dc73677f11346d8b26f37a82fdf03277a42cdfe3ac5b69"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyBench/WithdrawalContract.lean", "29b8d15ce0257c11a693ac2ae2ca20d9cef28e4789295ff75988b942e9ac6229"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyData/ArrayRemoveByShifting.lean", "ee27bb2a7456855ab177252205c328690e49cca65a9c8eec72730a62bcd64a0f"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyData/ArrayRemoveByShiftingOpen.lean", "c0c2474d209d07c080b523c4aca2f58d2eb8efe3579884964d7daf2d066da64e"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyData/ArrayReplaceFromEnd.lean", "2cf8c10d4b64cb6013bba50c8af847c4b3c976076a0787391b0911f789979d23"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyData/Enum.lean", "49a15ebb95b7e0a37420ddb74170b875676e4d59b287d76b2314e012b73501fd"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyData/IterableMapping.lean", "4609bd311daf015a0eea251afa1b43b45c5df5dc628c3601446c198914731c1a"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyData/NestedMapping.lean", "3d873be9557edfb570054655ddff7354a32574edb374687d25d544c1636e2d6c"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyGames/EtherGame.lean", "f80810089460bd7f9a6f88398615ac82839c6adf86dbbec2b5bf680278e5e221"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyGames/EtherStore.lean", "2e5c5755eadd73aa3260e5eba8bf65f4c67516a0e642be2cb70beb5798688cdd"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyGames/KingOfEther.lean", "81b2344dc69b476fe82a9bd6bf6b72e7d218e4bfd76a33ce39c8b4cdb02a34e4"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyGames/SendEther.lean", "b9984f399572da023a35041ef0b9de9d44b0c769a3f1fd9f5dcdd347fd9b142f"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyMisc/Account.lean", "7f593019d13419187aee7ec3a1eb2ef33536bd7a6eba8dbe501aa949343890cc"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyMisc/DocsBallot.lean", "5817eefcc60b296fd5a126369423edef2ea14e4f31481f169c17d13c2cdee0ad"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyMisc/FunctionModifier.lean", "23991cd70b6e9564de98946ba4a54fc2e7211531ccb7503b30568c741570d307"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyMisc/TimeLock.lean", "85f8b29902f7204994a6b7cbaf19511f00c169a177cc840e0744b6d12c332cab"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyMisc/WETH9.lean", "b1e89aade2fa542ea4db552216f3f147b511241d2f900bf1234e1b8e59e257a7"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyOz/OZCounters.lean", "0eb3b82dd6f97d984d40e7bfca1e9dbe51158cf27d7b5d04503b03e88982b95c"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyOz/OZMath.lean", "ee46223de02c6a065fefb3f8d41e9dcb8300f344f8b43229fc9ddd28498bb450"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyOz/OZNonces.lean", "f40431baffc7dd4597a42818d7c34f39211cb08a4a4b254cc33ec29a3dc05a28"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyOz/OZOwnable2Step.lean", "669d15387ca0147b885f69064cd5e18c09bf7d3c4d21a0d15daf42550605423d"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyOz/OZPausable.lean", "0a565792e7d1e3ccf7a18bf0a4ed001da823e361db1fb859b1582bc6a422868c"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyOz/OZReentrancyGuard.lean", "32ccc7b14b00de9752482b16cc6afdabef329dbb7497f1d09a7c3c18243675f1"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/SolkeyOz/SolmateOwned.lean", "f1ef3ab0aa07259964cfe7c41b2240710c72cd08d12f0b632eb349fb1ffcc133"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Swc/HashForEther.lean", "54fc09be5457d9ac3176ded628bf01656e11b084948784aa9a758c7101884543"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Swc/HashForEtherFixed.lean", "ebb4a8225280a5eade06dd80c772dc5af446a2c4ef81f763ec9fdf3090e57117"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Swc/IntegerOverflowMinimal.lean", "c47ca5aabd5d87ed6f0e76c20b40f549796e034805f6afca2ef3e29b8ef1098f"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Swc/IntegerOverflowMinimalFixed.lean", "ee8d1211800029050ed2bc03a6df5b3ef5cd349b8121692cb60fa2b43c00eeba"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Swc/MultiOwnedFixed.lean", "a4d51ebabb4d5be0ab8614905c8298a3971c48001636c4e8ca6e5b8bd89a407c"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Swc/MultiOwnedVulnerable.lean", "67010fbb98ae031ab03f972895b356bcea99ffc8a2a139d56dafe9a660cdae4e"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Swc/WalletOk.lean", "f41122e84c1d2c2d1de2eb477e902435df1f1b6e1f7569d9ab164a84a0b8a3de"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Swc/WalletRefundNoSub.lean", "464452b286b205c56d3673c011608980a49bdfad6f5504c8ff5b2015d55c1f38"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/TokenExtensions/AllowanceDelta.lean", "e9275d380a8b738e09e0aee01deed70821e703b194c572ef76dbc2fefe5c68db"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/TokenExtensions/Burnable.lean", "5728092b02cef2fde84010f4c4e7bfe0e3c1afd31385f5c3eff7f7fd5a14f50c"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/TokenExtensions/CappedSupply.lean", "161b70a1beb706cd1ee1cd4124b5b37e90e1acf2b76d3b3e92c35a59c49f4153"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/TokenExtensions/FeeOnTransfer.lean", "8d6d57e2a54972b31e129d3ea77e88383fdc75933fe005a4ed84c3e6aaa112a9"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/TokenExtensions/RoleMint.lean", "047fa0d951995284f7541105609702ad78501266a571ab55a4ef671d9850a17a"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/TokenExtensions/VestingWallet.lean", "f6891196e868ce1797420d5a14f52de008b3994bb9b7b7ae86ccb27b25b09c07"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Tokens/ERC1155.lean", "ee7ffb7fe2b6f8f8c66e3715191dd797879434d9dc5a6497e20b797327999ca7"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Tokens/ERC1155Supply.lean", "81f1fe078841e9ac9fb43efae594784b1f5719eb9f0704f97421817efd4e78e6"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Tokens/ERC20.lean", "6c86bf1d2c625ab86d9b8b6a120586c6eaac01a400ca7a4083652cf74e58a205"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Tokens/ERC20Burnable.lean", "4848d34dc3684c0cfba6e23d45fa3f418a297ed93fc6a428ef94e75b7083ca68"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Tokens/ERC20Capped.lean", "0525f7a7c19f2d9d73eb6cdba7a16d42f270a63080a4abcc021ee7a51034ba81"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Tokens/ERC20Pausable.lean", "4566a91e5ff88700b9892897e584e0475e35ea292781a69399b6bd845a6c1af1"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Tokens/ERC721.lean", "6f3f078f790e92ddca492da9bd421a51178c99bee10cdae5bf326ae92637148a"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Tokens/ERC721Burnable.lean", "55b79b1bf6c914ceb68b4c4d33f29a2c4141313aa30ec08ce7ddace6c0d8b62b"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Tokens/HardhatToken.lean", "4a8f352ca28d7030f5b4adf07054e99f37b022b670d7889480e6c13617c69870"⟩,
  ⟨corpusRevision, "Solidity/Examples/Benchmark/Tokens/SolmateERC20.lean", "81a9e52c9046d5bc944df02486d182984f4769b456e5e25302a1eb9725078bae"⟩
]
abbrev Cell := OriginalInput × Feature
def cells : List Cell :=
  List.flatMap (fun i => List.map (fun f => (i, f)) features) originalInputs
structure AccountingRecord where
  rows : List (Cell × Samples)
  elapsed : Duration
def checkAccounting (r : AccountingRecord) : Bool :=
  decide (r.rows.map Prod.fst = cells) &&
    r.rows.all (fun row => checkSamples row.1.2 row.2) &&
    below r.elapsed 120000
/-- Provisional structural key, not production execution semantics. -/
structure Owner where
  uri : String
  incarnation : Nat
  version : Nat
  bytes : String
  declaration : Nat
  span : Nat
  dependencies : List (String × Nat × String)
  request : Nat
  cancellation : Nat
  backend : Nat
  deriving DecidableEq, BEq, Repr
/-- Structural lifecycle state; epochs cannot be restored by identical bytes. -/
structure OwnershipState where
  owner : Owner
  live : Bool
inductive Invalidation where
  | edit (bytes : String) | close | reopen | dependency (snapshot : List (String × Nat × String))
  | cancel | restart
  deriving Repr
/-- Deterministic provisional invalidation; does not execute editor source. -/
def invalidate (s : OwnershipState) : Invalidation -> OwnershipState
  | .edit bytes => { s with owner := { s.owner with version := s.owner.version + 1, bytes := bytes } }
  | .close => { s with live := false }
  | .reopen => { s with live := true, owner := { s.owner with incarnation := s.owner.incarnation + 1 } }
  | .dependency ds => { s with owner := { s.owner with dependencies := ds, request := s.owner.request + 1 } }
  | .cancel => { s with owner := { s.owner with cancellation := s.owner.cancellation + 1 } }
  | .restart => { s with owner := { s.owner with backend := s.owner.backend + 1 } }
/-- Freshness only; payload correctness and response progress remain OPEN. -/
def ownerMatches (s : OwnershipState) (response : Owner) : Bool := s.live && s.owner == response
/-- Supplied channel labels are forgeable; recorded does not prove occurrence. -/
inductive CaptureChannel where
  | recorded | injected
  deriving DecidableEq, BEq, Repr
structure CaptureShape where
  sourceBytes : String
  runtimeBytes : String
  processBirth : Nat
  eventIndex : Nat
  clockBits : Nat
  payload : String
  owner : Owner
  channel : CaptureChannel
  deriving DecidableEq, BEq, Repr
/-- Supplied-reference correspondence only, NOT authenticity. Identical fabricated
records can pass; actual capture/bind remain OPEN. -/
def captureShapeMatches (reference supplied : CaptureShape) : Bool :=
  reference.channel == .recorded && supplied == reference
/-! SUPPLIED-RECORD LAYER (this step; provisional, unapproved, binds no goal). It adds a
closed statement over supplied records only, reusing `invalidate`/`ownerMatches` above.
It is NOT the future candidate of the header: `conforms`, source/IR refinement and
authentic capture (D-R, D-C, D-O; H7311, H7313, H7314) stay OPEN and are not replaced. -/
/-- Supplied editor event of one document session; `published` is a response shown as
current with its reported request-to-response duration. -/
inductive Event where
  | change (i : Invalidation)
  | requested (id : Nat) (f : Feature)
  | published (id : Nat) (f : Feature) (o : Owner) (elapsed : Duration)
/-- Ownership, next fresh request id, and requests still owed a response. -/
structure SessionState where
  ownership : OwnershipState
  nextId : Nat := 0
  pending : List (Nat × Feature) := []
/-- Lifecycle rule. Reopen needs a closed document, every other change a live one; every
change retires all pending requests. Request ids are never reused. A publication must
answer a pending request of the same feature under exactly the live owner. -/
def sessionStep (s : SessionState) : Event → Option SessionState
  | .change i =>
      let ok := match i with
        | .reopen => !s.ownership.live
        | _ => s.ownership.live
      if ok then some { s with ownership := invalidate s.ownership i, pending := [] } else none
  | .requested id f => if s.ownership.live && decide (s.nextId ≤ id) then
      some { s with nextId := id + 1, pending := (id, f) :: s.pending } else none
  | .published id f o _ => if ownerMatches s.ownership o && s.pending.contains (id, f) then
      some { s with pending := s.pending.filter (·.1 != id) } else none
/-- A trace from a live `initial` owner is admitted when every event is and it ends closed. -/
def lifecycleOk (initial : Owner) (trace : List Event) : Bool :=
  (trace.foldlM sessionStep { ownership := ⟨initial, true⟩ }).any (!·.ownership.live)
/-- Owner and duration of the publications of one feature, in trace order. -/
def publications (trace : List Event) (f : Feature) : List (Owner × Duration) :=
  trace.filterMap fun
    | .published _ g o d => if g = f then some (o, d) else none
    | _ => none
/-- What a session's record is offered as; only `originalExecution` counts. The label is
supplied and forgeable, like `CaptureChannel`. -/
inductive Claim where
  | originalExecution | preparation | transport | injected
  deriving DecidableEq, BEq, Repr
/-- Lowercase hexadecimal SHA256 text. -/
def isSha256 (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || decide ('a' ≤ c ∧ c ≤ 'f')
/-- Supplied workload identity of one original input: document URI, SHA256 of its bytes,
and its dependency snapshot. Nothing recomputes a hash; no expected hash is pinned. -/
structure Identity where
  input : OriginalInput
  uri : String
  workloadSha256 : String
  closure : List (String × Nat × String)
/-- Well-formed hashes and a duplicate-free dependency snapshot. -/
def checkIdentity (i : Identity) : Bool :=
  isSha256 i.workloadSha256 && i.closure.all (isSha256 ·.2.2) &&
    (i.closure.map (·.1)).eraseDups.length == i.closure.length
/-- Supplied record of the session measured for one original input. -/
structure Session where
  identity : Identity
  claim : Claim
  initial : Owner
  trace : List Event
/-- The session claims original execution, has a checked identity, starts on the
identified URI, bytes and snapshot, and obeys the lifecycle rule. Each feature has
exactly 21 publications (one unrecorded warmup, then the twenty raw samples of this
input's accounting `rows`), all under the identified snapshot; the 21
diagnostics-after-edit publications are under pairwise different versions. -/
def checkSession (s : Session) (rows : List (Cell × Samples)) : Bool :=
  s.claim == .originalExecution && checkIdentity s.identity &&
    s.initial.uri == s.identity.uri && s.initial.bytes == s.identity.workloadSha256 &&
    s.initial.dependencies == s.identity.closure && lifecycleOk s.initial s.trace &&
    features.all fun f =>
      let p := publications s.trace f
      decide (p.length = 21) && p.all (·.1.dependencies == s.identity.closure) &&
        (f != .diagnosticsAfterEdit || (p.map (·.1.version)).eraseDups.length == 21) &&
        rows.any fun r => r.1 == (s.identity.input, f) && r.2.raw == (p.map (·.2)).drop 1
/-- Supplied record of one whole run; nothing else is consulted. -/
structure RunEvidence where
  accounting : AccountingRecord
  sessions : List Session
/-- Supplied-record acceptance: `checkAccounting`; no raw sample exceeds the whole-run
time; one session per original input in table order, with pairwise different URIs; each
session checked against its own eight accounting rows. -/
def accepts (e : RunEvidence) : Bool :=
  checkAccounting e.accounting &&
    e.accounting.rows.all (fun r => r.2.raw.all (durationLE · e.accounting.elapsed)) &&
    e.sessions.map (·.identity.input) == originalInputs &&
    (e.sessions.map (·.identity.uri)).eraseDups.length == e.sessions.length &&
    e.sessions.zipIdx.all fun (s, i) =>
      checkSession s ((e.accounting.rows.drop (8 * i)).take 8)
/-- The record slot. It is EMPTY: this proposal captures and claims no run. -/
def capturedRun : Option RunEvidence := none
/-- CLOSED STATEMENT of the supplied-record layer: the slot holds a record and it is
accepted. With the empty slot it is FALSE (see the controls). `∃ e, accepts e = true` is
not used: synthetic data proves it. Unresolved: (1) nothing here shows the slot content
came from the production compiler/LSP/view and clock; under H7314 that needs external
tracing with verified reconstruction, and until then only convention stops a synthetic
slot; (2) `conforms` and response content are absent; (3) expected workload hashes are
not pinned; (4) one document per session; (5) the diagnostics-after-edit trace rule;
(6) cold and first timings are not constrained. -/
def proposedEditorFeatures : Prop :=
  ∃ e, capturedRun = some e ∧ accepts e = true
end Solidity.Goals.EditorFeaturesProposal
