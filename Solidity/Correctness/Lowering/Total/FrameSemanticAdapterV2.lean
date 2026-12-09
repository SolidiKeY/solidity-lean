import Solidity.Correctness.Lowering.Total.ObservationRefinement
import Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites
import Solidity.Semantics.FrameExecution.Assignment
import Solidity.Semantics.RunFrame
import Solidity.Correctness.Lowering.Sim.CoverageControl
import Solidity.Correctness.Lowering.Sim.CoverageBranch
import Solidity.Correctness.Lowering.Sim.Expr.Operand

/-!
Proposed Source observation obligations for the additive frame adapter.
The selected Prefix channel is coarse and silent; complete ordered events still
belong to raw state/result matching. These declarations install no specification
instance, target evaluator, association, refinement certificate or goal binding.
Every frozen adapter declaration remains unchanged.
-/
namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.Proposal
open Solidity.Roadmap

abbrev sourceRich := SemanticAdapter.DraftV3.annotatedSource
abbrev sourceOrdinary := SemanticAdapter.DraftV3.annotatedOrdinary

def liftTerminal : Roadmap.Outcome ⊕ Unit → SemanticAdapter.DraftV3.Outcome
  | .inl out => .completed out
  | .inr _ => .exhausted

def referencePrefix (a : LoopExhaustionReference.Program)
    (e : SourceExecution a.erase) (n : Nat) :
    Prefix Event SemanticAdapter.DraftV3.Outcome :=
  let observed := LoopExhaustionReference.observe a e n
  ⟨observed.events, observed.final.map liftTerminal⟩

theorem sourceRich_reference (a : LoopExhaustionReference.Program)
    (e : SourceExecution a.erase) (n : Nat) :
    (sourceRich a).observe e n (LoopExhaustionReference.execute a e) =
      referencePrefix a e n := rfl

theorem sourceOrdinary_reference (a : LoopExhaustionReference.Program)
    (e : SourceExecution a.erase) (n : Nat) :
    (sourceOrdinary a).observe e n (LoopExhaustionReference.execute a e) =
      SemanticAdapter.DraftV3.forget (referencePrefix a e n) := rfl

/-- Conclusions owed for an independently fixed specification; no execution premise. -/
structure SourceCompatibility (spec : AnnotationInputProposal.Specification) : Prop where
  rich : ∀ a e n, (spec.source a).observe e n (LoopExhaustionReference.execute a e) =
    referencePrefix a e n
  ordinary : ∀ a e n, (spec.ordinary a).observe e n (LoopExhaustionReference.execute a e) =
    SemanticAdapter.DraftV3.forget (referencePrefix a e n)
  allowed : ∀ a e, (spec.ordinary a).allowed e
  ready : ∀ a e n, (spec.ordinary a).behaviour.Ready e n

variable {spec : AnnotationInputProposal.Specification}

theorem compatibility_projection (h : SourceCompatibility spec)
    (a : LoopExhaustionReference.Program) (e : SourceExecution a.erase) (n : Nat) :
    SemanticAdapter.DraftV3.forget
      ((spec.source a).observe e n (LoopExhaustionReference.execute a e)) =
      (spec.ordinary a).observe e n (LoopExhaustionReference.execute a e) := by
  rw [h.rich, h.ordinary]

theorem compatibility_exhaustion (h : SourceCompatibility spec)
    (a : LoopExhaustionReference.Program) (e : SourceExecution a.erase) (n : Nat) :
    ((spec.source a).observe e n (LoopExhaustionReference.execute a e)).final = some .exhausted ↔
      LoopExhaustionReference.Exhausted (LoopExhaustionReference.execute a e n) := by
  rw [h.rich, ← sourceRich_reference]
  exact SemanticAdapter.DraftV3.annotatedSource_exhausted a e n

theorem compatibility_silentLegacyComparison (h : SourceCompatibility spec)
    (s : SourceProgram) (e : SourceExecution s) (n : Nat) :
    (spec.ordinary (LoopExhaustionReference.Program.ofSource s)).observe e n
      (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource s) e) =
      (Observe.source s).observe e n e.result := by
  rw [h.ordinary, ← sourceOrdinary_reference]
  exact SemanticAdapter.DraftV3.annotatedOrdinary_ofSource s e n

/-- Prefix silence is a projection; full Source event histories remain in raw snapshots. -/
theorem compatibility_silent (h : SourceCompatibility spec)
    (a : LoopExhaustionReference.Program) (e : SourceExecution a.erase) (n : Nat) :
    ((spec.source a).observe e n (LoopExhaustionReference.execute a e)).events = [] := by
  rw [h.rich]
  rfl

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.Proposal

/-! Retained Source snapshot data. No target receipt, execution or coupling is installed. -/
namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.Proposal.Snapshot

inductive SnapshotStop (E : Source.Env) where
  | source (halt : Source.Halt)
  | intrinsic (halt : THalt)
  | refused (state : LoopExhaustionReference.RefusalState E)

abbrev AnnotatedSnapshot (E : Source.Env) (S T : Source.RCtx) :=
  Except (SnapshotStop E) (Source.Out E.layout S T) × Source.EMState E []

def sourceSnapshot {E : Source.Env} {S T : Source.RCtx}
    (r : LoopExhaustionReference.Result E S T) : AnnotatedSnapshot E S T :=
  let observed := LoopExhaustionReference.snapshot r
  (match observed.1 with
   | .ok out => .ok out
   | .error (.inl halt) => .error (.source halt)
   | .error (.inr refusal) => .error (.refused refusal), observed.2)

abbrev OrdinarySnapshot (E : Source.Env) (S T : Source.RCtx) :=
  Except (Source.Halt ⊕ THalt) (Source.Out E.layout S T) × Source.EMState E []

def nonrefusalView {E : Source.Env} {S T : Source.RCtx}
    (o : AnnotatedSnapshot E S T) : Option (OrdinarySnapshot E S T) :=
  match o.1 with
  | .ok out => some (.ok out, o.2)
  | .error (.source halt) => some (.error (.inl halt), o.2)
  | .error (.intrinsic halt) => some (.error (.inr halt), o.2)
  | .error (.refused _) => none

theorem sourceSnapshot_state {E : Source.Env} {S T : Source.RCtx}
    (r : LoopExhaustionReference.Result E S T) : (sourceSnapshot r).2 = r.2 := rfl

theorem sourceSnapshot_events {E : Source.Env} {S T : Source.RCtx}
    (r : LoopExhaustionReference.Result E S T) :
    (sourceSnapshot r).2.2.events = r.2.2.events := rfl

theorem sourceSnapshot_eq_iff {E : Source.Env} {S T : Source.RCtx}
    (r s : LoopExhaustionReference.Result E S T) :
    sourceSnapshot r = sourceSnapshot s ↔
      LoopExhaustionReference.snapshot r = LoopExhaustionReference.snapshot s := by
  unfold sourceSnapshot
  rcases LoopExhaustionReference.snapshot r with ⟨rx, rs⟩
  rcases LoopExhaustionReference.snapshot s with ⟨sx, ss⟩
  rcases rx with (rh | rq) | ro <;> rcases sx with (sh | sq) | so <;> simp

theorem sourceSnapshot_not_intrinsic {E : Source.Env} {S T : Source.RCtx}
    (r : LoopExhaustionReference.Result E S T) (halt : THalt) :
    (sourceSnapshot r).1 ≠ .error (.intrinsic halt) := by
  unfold sourceSnapshot
  rcases LoopExhaustionReference.snapshot r with ⟨rx, rs⟩
  rcases rx with (h | q) | o <;> simp

theorem nonrefusalView_state {E : Source.Env} {S T : Source.RCtx}
    (o : AnnotatedSnapshot E S T) (v : OrdinarySnapshot E S T)
    (h : nonrefusalView o = some v) : v.2 = o.2 := by
  rcases o with ⟨ox, st⟩
  rcases ox with (halt | halt | q) | out <;> simp [nonrefusalView] at h <;>
    cases h <;> rfl

theorem nonrefusalView_none_iff {E : Source.Env} {S T : Source.RCtx}
    (o : AnnotatedSnapshot E S T) :
    nonrefusalView o = none ↔ ∃ q, o.1 = .error (.refused q) := by
  rcases o with ⟨ox, st⟩
  rcases ox with (halt | halt | q) | out <;> simp [nonrefusalView]

theorem sourceSnapshot_success {E : Source.Env} {S T : Source.RCtx}
    (out : Source.Out E.layout S T) (st : Source.EMState E []) :
    sourceSnapshot (LoopExhaustionReference.inject (.ok out, st)) = (.ok out, st) := rfl

theorem sourceSnapshot_failure {E : Source.Env} {S T : Source.RCtx}
    (halt : Source.Halt) (st : Source.EMState E []) :
    sourceSnapshot (S := S) (T := T) (LoopExhaustionReference.inject (.error halt, st)) =
      (.error (.source halt), st) := rfl

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.Proposal.Snapshot

/-!
## Source/runtime authority contract (H8926; design before implementation)

The proposed proof shape is entry construction followed by reached-prestate
preservation, indexed by the actual request, decoded Source body, production
output, elaboration snapshots, placed program and emitted operand occurrence.
It is an obligation to prove, not a supplied agreement or a new shared interface.

* Entry: for every successful decoded pipeline and every Source execution
  admitted by the original parent contract, construct a target entry state
  from that execution's actual initial data. Bind caller slots positionally
  using the decoding/elaboration map. For primitives use `Relation.val` and
  `Source.Agreement.PrimitiveRel`; in particular a Source Boolean `b` initializes
  its corresponding target slot to `b`, for both Boolean values. The landed
  `Simulation.decode_locals_matching` supplies the decoded primitive-locals
  component, not the complete state relation. Compiler-created slots instead
  obtain their values from their actual executed initializers and context
  extensions; they are not initialized by an arbitrary all-default environment.
* State authority: the entry relation must account for the actual storage,
  heap and reference correspondence, ledger/balance and transaction fields.
  Keep the complete Source state, frame, globals and execution parameters in
  the relation's domain, including fields without a native representation.
  Their preservation/observation obligations remain explicit; they cannot be
  erased by projecting to locals or event prefixes. Inherited static mode is
  retained. `loopRel.glob` is not this relation: it requires `F.static = false`
  and leaves many state fields unconstrained. Its initial-matching theorem
  therefore cannot serve as the static-frame authority certificate.
* Reachability: derive the prestate at each emitted operand from the actual
  placed program's execution prefix and the corresponding Source prefix.
  Preserve the entry relation through each reached operation, scope extension,
  call frame and possible failure, using the existing pipeline hypotheses.
  A supplied prestate equality, read agreement or desired execution outcome
  is not an allowed replacement for this preservation proof.
* Read conclusion: extract the operand and its typed index from the actual
  elaboration/placement receipt, then derive Simple and Val read/value
  agreement from the reached relation. A false result needs a proved false
  Source value or executed false initializer; caller values remain arbitrary.
  Retain complete failures and all five original subjects. No seed-only lemma
  discharges any of these synchronization obligations.

Ownership: additive definitions and proofs belong in this module; controls
belong to the parent's `Solidity/Examples/Lowering/Total/ExecutionObservation/FrameStatic.lean`.
`Boundary`, `Contract`, `Decode`, Source, QMemo, SemanticAdapter and core runtime
modules are read-only dependencies. Any missing representational operation
requires an owner-scoped follow-up, not a local semantic choice or new input
exclusion. The parent retains both refinements, canonical binding and aggregate
acceptance. This design does not instantiate the relation or prove its entry,
reachability or read obligations; synchronization remains UNPROVED.
-/


/-!
## Contract preparation after Q3 (publication7527; NOT an adopted interface)

Q3 assigned preparation only. H9129 selects candidate J for further exact
specification, including the numeric projection below and empty initial net.
This remains specification work, not adoption of changed runtime semantics.
No existing runtime, Source definition, literal operand or interface changes.

Candidate J separates a lossless authority record from a native view. At a
Source context S and native context G, propose these dependent data shapes:

* `Authority (E : Source.Env) (S : Source.RCtx)` has `glob : Source.Glob E`,
  `frame : Source.Fr`, `nps : Nat`, `placeholder : Option (Source.Ph E)`,
  `plan : Source.FailureExecution.RuntimePlan`, `calldataKnown : Bool`, and
  `current : Source.EMState E S`. None is defaulted or projected away.
* `Joint E C S G` has `authority : Authority E S`, `native : State C G`,
  `slots : Lowering.V07.ContextMap S G`, and a typed relocation graph.
  The graph pairs Source storage/memory references with native SRef/HRef
  identities at their actual types; it is not a map from names to defaults.
  Proposed graph carrier: `List (SourceNode E * NativeNode C native.H)`.
  SourceNode is a dependent pair `(tau, v : Source.Val E.layout tau)` with
  proof that v is storRef, memRef or cdRef; NativeNode is the sum
  `(Sigma R, SRef C (.ref R)) + (Sigma R, HRef native.H R)`.
  Pair validity additionally requires the resolved Source/native cell types
  to correspond; graph membership alone is not a typing proof. Preserve
  alias sharing and disjointness and transport HRef along Out.ext.
  Unrepresented Source cells remain in `authority.current`, with their exact
  identity, type and contents. Graph extension must retain existing pairs.
  This is a carrier proposal; the cell-type correspondence and graph validity
  constructors remain to be specified/reviewed before reference implementation.
* `MoneyView (raw : Nat) (word : PrimTy.uint.Denote)` has `high : Nat` and
  the equation `raw = word.1.toNat + 2^256 * high`. Native range supplies
  `word.1.toNat < 2^256`. For a given raw amount this fixes the low word and
  high part uniquely; it is a quotient/remainder proposal, NOT permission to
  equate the raw amount with its low word. Keep the entire raw world function,
  not only finitely many accounts sampled into a native ledger.

The proposed relation `JRel : Joint E C S G -> Prop` is the conjunction of:
(1) `slots.Related valueRelJ` on authority.current.1 and native.env, where
    valueRelJ has the same dependent signature as Relation.val: primitive
    cases use Relation.val, reference cases use the typed relocation graph.
    Simulation.Positional is required at ENTRY only. At reached contexts the
    map is transported by the actual compiler-derived thinning/extension;
    native-only temporaries can shift indices. Derive each map transport,
    never assume a newly positional map or that PrimitiveRel handles aliases;
(2) each paired storage/heap cell has the same typed primitive value or paired
    child references, including matching presence/absence; arbitrary map/array
    contents and heap growth require their own total graph construction proof;
(3) MoneyView for the selfBalance field. Ledger is instead a list of typed
    addresses and unbounded SIGNED net amounts. Record the original Source
    opening world and actual paired payment history. Start native net at []
    and fold its actual State.pay updates (subtract at a non-self destination,
    leave self-payment unchanged); prove this exact net fold corresponds to
    the Source transfer/journal deltas, including incoming calls and rollback.
    No low-word MoneyView is imposed on a ledger payload. The general Source
    delta equation is an outstanding obligation, not a chosen sign convention;
(4) exact word-level sender/self-address/value/timestamp agreement, and exact
    call-input/outcome correspondence at each actual call, not a default ext
    table or an assumed call result;
(5) the complete Source world, transient storage, undo journal, heap, events,
    logs, fnLocals, resource cursor, frame and execution parameters are retained
    in the authority record, and their changes are the actual Source changes.
The last clause is trace provenance, NOT a proof that native operations consult
those fields. Neither a ghost copy nor MoneyView alone proves state authority.
This schema deliberately exposes the graph/call correspondence obligations;
it does not quantify an arbitrary replacement relation as an oracle.

A paired configuration additionally records typed Source and native control
positions (including call stacks), remaining Source horizon and native heap
extension. An operand site is a typed syntax zipper in the actual placed p.2,
with the Source expression position and the production/elaboration/placement
subderivation that maps them. A Nat label or free-standing Val is insufficient.
Define the proposed reach relation by derivation rules for the EXISTING
executors: entry; successful sequence; selected branch; scoped push/drop;
finite loop step; call entry/return; and terminal failure. Each premise is an
actual local execution equation with full intermediate state. No rule takes
read agreement, JRel of the successor, or the desired final outcome as input.
Source recursive evaluations retain plan/calldataKnown and the exact horizon;
native prefixes retain Out.ext. Failure records preserve the actual Source
post-state/journal and native THalt separately; native error has no invented
post-state. Divergence and exhaustion stay distinct. A completeness theorem
must cover all original reached sites, not just finite successful executions.

Obligations to prove AFTER a model decision (not additional caller premises):

* Initialization: for every original successful decoded pipeline and original
  Source input e, construct Joint at s.before/r.context.ctx with authority
  exactly e's fields, prove JRel, and prove its native state is the designated
  execution input. No arbitrary `base : State C []` remains as authority input.
  `decoded_bool_entry_locals` supplies only the primitive caller-slots part.
  No Fits, nonstatic, checked, empty-world or default-local restriction is added.
* Preservation: from the constructed entry, prove JRel at every paired reached
  prestate by induction over actual prefixes, including allocation, rebinding,
  calls, rollback, failure and scope changes. Establish graph totality for all
  references actually demanded, rather than assuming representability there.
* Authority commutation: for EVERY existing operation that observes or changes
  a related component, prove the exact original Source/native observation and
  transition obligations. In particular a raw balance read cannot be replaced
  by a low-word equality; overflow comparisons, payments, failures and journal
  rollback need proofs under all original inputs. If such a square fails,
  preserve its actual reached counterexample and leave synchronization open.
  A product-state implementation cannot repair an unchanged native operation
  merely by retaining a high part that operation never reads.
* Read extraction: at a proven emitted Boolean occurrence, derive
  `Source.evalE ... .local i` = the actual value b (with its actual state),
  `(Simple.local j).evalT native = b`, and
  `(Val.simple (Simple.local j)).evalT native = .ok b` from the constructed
  relation and prefix theorem. False follows only from an actual Source false
  value/initializer. These are conclusions, not fields of JRel or reach rules.
* Acceptance: instantiate the exact five original subjects and retain
  R4-R6/P0-P9/V20, full-contract obligations, both refinements, canonical binding
  and all original admissions. No smaller family substitutes for those inputs.

Concrete integration sites and ownership:

`Request.pipeline` (Contract.lean) expands to Request.success and
SuccessfulElaboration; the latter retains elabStmtsP and SProg.chain equations.
Use those receipts to derive the operand zipper; `universalProducerCorrect`
(Production.lean) only supplies LowersTo. In this module CallerCondition.arm/emitted/pipeline
already demonstrate one actual condition, not five generic site receipts.
`IntrinsicExhaustionSites.pipelineObservation_execute` consumes the resulting
native input and proves its exact execution observation, not JRel. Its
LoopPrefix/origin_cons_iff and seqSpec/iteSpec/loopSpec/callSpec retain useful
native intermediates but are exhaustion-origin tools, not general paired paths.
`Source.AssumptionV2.Traversal.Config/ExpressionEdge` retain Source visits; their
refusal paths and GuardPrefix receipt links are not native correspondence.
`FrameExecution.assign_static` fixes RHS-before-location order; its existing
operands and literal Simple/Val reads must remain untouched. FrameStatic is the
leased consumer/control path, not an authority exporter. The five frozen
subjects are seed_get_primitive, literal_initial_bool, literal_initial_not_true,
named_bool_operand and initial_agreement_forces_false in the retained literal
caller prototype. Their original statements and initializer remain unchanged.
Absent historical occurrence receipts are UNVERIFIABLE, not reconstructed.
New current-pipeline proofs must be derived independently from landed exports;
Source-matching locals must not replace the all-default core subject.

If J is selected for implementation, additive relation/prefix proofs can be
owned here and controls in FrameStatic; Source, Boundary, QMemo, SemanticAdapter,
Contract, core State/Run and Assignment remain read-only. General coverage
exports may require their owners' additive lemmas; none are silently assumed.
An alternative journal-backed NATIVE executor that actually consults raw
amounts would require a separately reviewed runtime design and owning paths
under Solidity/Semantics/FrameExecution plus its production/consumer linkage.
It is not J and is not authorized by Q3. No new file or core change is requested
as if already approved. If common-header synchronization refuses, preserve the
pending native journal and stop dependent work under H1613/H1925.

H9129 selects J for further exact specification; the alternative executor is
not selected. Retain all original raw observations and prove each commutation
obligation, preserving counterexamples on failure. Selection gives no proof
acceptance, input exclusion or change to existing operations. The exact
balance component and its funding boundary below are specification controls,
not a replacement executor or a frozen shared interface. The direct raw-balance
witness does not establish complete compiler-result inequivalence.
-/

namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2

open Solidity.ExecutionObservation IntrinsicExhaustionSites

/-- Missing state-authority obligation for `lowerLoopsCorrect`: the actual
production/elaboration receipt and its exact execution observation admit a
true Boolean local. This is a choice of runtime input, not an inserted program
operation or a claim that a particular emitted read reaches this prestate.
Thus this witness does not refute synchronization under a separately proved
initialization/reachability invariant, nor discharge the five parent subjects. -/
theorem pipeline_allows_true_local {r : Request} {o : ProductionOutput}
    {after : Checker.Snapshot} {parts : SProg r.contract}
    {p : Blk r.contract r.context.ctx} (hp : r.pipeline o after parts p)
    (s : State r.contract r.context.ctx) (i : Idx r.context.ctx (.val .bool)) :
    ∃ st : State r.contract r.context.ctx,
      PipelineObservation r o after parts p st (execute p.2 st) ∧
      (Simple.local i).evalT st = true ∧
      (Val.simple (Simple.local i)).evalT st ≠ .ok false := by
  refine ⟨s.setLocal i true, pipelineObservation_execute hp _, ?_, ?_⟩
  · change TEnv.get i (TEnv.set i true s.env) = true
    exact TEnv.get_set i true s.env
  · change Except.ok (TEnv.get i (TEnv.set i true s.env)) ≠ Except.ok false
    rw [TEnv.get_set]
    intro h
    cases h

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2

namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2

/-- The public synthesizer really selects the leading caller slot; no seed
read or Source observation is a premise. The caller tail and names are arbitrary. -/
theorem named_bool_operand [FreshNames] (C : Contract) (tail : ECtx) :
    synth C (ECtx.toNCtx (("b", .val .bool) :: tail)) (.name "b") =
      .ok (.val .bool (.simple (.local .here))) := by
  simp [synth, ECtx.toNCtx, LocalTy.toLTy, NCtx.lookupTy, NCtx.idx, NCtx.find, Except.map]
  rfl

namespace CallerCondition
open Solidity.ExecutionObservation IntrinsicExhaustionSites

private def names : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
local instance : FreshNames := names
private def contract : Contract := { vars := [] }
private def caller : ECtx := [("b", .val .bool)]
private def scope : ElabScope := { funs := [] }
private def raw : RawStmt := .ite (.name "b") [] []
private def condition : Val contract [.val .bool] .bool := .simple (.local .here)
private def branch : Blk contract [.val .bool] := ⟨_, .nil⟩
private def parts : SProg contract := [.of (ECtx.toNCtx caller) (.ite condition .nil .nil)]
private def program : Blk contract [.val .bool] :=
  ⟨_, .cons (.ite condition .nil .nil) .nil⟩
private def before : Checker.Snapshot := ⟨(caller, 0), {}⟩
private def request : Request := ⟨contract, ⟨names, none, [raw], scope, before⟩, none⟩
private def output : ProductionOutput := ⟨[raw], before⟩

private theorem lowered : request.success output := by
  have nil : lowerList none [] = pure ([], []) := by rw [lowerList.eq_def]
  change (((lowerLoops none [raw]).run scope).run (caller, 0)).run {} = _
  unfold lowerLoops raw
  rw [lowerList.eq_def]
  dsimp only
  rw [lowerStmt.eq_def]
  dsimp only
  simp only [nil]
  rfl

private theorem checked : check contract (ECtx.toNCtx caller) .bool (.name "b") =
    .ok condition := by
  rw [check, checkVia, show synth contract (ECtx.toNCtx caller) (.name "b") =
    .ok (.val .bool (.simple (.local .here))) from named_bool_operand contract []]
  all_goals first | rfl | (intros; contradiction)

private theorem empty_branch :
    elabScope contract (ECtx.toNCtx caller) [] scope (caller, 0) {} =
      .ok ((branch, (caller, 0)), {}) :=
  Sim.CoverageBranch.actual_scope (.nil _ _) rfl

private theorem arm (kernel : Goals.elabKernelTotal) :
    elabStmt1 contract raw scope (caller, 0) {} = .ok ((parts, (caller, 0)), {}) :=
  Sim.CoverageControl.producer_ite_success contract kernel (.name "b") [] [] scope
    (caller, 0) (caller, 0) (caller, 0) (caller, 0) {} {} {} {} condition branch branch
    (by simp only [checkIn, checked]; rfl) empty_branch empty_branch

private theorem emitted (kernel : Goals.elabKernelTotal) :
    elabStmtP contract raw scope (caller, 0) {} = .ok ((parts, (caller, 0)), {}) := by
  have fix := (kernel.1 contract).1
  have single : elabStmtP contract = elabStmtPWith contract (elabRec contract ()) :=
    fix.2.2.1
  have whole : narrowWhole contract caller (.name "b") = false := rfl
  rw [single]
  unfold raw
  conv => lhs; whnf
  simp only [RawStmt.mapExprsM]
  conv => lhs; whnf
  simp only [fnPure_other]
  conv => lhs; whnf
  simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_other]
  conv => lhs; whnf
  simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons, List.forIn_nil,
    Bool.false_eq_true, if_false, narrowWholeUse?_name, whole]
  conv => lhs; whnf
  simp only [narrowPure_other]
  conv => lhs; whnf
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind, Pure.pure,
    ReaderT.pure, StateT.pure, Except.pure]
  rw [fix.2.2.2.1, ← (Sim.CoverageControl.producer_equations contract kernel).1]
  rw [show elabStmt1 contract (.ite (.name "b") [] []) scope (caller, 0) {} =
    .ok ((parts, (caller, 0)), {}) from arm kernel]
  rfl

private theorem pipeline (kernel : Goals.elabKernelTotal) :
    request.pipeline output before parts program := by
  refine ⟨lowered, ?_, ?_⟩
  · change elabStmtsP contract [raw] scope (caller, 0) {} = _
    rw [elabStmtsP_cons, elabStmtsP_nil]
    dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [emitted kernel]
    rfl
  · rfl

private def sourceEnv : Source.Env :=
  (Source.Syn.unit
    (.cons (.contract false Decode.contractName .none .nil .nil) .nil)).env

private def source : SourceProgram :=
  ⟨sourceEnv, [], false, .body, [.bool], [.bool],
    .stmt (.ifThen (.local .here) (.block .nil)) .nil⟩

private theorem decoded : Decode.decode request = some source := rfl

private theorem source_local_true
    (G : Source.Glob sourceEnv) (F : Source.Fr) (st : Source.St sourceEnv) (n : Nat) :
    (Source.evalE G F (n + 1) (.local (.here : Source.Idx [.bool] .bool))).run
      (.cons (.bool true) .nil, st) =
      (.ok (.val (.bool true)), (.cons (.bool true) .nil, st)) := rfl

private def seed : State contract [.val .bool] :=
  FrameExecution.LiteralSeed.state contract [.val .bool]

/-- A concrete missing synchronization obligation at the first emitted read.
The request is `if (b) {}` with one caller Boolean. Actual production, full
elaboration and placement emit that same local as the first condition; decoding
selects the same Source caller slot. The retained native seed reads false while
Source's true caller reads true. Only the existing producer kernel hypothesis
is retained. No read equality or execution result is assumed.

This refutes agreement for this seed/caller pair, not compiler correctness:
the empty branches have identical results, and no global state relation or
adapter refinement is claimed. In particular the pipeline does not establish
that this independently seeded state represents the true Source caller. -/
theorem first_read_seed_obstruction (kernel : Goals.elabKernelTotal)
    (G : Source.Glob sourceEnv) (F : Source.Fr) (st : Source.St sourceEnv) (n : Nat) :
    request.pipeline output before parts program ∧
    Decode.decode request = some source ∧
    program.2 = .cons (.ite condition .nil .nil) .nil ∧
    PipelineObservation request output before parts program seed
      (execute program.2 seed) ∧
    (Source.evalE G F (n + 1) (.local (.here : Source.Idx [.bool] .bool))).run
      (.cons (.bool true) .nil, st) =
      (.ok (.val (.bool true)), (.cons (.bool true) .nil, st)) ∧
    (Simple.local (.here : Idx [.val .bool] (.val .bool))).evalT seed = false ∧
    condition.evalT seed = .ok false ∧ condition.evalT seed ≠ .ok true := by
  refine ⟨pipeline kernel, decoded, rfl,
    pipelineObservation_execute (pipeline kernel) seed, source_local_true G F st n,
    rfl, rfl, ?_⟩
  intro h
  cases h

end CallerCondition
end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2

namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2

/-- The caller-locals component of H8926 entry construction. Decoding supplies
one positional map, and every actual Source locals environment has a native
environment preserving each Boolean value. No read equality is a premise.
This neither selects global state nor establishes an emitted/reached read. -/
theorem decoded_bool_entry_locals {r : Request} {s : SourceProgram}
    (decoded : Decode.decode r = some s) :
    ∃ m : Lowering.V07.ContextMap s.before r.context.ctx,
      Simulation.Positional m ∧
      ∀ (H : HTy) (ls : Source.Locals s.env.layout s.before),
        ∃ env : TEnv r.contract H r.context.ctx,
          m.Related (Relation.val s.env r.contract H) ls env ∧
          ∀ i : Source.Idx s.before .bool,
            ∃ j : Idx r.context.ctx (.val .bool),
              m.slot i = ⟨.val .bool, j⟩ ∧ j.toNat = i.toNat ∧
              ls.get i = .bool (TEnv.get j env) := by
  obtain ⟨m, positional, initial⟩ := Simulation.decode_locals_matching decoded
  refine ⟨m, positional, ?_⟩
  intro H ls
  obtain ⟨env, related⟩ := initial H ls
  refine ⟨env, related, ?_⟩
  intro i
  have value := related i
  have position := positional i
  generalize slot : m.slot i = pair at value position
  obtain ⟨u, j⟩ := pair
  cases u with
  | val p =>
    cases p with
    | bool =>
      exact ⟨j, rfl, position,
        loopRel_reflect s.env r.contract H (ls.get i) (TEnv.get j env) value⟩
    | uint => obtain ⟨impossible, _⟩ := value; cases impossible
    | int => obtain ⟨impossible, _⟩ := value; cases impossible
  | alias R => exact False.elim value
  | mem R => exact False.elim value
  | old => exact False.elim value
  | oldNet => exact False.elim value
  | kint => exact False.elim value

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2

namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2
open Solidity.ExecutionObservation IntrinsicExhaustionSites

/-- Read the constructed caller environment through the literal evaluators.
The runtime globals are preserved from the given base state, not related to
Source by this theorem. The pipeline observation is of the actual placed
program, but occurrence and reachability of these caller reads remain separate
obligations. No state/read/result equality is supplied as a premise. -/
theorem decoded_entry_read {r : Request} {s : SourceProgram} {o : ProductionOutput}
    {after : Checker.Snapshot} {parts : SProg r.contract}
    {p : Blk r.contract r.context.ctx}
    (decoded : Decode.decode r = some s) (hp : r.pipeline o after parts p) :
    ∃ m : Lowering.V07.ContextMap s.before r.context.ctx,
      Simulation.Positional m ∧
      ∀ (base : State r.contract []) (e : SourceExecution s),
        ∃ st : State r.contract r.context.ctx,
          st.glob = base.glob ∧
          m.Related (Relation.val s.env r.contract st.H) e.initial.1 st.env ∧
          PipelineObservation r o after parts p st (execute p.2 st) ∧
          ∀ (i : Source.Idx s.before .bool) (n : Nat),
            ∃ (j : Idx r.context.ctx (.val .bool)) (b : Bool),
              m.slot i = ⟨.val .bool, j⟩ ∧ j.toNat = i.toNat ∧
              (Source.evalE e.glob e.frame (n + 1) (.local i)
                (plan := e.plan) (calldataKnown := e.calldataKnown)).run e.initial =
                (.ok (.val (.bool b)), e.initial) ∧
              (Simple.local j).evalT st = b ∧
              (Val.simple (Simple.local j)).evalT st = .ok b := by
  obtain ⟨m, positional, initial⟩ := decoded_bool_entry_locals decoded
  refine ⟨m, positional, ?_⟩
  intro base e
  obtain ⟨env, related, reads⟩ := initial base.H e.initial.1
  let st : State r.contract r.context.ctx := { base with env := env }
  refine ⟨st, rfl, related, pipelineObservation_execute hp st, ?_⟩
  intro i n
  obtain ⟨j, slot, position, read⟩ := reads i
  refine ⟨j, TEnv.get j env, slot, position, ?_, rfl, rfl⟩
  cases known : e.calldataKnown <;>
    change ((Except.ok (.val (e.initial.1.get i)) :
      Source.R (Source.RVal s.env.layout .bool)), e.initial) = _
  all_goals rw [read]

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2

namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition
open Solidity.ExecutionObservation IntrinsicExhaustionSites

/-- Actual `if (b) {}` entry-read control for arbitrary Source caller data.
The condition is the first operation of the placed program. This checks local
initialization against the emitted operand for both Boolean values, while
leaving global Source/native authority and general prefix preservation open. -/
example (kernel : Goals.elabKernelTotal) (base : State contract [])
    (e : SourceExecution source) (n : Nat) :
    ∃ st : State contract [.val .bool],
      st.glob = base.glob ∧
      request.pipeline output before parts program ∧
      program.2 = .cons (.ite condition .nil .nil) .nil ∧
      PipelineObservation request output before parts program st
        (execute program.2 st) ∧
      ∃ b : Bool,
        (Source.evalE e.glob e.frame (n + 1)
          (.local (.here : Source.Idx [.bool] .bool))
          (plan := e.plan) (calldataKnown := e.calldataKnown)).run e.initial =
          (.ok (.val (.bool b)), e.initial) ∧
        (Simple.local (.here : Idx [.val .bool] (.val .bool))).evalT st = b ∧
        condition.evalT st = .ok b := by
  obtain ⟨m, _, initial⟩ := decoded_entry_read decoded (pipeline kernel)
  obtain ⟨st, globals, _, observation, reads⟩ := initial base e
  obtain ⟨j, b, _, _, read, simple, value⟩ := reads .here n
  cases j with
  | here => exact ⟨st, globals, pipeline kernel, rfl, observation, b, read, simple, value⟩
  | there j => cases j

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition

namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition

/-- Initial data only: no operation is inserted into the emitted program. -/
private def wideSource (e : SourceExecution source) : SourceExecution source :=
  { e with initial := (e.initial.1,
      { e.initial.2 with ex := { e.initial.2.ex with
          world := e.initial.2.ex.world.set e.frame.this
            ((e.initial.2.ex.world.accounts e.frame.this).withBalance
              Source.Monetary.wide) } }) }

/-- A missing global-authority obligation beside the actual caller pipeline.
Source’s state type permits a raw balance of `2^256`; no native `selfBalance` can
represent it exactly. All execution settings and caller locals are retained.
This concerns direct exact raw balance representation, not every possible
richer state relation, observable balance projection or compiler correctness.
The Boolean condition does not read the balance. No `Fits` exclusion or modulo
representation is adopted, and general synchronization remains unproved. -/
theorem raw_balance_authority_obstruction (kernel : Goals.elabKernelTotal)
    (e : SourceExecution source) :
    let wide := wideSource e
    request.pipeline output before parts program ∧
    Decode.decode request = some source ∧
    wide.glob = e.glob ∧ wide.frame = e.frame ∧
    wide.nps = e.nps ∧ wide.placeholder = e.placeholder ∧
    wide.plan = e.plan ∧ wide.calldataKnown = e.calldataKnown ∧
    wide.initial.1 = e.initial.1 ∧
    (wide.initial.2.ex.world.accounts wide.frame.this).balance = Source.Monetary.wide ∧
    ∀ target : State contract [.val .bool],
      target.selfBalance.1 ≠
        ((wide.initial.2.ex.world.accounts wide.frame.this).balance : Int) := by
  have balance : ((wideSource e).initial.2.ex.world.accounts (wideSource e).frame.this).balance =
      Source.Monetary.wide := by
    change ((e.initial.2.ex.world.set e.frame.this
      ((e.initial.2.ex.world.accounts e.frame.this).withBalance
        Source.Monetary.wide)).accounts e.frame.this).balance = Source.Monetary.wide
    rw [Source.World.set_get]
    rfl
  refine ⟨pipeline kernel, decoded, rfl, rfl, rfl, rfl, rfl, rfl, rfl, balance, ?_⟩
  intro target
  rw [balance]
  have bound := target.selfBalance.property
  simp only [PrimTy.inRange, decide_eq_true_eq] at bound
  change target.selfBalance.1 ≠ ((2 ^ 256 : Nat) : Int)
  exact Int.ne_of_lt bound.2

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition

namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition
open Solidity.ExecutionObservation IntrinsicExhaustionSites

/-- The same constructed native input has the actual emitted Boolean read
agreement and its pipeline observation, yet cannot supply exact raw balance
authority for this Source input. Local synchronization is not global authority. -/
example (kernel : Goals.elabKernelTotal) (e : SourceExecution source)
    (base : State contract []) (n : Nat) :
    let wide := wideSource e
    ∃ st : State contract [.val .bool],
      st.glob = base.glob ∧
      PipelineObservation request output before parts program st (execute program.2 st) ∧
      st.selfBalance.1 ≠
        ((wide.initial.2.ex.world.accounts wide.frame.this).balance : Int) ∧
      ∃ b : Bool,
        (Source.evalE wide.glob wide.frame (n + 1)
          (.local (.here : Source.Idx [.bool] .bool))
          (plan := wide.plan) (calldataKnown := wide.calldataKnown)).run wide.initial =
          (.ok (.val (.bool b)), wide.initial) ∧ condition.evalT st = .ok b := by
  dsimp only
  obtain ⟨m, _, initial⟩ := decoded_entry_read decoded (pipeline kernel)
  obtain ⟨st, globals, _, observation, reads⟩ := initial base (wideSource e)
  obtain ⟨j, b, _, _, read, _, value⟩ := reads .here n
  obtain ⟨_, _, _, _, _, _, _, _, _, _, mismatch⟩ :=
    raw_balance_authority_obstruction kernel e
  cases j with
  | here => exact ⟨st, globals, observation, mismatch st, b, read, value⟩
  | there j => cases j

/-- info: 'Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition.raw_balance_authority_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms raw_balance_authority_obstruction

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition


namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2

/-- H9129 candidate-only balance specification. Raw authority remains exact;
the high part is retained alongside the existing native uint view. This
private carrier installs no runtime interface or new operation semantics. -/
private structure CandidateJBalance where
  raw : Nat
  low : PrimTy.uint.Denote
  high : Nat
  reconstruct : raw = low.1.toNat + Source.Monetary.wordLimit * high

private def candidateJBalance (raw : Nat) : CandidateJBalance where
  raw := raw
  low := Simulation.wordDenote (Source.Monetary.wordView raw)
  high := raw / Source.Monetary.wordLimit
  reconstruct := by
    change raw = raw % Source.Monetary.wordLimit +
      Source.Monetary.wordLimit * (raw / Source.Monetary.wordLimit)
    exact (Nat.mod_add_div raw Source.Monetary.wordLimit).symm

/-- The selected representation retains every raw balance, without Fits. -/
private theorem candidateJBalance_exact (raw : Nat) :
    (candidateJBalance raw).raw = raw ∧
    raw = (candidateJBalance raw).low.1.toNat +
      Source.Monetary.wordLimit * (candidateJBalance raw).high :=
  ⟨rfl, (candidateJBalance raw).reconstruct⟩

/-- Equal low/high pairs recover equal raw authorities; the low part alone
has no such claim. This is data fidelity, not operation commutation. -/
private theorem candidateJBalance_injective {a b : Nat}
    (low : (candidateJBalance a).low = (candidateJBalance b).low)
    (high : (candidateJBalance a).high = (candidateJBalance b).high) : a = b := by
  have ha := (candidateJBalance_exact a).2
  have hb := (candidateJBalance_exact b).2
  rw [low, high] at ha
  exact ha.trans hb.symm

/-- A concrete failed funding obligation for the selected candidate: the
actual Source monetary debit accepts one unit from raw 2^256, whereas the
unchanged native funding test refuses with its selected low selfBalance.
The high part is retained but canPay does not consult it. This is not a
reached compiler-call witness or a five-subject synchronization proof. -/
theorem candidateJ_funding_obstruction {C : Contract} {G : Ctx}
    (base : State C G) (addr : PrimTy.uint.Denote) :
    ∃ (low : PrimTy.uint.Denote) (high : Nat),
      Source.Monetary.wide = low.1.toNat + Source.Monetary.wordLimit * high ∧
      high = 1 ∧ low.1 = 0 ∧
      Source.Monetary.debit? Source.Monetary.wide ⟨1, by decide⟩ =
        some (2 ^ 256 - 1) ∧
      ({ base with selfBalance := low, net := [] } : State C G).canPay addr
        (Simulation.wordDenote ⟨1, by decide⟩) = false := by
  refine ⟨(candidateJBalance Source.Monetary.wide).low,
    (candidateJBalance Source.Monetary.wide).high,
    (candidateJBalance_exact _).2, ?_, ?_, Source.Monetary.wide_debit, ?_⟩
  · decide
  · decide
  · simp [State.canPay, candidateJBalance, Simulation.wordDenote,
      Source.Monetary.wordView, Source.Monetary.wide, Source.Monetary.wordLimit]

/-- The lossless pair discriminates zero from the wide raw amount even though
both native views are zero; retaining it does not repair the funding test. -/
example : (candidateJBalance 0).low = (candidateJBalance Source.Monetary.wide).low ∧
    (candidateJBalance 0).high ≠ (candidateJBalance Source.Monetary.wide).high := by
  refine ⟨by decide, ?_⟩
  intro high
  have bad := candidateJBalance_injective (a := 0) (b := Source.Monetary.wide)
    (by decide) high
  have nonzero : Source.Monetary.wide ≠ 0 := by decide
  exact nonzero bad.symm

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2


namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition
open Solidity.ExecutionObservation IntrinsicExhaustionSites

/-- The selected balance view coexists with the actual emitted caller read.
Local read agreement does not discharge the failed funding obligation. This
control does not assert that the emitted empty branch performs a payment. -/
example (kernel : Goals.elabKernelTotal) (base : State contract [])
    (e : SourceExecution source) :
    let wide := wideSource e
    ∃ (st : State contract [.val .bool]) (high : Nat) (b : Bool),
      PipelineObservation request output before parts program st (execute program.2 st) ∧
      (wide.initial.2.ex.world.accounts wide.frame.this).balance = st.selfBalance.1.toNat + Source.Monetary.wordLimit * high ∧
      high = 1 ∧ st.net = [] ∧ condition.evalT st = .ok b ∧
      (Source.evalE wide.glob wide.frame 1 (.local (.here : Source.Idx [.bool] .bool))
        (plan := wide.plan) (calldataKnown := wide.calldataKnown)).run wide.initial =
          (.ok (.val (.bool b)), wide.initial) ∧
      Source.Monetary.debit? (wide.initial.2.ex.world.accounts wide.frame.this).balance
        ⟨1, by decide⟩ = some (2 ^ 256 - 1) ∧
      st.canPay (PrimTy.dflt .uint) (Simulation.wordDenote ⟨1, by decide⟩) = false := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, raw, _⟩ := raw_balance_authority_obstruction kernel e
  obtain ⟨low, high, reconstructed, hi, _, debit, funding⟩ :=
    candidateJ_funding_obstruction base (PrimTy.dflt .uint)
  obtain ⟨_, _, initial⟩ := decoded_entry_read decoded (pipeline kernel)
  obtain ⟨st, globals, _, observation, reads⟩ :=
    initial { base with selfBalance := low, net := [] } (wideSource e)
  obtain ⟨j, b, _, _, read, _, value⟩ := reads .here 0
  cases j with
  | here =>
    have balance := congrArg (fun s : State contract [] => s.selfBalance) globals
    have net := congrArg (fun s : State contract [] => s.net) globals
    refine ⟨st, high, b, observation, ?_, hi, net, value, read, ?_, ?_⟩
    · rw [raw]
      change st.selfBalance = low at balance
      rw [balance]
      exact reconstructed
    · rw [raw]
      exact debit
    · change st.glob.canPay (PrimTy.dflt .uint) _ = false
      rw [globals]
      exact funding
  | there j => cases j

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition


namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition
open Solidity.ExecutionObservation IntrinsicExhaustionSites

/-- A true Boolean caller value, retaining every other execution field. -/
private def trueCaller (e : SourceExecution source) : SourceExecution source :=
  { e with initial := (.cons (.bool true) .nil, e.initial.2) }

/-- Current-pipeline failure of the primitive caller-state authority obligation
for the literal seed, for EVERY context map (not just one chosen positional
map). The actual first emitted condition reads that same native slot. Only
caller data is selected; all Source execution settings and global state remain
arbitrary. There is no supplied read agreement, admission restriction or desired
execution outcome. This is new current evidence, not a reconstruction of absent
historical occurrence receipts or a complete compiler-result counterexample. -/
theorem caller_seed_state_authority_obstruction (kernel : Goals.elabKernelTotal)
    (e : SourceExecution source) (n : Nat) :
    let caller := trueCaller e
    request.pipeline output before parts program ∧
    Decode.decode request = some source ∧
    program.2 = .cons (.ite condition .nil .nil) .nil ∧
    PipelineObservation request output before parts program seed (execute program.2 seed) ∧
    caller.glob = e.glob ∧ caller.frame = e.frame ∧ caller.nps = e.nps ∧
    caller.placeholder = e.placeholder ∧ caller.plan = e.plan ∧
    caller.calldataKnown = e.calldataKnown ∧ caller.initial.2 = e.initial.2 ∧
    (Source.evalE caller.glob caller.frame (n + 1)
      (.local (.here : Source.Idx [.bool] .bool))
      (plan := caller.plan) (calldataKnown := caller.calldataKnown)).run caller.initial =
        (.ok (.val (.bool true)), caller.initial) ∧
    (Simple.local (.here : Idx [.val .bool] (.val .bool))).evalT seed = false ∧
    condition.evalT seed = .ok false ∧
    ∀ m : Lowering.V07.ContextMap source.before [.val .bool],
      ¬ m.Related (Relation.val source.env contract seed.H) caller.initial.1 seed.env := by
  refine ⟨pipeline kernel, decoded, rfl, pipelineObservation_execute (pipeline kernel) seed,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · dsimp only [trueCaller]
    cases e.calldataKnown <;> rfl
  · intro m related
    have value := related (.here : Source.Idx [.bool] .bool)
    generalize slot : m.slot (.here : Source.Idx [.bool] .bool) = pair at value
    obtain ⟨u, j⟩ := pair
    cases j with
    | here =>
      have bad := loopRel_reflect source.env contract seed.H _ _ value
      change Source.Val.bool true = Source.Val.bool false at bad
      cases bad
    | there j => cases j

/-- Even allowing the map to depend on each input cannot make the unchanged
seed a total primitive caller initializer. No Source input is excluded to make
this proposed initialization claim pass. This does not deny initialization by
other states, such as the separately proved Source-matching caller construction. -/
example (kernel : Goals.elabKernelTotal) (e : SourceExecution source) :
    ¬ (∀ input : SourceExecution source,
      ∃ m : Lowering.V07.ContextMap source.before [.val .bool],
        m.Related (Relation.val source.env contract seed.H) input.initial.1 seed.env) := by
  intro initializes
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, impossible⟩ :=
    caller_seed_state_authority_obstruction kernel e 0
  obtain ⟨m, related⟩ := initializes (trueCaller e)
  exact impossible m related

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition

namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2

private def wideTransferSeed (D : Source.Layout)
    (L T : Roadmap.Address → Source.SPath → Source.STy) : Source.ExecState D L T :=
  ⟨⟨fun a => (Source.Account.empty (L a)).withBalance
      (if a = 0 then Source.Monetary.wide else 0)⟩, Source.Transient.empty, []⟩

private def wideTransferResult (D : Source.Layout)
    (L T : Roadmap.Address → Source.SPath → Source.STy) : Source.ExecState D L T :=
  ((wideTransferSeed D L T).apply
    (.account 0 fun a => a.withBalance (Source.Monetary.wide - 1))).apply
    (.account 1 fun a => a.withBalance 1)

/-- The selected balance view fails funding even when the unchanged Source
transfer actually succeeds, with its exact account updates and undo journal.
This concrete initial world is a witness, not an admission restriction. No
external-call answer is supplied. This is an operation-level boundary, not a
reached emitted payment or a complete compiler-result inequivalence claim. -/
theorem candidateJ_transfer_obstruction (D : Source.Layout)
    (L T : Roadmap.Address → Source.SPath → Source.STy)
    {C : Contract} {G : Ctx} (base : State C G) :
    let initial := wideTransferSeed D L T
    let result := wideTransferResult D L T
    ∃ (low : PrimTy.uint.Denote) (high : Nat),
      Source.Monetary.wide = low.1.toNat + Source.Monetary.wordLimit * high ∧
      high = 1 ∧ low.1 = 0 ∧
      (initial.world.accounts 0).balance = Source.Monetary.wide ∧
      (initial.world.accounts 1).balance = 0 ∧
      initial.transferNat 0 1 1 = some result ∧
      (result.world.accounts 0).balance = Source.Monetary.wide - 1 ∧
      (result.world.accounts 1).balance = 1 ∧ result.transient = initial.transient ∧
      result.journal = [.account 1 (initial.world.accounts 1),
        .account 0 (initial.world.accounts 0)] ∧
      (∀ a c v i st, (initial.enter a c v i st).rollback result = initial) ∧
      ({ base with selfBalance := low, net := [] } : State C G).canPay
        (Simulation.wordDenote ⟨1, by decide⟩)
        (Simulation.wordDenote ⟨1, by decide⟩) = false := by
  dsimp only
  have ne : (0 : Roadmap.Address) ≠ 1 := by decide
  have balances :
      ((wideTransferSeed D L T).world.accounts 0).balance = Source.Monetary.wide ∧
      ((wideTransferSeed D L T).world.accounts 1).balance = 0 := by
    constructor <;> simp [wideTransferSeed, Source.Account.withBalance, Ne.symm ne]
  have execution : (wideTransferSeed D L T).transferNat 0 1 1 =
      some (wideTransferResult D L T) := by
    simp only [Source.ExecState.transferNat, ne, if_false, balances.1, balances.2]
    rfl
  obtain ⟨low, high, reconstructed, hi, lo, _, funding⟩ :=
    candidateJ_funding_obstruction base (Simulation.wordDenote ⟨1, by decide⟩)
  refine ⟨low, high, reconstructed, hi, lo, balances.1, balances.2, execution,
    ?_, ?_, rfl, ?_, ?_, funding⟩
  · simp only [wideTransferResult, Source.ExecState.apply,
      Source.World.set_other _ ne, Source.World.set_get, Source.Account.withBalance]
  · simp only [wideTransferResult, Source.ExecState.apply,
      Source.World.set_get, Source.Account.withBalance]
  · simp only [wideTransferResult, Source.ExecState.apply,
      Source.World.set_other _ (Ne.symm ne)]
    rfl
  · intro a c v i st
    exact Source.rollback_transferNat _ _ ne 1 execution a c v i st


/-- The selected balance relation alone cannot make transfer acceptance
commute for all Source states. This balance-only operation-level claim is
refuted; no full-J relation or reached native call is asserted. -/
example (D : Source.Layout) (L T : Roadmap.Address → Source.SPath → Source.STy)
    {C : Contract} {G : Ctx} (base : State C G) :
    ¬ (∀ initial : Source.ExecState D L T,
      ∀ (low : PrimTy.uint.Denote) (high : Nat),
        (initial.world.accounts 0).balance =
          low.1.toNat + Source.Monetary.wordLimit * high →
        (initial.transferNat 0 1 1).isSome =
          ({ base with selfBalance := low, net := [] } : State C G).canPay
            (Simulation.wordDenote ⟨1, by decide⟩)
            (Simulation.wordDenote ⟨1, by decide⟩)) := by
  intro commutes
  obtain ⟨low, high, reconstructed, _, _, raw, _, execution, _, _, _, _, _, funding⟩ :=
    candidateJ_transfer_obstruction D L T base
  have bad := commutes (wideTransferSeed D L T) low high (raw.trans reconstructed)
  rw [execution, funding] at bad
  cases bad

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2


namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2

/-- `if (b) {}` terminates with the complete native input unchanged, for every
Boolean caller slot. This retains the literal local read and both selected
branches; it is ordinary intrinsic execution, not a framed-runtime theorem. -/
theorem empty_local_branch_run {C : Contract} {Γ : Ctx}
    (i : Idx Γ (.val .bool)) (st : State C Γ) :
    (Prog.cons (.ite (.simple (.local i)) .nil .nil) .nil).runR st =
      .ok ⟨st, List.prefix_refl _⟩ := by
  have branchRun :
      TRun.ite (.simple (.local i)) .refl TRun.nil .refl TRun.nil st =
        .ok ⟨st, List.prefix_refl _⟩ := by
    have read : (Val.simple (Simple.local i)).evalT st = .ok (TEnv.get i st.env) := rfl
    simp only [TRun.ite, read]
    cases TEnv.get i st.env <;> rfl
  change TRun.seq (TRun.ite (.simple (.local i)) .refl TRun.nil .refl TRun.nil)
    TRun.nil st = _
  simp only [TRun.seq, branchRun]
  rfl

namespace CallerCondition

/-- The actual producer and placement for `if (b) {}` yield a finite intrinsic
exit at every native input. The execution observation is derived, not supplied.
This does not establish that the default seed represents a Source caller. -/
theorem pipeline_finite_exit (kernel : Goals.elabKernelTotal) :
    request.pipeline output before parts program ∧
    ∀ st : State contract [.val .bool],
      IntrinsicExhaustionSites.PipelineObservation request output before parts program st
        (Solidity.ExecutionObservation.execute program.2 st) ∧
      (Solidity.ExecutionObservation.execute program.2 st).result =
        .ok ⟨st, List.prefix_refl _⟩ := by
  refine ⟨pipeline kernel, fun st => ⟨?_, ?_⟩⟩
  · exact IntrinsicExhaustionSites.pipelineObservation_execute (pipeline kernel) st
  · exact empty_local_branch_run .here st

end CallerCondition
end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2


namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition

/-- The true caller used by the preserved seed obstruction terminates through
its actual decoded `if (b) {}`, retaining the complete Source state. -/
theorem source_true_finite_exit (e : SourceExecution source) (n : Nat) :
    (trueCaller e).result (n + 5) =
      (.ok (.normal (trueCaller e).initial.1), (.nil, e.initial.2)) := by
  cases e with
  | mk glob frame nps placeholder initial plan known =>
    cases known <;> rfl

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition


namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition

/-- For the preserved true-caller/false-seed witness both actual executions
terminate, yet their returned locals cannot satisfy the primitive positional
relation under any map. This is an initializer-authority obstruction, not a
full compiler-result counterexample or a replacement refinement contract. -/
theorem finite_exit_seed_authority_obstruction (kernel : Goals.elabKernelTotal)
    (e : SourceExecution source) (n : Nat) :
    request.pipeline output before parts program ∧
    Decode.decode request = some source ∧
    (trueCaller e).result (n + 5) =
      (.ok (.normal (trueCaller e).initial.1), (.nil, e.initial.2)) ∧
    (Solidity.ExecutionObservation.execute program.2 seed).result =
      .ok ⟨seed, List.prefix_refl _⟩ ∧
    ∀ m : Lowering.V07.ContextMap source.after [.val .bool],
      ¬ m.Related (Relation.val source.env contract seed.H)
        (trueCaller e).initial.1 seed.env := by
  obtain ⟨hp, hd, _, _, _, _, _, _, _, _, _, _, _, _, impossible⟩ :=
    caller_seed_state_authority_obstruction kernel e n
  exact ⟨hp, hd, source_true_finite_exit e n,
    ((pipeline_finite_exit kernel).2 seed).2, impossible⟩

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.CallerCondition
