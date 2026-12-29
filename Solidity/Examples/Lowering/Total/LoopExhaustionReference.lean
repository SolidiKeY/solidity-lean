import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.ExecutionObservation
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Lowering.Total.LoopExhaustionReference

open Solidity.Roadmap Solidity.Correctness.Lowering.Total

open Correctness.Lowering.Total.LoopExhaustionReference
local notation "srcGlob" => Source.SemanticsExamples.G0

/-- The expected receipt is justified by the actual Source literal evaluation. -/
def literalReceipt (s : SourceProgram) (e : SourceExecution s) (label : String) : Refusal s.env :=
  ⟨s.before, ⟨[], label⟩, .bool false, e.glob, e.frame, 1, e.plan, e.calldataKnown,
    e.initial, e.initial, guardRun_bool e.glob e.frame false e.plan e.calldataKnown e.initial⟩
/-- Genuine annotated Source refusal, with arbitrary complete execution inputs.
The continuation is not executed and every component of the state is retained. -/
theorem false_assumption_result (s : SourceProgram) (e : SourceExecution s) (label : String) :
    execute ((Program.ofSource s).assume label (.bool false)) e 2 =
      (.error (.refused (literalReceipt s e label)), (.nil, e.initial.2)) := by
  exact assume_false e.glob e.frame 1 e.nps e.placeholder label (.bool false) (.legacy s.items)
    e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown [] e.initial
    (guardRun_bool e.glob e.frame false e.plan e.calldataKnown e.initial)
/-- A false guard is an exhaustion witness, not merely an arbitrary predicate. -/
theorem false_assumption_exhausted (s : SourceProgram) (e : SourceExecution s) (label : String) :
    Exhausted (execute ((Program.ofSource s).assume label (.bool false)) e 2) := by
  apply (observe_exhausted ((Program.ofSource s).assume label (.bool false)) e 2).mp
  simp only [observe, false_assumption_result, terminal, snapshot]
/-- Both insufficient horizons remain finite timeouts, despite refusal at two. -/
theorem assumption_timeouts (s : SourceProgram) (e : SourceExecution s) :
    TimedOut (execute ((Program.ofSource s).assume "guard" (.bool false)) e 0) ∧
    TimedOut (execute ((Program.ofSource s).assume "guard" (.bool false)) e 1) := ⟨rfl, rfl⟩
open Source.SemanticsExamples in
/-- A closed, inhabited Source input; the toy fixed environment is immaterial
because the witness executes only a literal guard and an empty continuation. -/
def emptySource : SourceProgram := ⟨E0, [], false, .body, [], [], .nil⟩
open Source.SemanticsExamples in
def emptyInput : SourceExecution emptySource :=
  ⟨srcGlob .legacy, F0, 0, none, (.nil, Source.St.init E0), none, true⟩
/-- The unannotated execution completes with its full original snapshot. -/
theorem empty_complete : execute (Program.ofSource emptySource) emptyInput 2 =
    (.ok (.normal .nil), (.nil, emptyInput.initial.2)) := rfl
/-- A true explicit assumption permits normal completion. -/
theorem true_assumption_complete :
    execute ((Program.ofSource emptySource).assume "guard" (.bool true)) emptyInput 2 =
      (.ok (.normal .nil), (.nil, emptyInput.initial.2)) := by
  exact assume_true emptyInput.glob emptyInput.frame 1 0 none "guard" (.bool true)
    (.legacy .nil) .nil (.nil, emptyInput.initial.2) none true [] emptyInput.initial
    (guardRun_bool _ _ true _ _ _)
/-- Exact checked-domain erasure collision: same full old input and horizon,
different refusal judgments. Thus the new annotation must be retained by the
statement-owner interface. This is not a raw-pipeline/association theorem. -/
theorem no_erased_detector : ¬ ∃ detect : (s : SourceProgram) → SourceExecution s → Nat → Prop,
    ∀ (p : Program) (e : SourceExecution p.erase) (n : Nat),
      detect p.erase e n ↔ Exhausted (execute p e n) := by
  rintro ⟨detect, correct⟩
  have yes : detect emptySource emptyInput 2 :=
    (correct ((Program.ofSource emptySource).assume "guard" (.bool false)) emptyInput 2).mpr
      (false_assumption_exhausted emptySource emptyInput "guard")
  obtain ⟨receipt, impossible⟩ := (correct (Program.ofSource emptySource) emptyInput 2).mp yes
  rw [empty_complete] at impossible
  cases impossible
open Source.SemanticsExamples in
def overflowSource : SourceProgram := ⟨E0, [], false, .body, [u8], [u8], .nil⟩
open Source.SemanticsExamples in
def overflowInput : SourceExecution overflowSource :=
  ⟨srcGlob .legacy, F0, 0, none, (l255, Source.St.init E0), none, true⟩
open Source.SemanticsExamples in
/-- A guard that panics is an ordinary Source failure, not assumption refusal.
The exact panic bytes and complete failed state survive unchanged. -/
theorem guard_panic_preserved :
    execute ((Program.ofSource overflowSource).assume "overflow"
      (.compare .eq incX (.local .here))) overflowInput 20 =
      inject (.error (.revert (Source.panicData .arithmetic)), (.nil, overflowInput.initial.2)) := by
  exact assume_failure overflowInput.glob overflowInput.frame 19 0 none "overflow"
    (.compare .eq incX (.local .here)) (.legacy .nil) l255 (.nil, overflowInput.initial.2)
    none true [] (.revert (Source.panicData .arithmetic)) overflowInput.initial rfl
/-- A preceding ordinary revert skips the false assumption, retaining its data
and complete state. It cannot be relabelled as exhaustion. -/
theorem earlier_revert_preserved :
    run emptyInput.glob emptyInput.frame 10 0 none
      (Items.thenLegacy (R := []) (M := false) (k := .body)
        (.stmt (.expr (.builtin .revert .nil rfl)) .nil)
        (.assume "unreachable" (.bool false) (.legacy .nil)))
      .nil (.nil, emptyInput.initial.2) none true =
      inject (.error (.revert []), (.nil, emptyInput.initial.2)) := rfl
/-- A missing modifier continuation remains stuck, even before a false guard. -/
theorem earlier_stuck_preserved :
    run emptyInput.glob emptyInput.frame 3 0 none
      (Items.thenLegacy (R := []) (M := true) (k := .body)
        (.stmt (.placeholder rfl) .nil)
        (.assume "unreachable" (.bool false) (.legacy .nil)))
      .nil (.nil, emptyInput.initial.2) none true =
      inject (.error (.stuck "placeholder outside a modifier"), (.nil, emptyInput.initial.2)) := rfl
/-- Return exits before the annotation; the reference respects abrupt control. -/
theorem earlier_return_preserved :
    run emptyInput.glob emptyInput.frame 3 0 none
      (Items.thenLegacy (R := []) (M := false) (k := .body)
        (.stmt (.ret rfl) .nil)
        (.assume "unreachable" (.bool false) (.legacy .nil)))
      .nil (.nil, emptyInput.initial.2) none true =
      (.ok (.ret .nil), (.nil, emptyInput.initial.2)) := rfl

/-- Origin is computed by execution, including the path through a true guard. -/
theorem nested_origin :
    execute (((Program.ofSource emptySource).assume "inner" (.bool false)).assume
      "outer" (.bool true)) emptyInput 3 =
      (.error (.refused { literalReceipt emptySource emptyInput "inner" with
        origin := ⟨[0], "inner"⟩ }), (.nil, emptyInput.initial.2)) := rfl

/-- The legacy terminal projection agrees with frozen Observe.source at every
horizon. Raw legacy_compatibility separately preserves its entire state. -/
theorem legacy_prefix (s : SourceProgram) (e : SourceExecution s) (n : Nat) :
    (observe (Program.ofSource s) e n).final =
      (((Observe.source s).observe e n e.result).final.map Sum.inl) := by
  have current (k) : (observe (Program.ofSource s) e k).final =
      (Observe.sourceOutcome (e.result k).1).map Sum.inl := by
    rcases h : e.result k with ⟨r, state⟩
    cases r with
    | ok o => simp [observe, execute_ofSource, h, terminal, snapshot, inject, liftResult, Observe.sourceOutcome]
    | error why => cases why <;>
        simp [observe, execute_ofSource, h, terminal, snapshot, inject, liftResult, Observe.sourceOutcome]
  change _ = (Observe.first (fun k => Observe.sourceOutcome (e.result k).1) n).map Sum.inl
  induction n with
  | zero => exact current 0
  | succ n ih =>
    simp only [Observe.first]
    cases h : Observe.first (fun k => Observe.sourceOutcome (e.result k).1) n with
    | none => exact current (n + 1)
    | some o =>
      rw [h] at ih
      have eq := (observe_consistent (Program.ofSource s) e n (n + 1) (Nat.le_succ n)).final_eq ih
      exact (congrArg Prefix.final eq).trans ih

/-- Timeout retains the original full state, even with nonempty input locals. -/
example : forget (execute (Program.ofSource overflowSource) overflowInput 0) =
    some (.error .timeout, (.nil, overflowInput.initial.2)) := legacy_compatibility _ _ 0
/-- Initial finite timeouts do not imply that the actual execution is unresolved. -/
example : ¬ ∀ n, TimedOut (execute ((Program.ofSource emptySource).assume "guard" (.bool false)) emptyInput n) := by
  intro h
  exact all_timeout_not_exhausted (execute ((Program.ofSource emptySource).assume "guard" (.bool false)) emptyInput)
    h 2 (false_assumption_exhausted emptySource emptyInput "guard")
/-- The actual refusal receipt identifies the executed guard's label. -/
example : ∃ q, (execute ((Program.ofSource emptySource).assume "guard" (.bool false)) emptyInput 2).1 =
    .error (.refused q) ∧ q.origin.label = "guard" := by
  obtain ⟨q, hq, _⟩ := exhaustion_receipt (false_assumption_exhausted emptySource emptyInput "guard")
  refine ⟨q, hq, ?_⟩
  rw [false_assumption_result] at hq
  cases hq
  rfl
/-- `assume(false)` times out at one yet refuses at all horizons from two,
with exactly no legacy projection. Every plan and calldata flag is retained. -/
theorem false_assumption_all_later (s : SourceProgram) (e : SourceExecution s) (n : Nat) :
    TimedOut (execute ((Program.ofSource s).assume "guard" (.bool false)) e 1) ∧
    Exhausted (execute ((Program.ofSource s).assume "guard" (.bool false)) e (n + 2)) ∧
    forget (execute ((Program.ofSource s).assume "guard" (.bool false)) e (n + 2)) = none := by
  have h := exhausted_mono ((Program.ofSource s).assume "guard" (.bool false)) e (show 2 ≤ n + 2 by omega) (false_assumption_exhausted s e "guard")
  exact ⟨(assumption_timeouts s e).2, h, (forget_none_iff_exhausted _).mpr h⟩

/-- A legacy embedding cannot acquire eventual refusal, including when its
ordinary result is timeout, stuck, revert or panic. -/
theorem legacy_not_eventually_exhausted (s : SourceProgram) (e : SourceExecution s) :
    ¬ ∃ N, ∀ n, Exhausted (execute (Program.ofSource s) e (n + N)) := by
  intro h
  obtain ⟨n, hn⟩ := (eventually_exhausted_iff (Program.ofSource s) e).mp h
  have absent := (forget_none_iff_exhausted _).mpr hn
  rw [legacy_compatibility] at absent
  cases absent

private def unknownCalldataInput : SourceExecution emptySource :=
  { emptyInput with calldataKnown := false }

/-- The empty program completes with unknown calldata. The original source
policy still rejects this input. -/
theorem unknown_calldata_policy_gap :
    execute (Program.ofSource emptySource) unknownCalldataInput 2 =
      (.ok (.normal .nil), (.nil, unknownCalldataInput.initial.2)) ∧
    ¬ (Observe.source emptySource).allowed unknownCalldataInput := by
  refine ⟨rfl, ?_⟩
  intro allowed
  exact Bool.noConfusion (show false = true from allowed.2.1)

/-- Changing the decoder or relation cannot admit every Source execution
while the boundary keeps the original Source policy. -/
theorem annotation_contract_old_source_policy_impossible
    (spec : AnnotationInputProposal.Specification)
    (oldRel rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (i : RawSourceInterpretation) (decode : Correctness.Lowering.Total.Request → Option SourceProgram) :
    ¬ AnnotationInputProposal.ProposedContract spec rel (loopBoundaryAt oldRel) i decode := by
  intro contract
  have faithful := ((contract_iff _ _ _).mp contract.v1).1
  have allowed : ∀ e : (i.source emptySource).behaviour.Env,
      (i.source emptySource).behaviour.Allowed e :=
    contract.legacySourceExecutions emptySource
  rw [faithful.source emptySource] at allowed
  exact unknown_calldata_policy_gap.2 (allowed unknownCalldataInput)

/-- For an associated successful request with an inhabited Source input, the
stage-1 state relation cannot supply matching for every frame. -/
theorem stage1_initial_matching_static_gap (spec : AnnotationInputProposal.Specification)
    (r : Correctness.Lowering.Total.Request) (a : Program) (success : r.Succeeds)
    (associated : spec.associated r a) (e : SourceExecution a.erase) :
    ¬ AnnotationInputProposal.InitialMatching spec loopRel := by
  intro matching
  obtain ⟨_, _, allInputs⟩ := matching r a success associated
  let staticInput : SourceExecution a.erase :=
    { e with frame := { e.frame with static := true } }
  obtain ⟨_, _, globals⟩ := allInputs staticInput
  exact Bool.noConfusion (show true = false from globals.2.2.2.1)

private def emptyPipelineBefore : Correctness.Lowering.Checker.Snapshot :=
  ⟨([], 0), {}⟩

private def emptyPipelineRequest (unchecked : Bool) : Correctness.Lowering.Total.Request :=
  ⟨{ vars := [] }, ⟨.ofPrefixes "se" "sp" "ie" "mv", none, [],
    { funs := [], unchecked }, emptyPipelineBefore⟩, none⟩

private theorem empty_pipeline_run (unchecked : Bool) :
    (emptyPipelineRequest unchecked).pipeline
      ⟨[], emptyPipelineBefore⟩ emptyPipelineBefore [] ⟨[], .nil⟩ := by
  refine ⟨?_, ?_, rfl⟩
  · change (((lowerLoops none []).run _).run _).run _ = _
    unfold lowerLoops
    rw [lowerList.eq_def]
    rfl
  · change (((elabStmtsP _ []).run _).run _).run _ = _
    rw [elabStmtsP_nil]
    rfl

/-- The actual empty request succeeds with either arithmetic scope. The
empty elaboration equation suffices, without a general kernel theorem. -/
theorem empty_pipeline_succeeds (unchecked : Bool) : (emptyPipelineRequest unchecked).Succeeds :=
  ⟨_, _, _, _, empty_pipeline_run unchecked⟩

/-- On the actual empty pipeline the target always completes. Its associated
Source executions therefore cannot reach refusal at any horizon. -/
theorem empty_pipeline_association_no_refusal (spec : AnnotationInputProposal.Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (b : SemanticBoundary) (i : RawSourceInterpretation)
    (decode : Correctness.Lowering.Total.Request → Option SourceProgram)
    (contract : AnnotationInputProposal.ProposedContract spec rel b i decode)
    (unchecked : Bool) (a : Program) (associated : spec.associated (emptyPipelineRequest unchecked) a)
    (e : SourceExecution a.erase) (n : Nat) :
    ¬ Exhausted (execute a e n) := by
  intro refused
  obtain ⟨m, m', emb, t, N, _, _, _, matched⟩ :=
    contract.execution_witness (emptyPipelineRequest unchecked) _ _ _ _ a associated
      (empty_pipeline_run unchecked) e
  have observed : ¬ Exhausted (execute a e (n + N)) := (matched n).1
  exact observed (exhausted_mono a e (Nat.le_add_right n N) refused)

/-- The stage-1 decoder has a gap on a successful production request, so
changing only the interpretation or state relation cannot repair coverage. -/
theorem stage1_decoder_full_domain_impossible (b : SemanticBoundary)
    (i : RawSourceInterpretation) (full : FullDomain b) :
    ¬ LowerLoopsCorrectContract b i Decode.decode := by
  intro contract
  have gap : Decode.decode (emptyPipelineRequest true) = none := rfl
  exact ((contract_iff _ _ _).mp contract).2.fails_of_undecoded full gap
    (empty_pipeline_succeeds true)

private def decodedEmpty : SourceProgram :=
  ⟨(Source.Syn.unit (.cons (.contract false Decode.contractName .none .nil .nil) .nil)).env,
    [], false, .body, [], [], .nil⟩

open Source.SemanticsExamples in
private def decodedEmptyInput : SourceExecution decodedEmpty :=
  let original := srcGlob .legacy
  let program : Source.Program decodedEmpty.env := {
    body := fun _ => none
    consts := fun _ => none
    inits := fun _ => []
    ctor := fun _ => none
    ctorLocals := fun _ => []
    baseArgs := fun _ => []
    contracts := [] }
  ⟨⟨program, original.pipeline, original.fixed, original.balance0, original.hasCode,
    original.callee, original.timestamp⟩, F0, 0, none, (.nil, s0), none, true⟩

/-- Any decoder that preserves the ordinary empty program at this successful
request fails the draft's all-input matching requirement under `loopRel`.
The contract's own decoder-association field provides the annotation. -/
theorem no_stage1_relation_for_decoded_empty (spec : AnnotationInputProposal.Specification)
    (b : SemanticBoundary) (i : RawSourceInterpretation)
    (decode : Correctness.Lowering.Total.Request → Option SourceProgram)
    (same : decode (emptyPipelineRequest false) = Decode.decode (emptyPipelineRequest false)) :
    ¬ AnnotationInputProposal.ProposedContract spec loopRel b i decode := by
  intro contract
  have success := empty_pipeline_succeeds false
  have baseline : Decode.decode (emptyPipelineRequest false) = some decodedEmpty := rfl
  obtain ⟨a, associated, erase⟩ :=
    (contract.decoderAssociation (emptyPipelineRequest false) decodedEmpty success).mp
      (same.trans baseline)
  have input : SourceExecution a.erase := erase.symm ▸ decodedEmptyInput
  exact stage1_initial_matching_static_gap spec _ a success associated input contract.initial

/-- The actual empty request cannot use an association that identifies all
annotations with the same erasure. The decoder law supplies one associated
annotation; its erasure is also that of a false guard, which would then be
associated and would refuse while the placed target completes. -/
theorem no_erasure_only_association_for_decoded_empty
    (spec : AnnotationInputProposal.Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (b : SemanticBoundary) (i : RawSourceInterpretation)
    (decode : Correctness.Lowering.Total.Request → Option SourceProgram)
    (same : decode (emptyPipelineRequest false) = Decode.decode (emptyPipelineRequest false))
    (erasureOnly : ∀ a a' : Program, a.erase = a'.erase →
      spec.associated (emptyPipelineRequest false) a →
      spec.associated (emptyPipelineRequest false) a') :
    ¬ AnnotationInputProposal.ProposedContract spec rel b i decode := by
  intro contract
  have baseline : Decode.decode (emptyPipelineRequest false) = some decodedEmpty := rfl
  obtain ⟨a, associated, erase⟩ :=
    (contract.decoderAssociation (emptyPipelineRequest false) decodedEmpty
      (empty_pipeline_succeeds false)).mp (same.trans baseline)
  let refused := (Program.ofSource decodedEmpty).assume "entry" (.bool false)
  have assocRefused : spec.associated (emptyPipelineRequest false) refused :=
    erasureOnly a refused erase associated
  exact empty_pipeline_association_no_refusal spec rel b i decode contract false refused assocRefused
    decodedEmptyInput 2 (false_assumption_exhausted decodedEmpty decodedEmptyInput "entry")

namespace RecursiveControls
open Source.AssumptionV2

/-- The full source input retains the real loop syntax erased from decoration. -/
def loopSource (E : Source.Env) : SourceProgram :=
  ⟨E, [], false, .body, [.bool], [.bool], (FamilyExamples.loopItems E).erase⟩
def loopInput {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E)
    (initial : Bool) : SourceExecution (loopSource E) :=
  ⟨G, F, 0, none, (.cons (.bool initial) .nil, state), none, true⟩
def loopDecoration {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E)
    (initial : Bool) : Recursive.Decoration (loopSource E) (loopInput G F state initial) :=
  ⟨FamilyExamples.loopItems E, rfl, .legacy G.prog, none, rfl⟩

/-- Actual loop mutation changes the initially true guard before refusing. -/
theorem loop_exhausted {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    Recursive.Exhausted (loopDecoration G F state true) 12 := by
  let next : Source.AssumptionV2.Items E [] false ⟨true, false⟩ [.bool] [.bool] := .nil
  let point : Point E [.bool] :=
    ⟨.items (FamilyExamples.loopGuard E) next, [0, 1, 0, 1], [], G, F, 0, none, none, true⟩
  let atGuard : Source.AssumptionV2.State E [.bool] := (.cons (.bool false) .nil, state)
  exact ⟨⟨[.bool], point, atGuard, atGuard⟩,
    congrArg Prod.fst (FamilyExamples.loop_refusal G F state)⟩

/-- The same full annotated input has a finite timeout at zero, then exhausts. -/
theorem finite_timeout {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    Recursive.TimedOut (loopDecoration G F state true) 0 ∧
      Recursive.Exhausted (loopDecoration G F state true) 12 :=
  ⟨rfl, loop_exhausted G F state⟩

/-- The same loop completes when its condition is initially false. -/
theorem normal_completion {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    Recursive.execute (loopDecoration G F state false) 12 =
      (.ok (.normal (.cons (.bool false) .nil)), (.nil, state)) :=
  FamilyExamples.loop_skipped G F state

/-- Full legacy inputs retain arbitrary failures and every post-state component. -/
theorem ordinary_failure {s : SourceProgram} (e : SourceExecution s) (n : Nat)
    (why : Source.Halt) (after : Source.Locals s.env.layout [] × Source.St s.env)
    (failed : e.result n = (.error why, after)) :
    AM.forget (Recursive.execute (Recursive.Decoration.legacy s e) n) = some (.error why, after) := by
  rw [Recursive.legacy_compatibility, failed]

/-- A full input for closed legacy statements, used to check ordinary failures. -/
def statementSource (E : Source.Env) (statement : Source.RStmt E [] false .body [] []) : SourceProgram :=
  ⟨E, [], false, .body, [], [], .stmt statement .nil⟩
def statementInput {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E)
    (statement : Source.RStmt E [] false .body [] []) : SourceExecution (statementSource E statement) :=
  ⟨G, F, 0, none, (.nil, state), none, true⟩
def statementDecoration {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E)
    (statement : Source.RStmt E [] false .body [] []) :=
  Recursive.Decoration.legacy (statementSource E statement) (statementInput G F state statement)

/-- Assertion panic and explicit revert retain their distinct bytes and full state. -/
theorem panic_and_revert {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    Recursive.execute (statementDecoration G F state
      (.expr (.builtin .assert (.cons (.bool false) .nil) rfl))) 12 =
      (.error (.source (.revert (Source.panicData .assert))), (.nil, state)) ∧
    Recursive.execute (statementDecoration G F state (.expr (.builtin .revert .nil rfl))) 12 =
      (.error (.source (.revert [])), (.nil, state)) :=
  FamilyExamples.ordinary_failures G F state

/-- An ordinary stuck execution is not recategorized as assumption refusal. -/
theorem stuck_control {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    Recursive.execute (statementDecoration G F state (.expr (.unary .neg (.bool true)))) 8 =
      (.error (.source (.stuck "boolean unary")), (.nil, state)) :=
  FamilyExamples.ordinary_stuck G F state

/-- Erasing the assumption on the same initially true input completes instead
of refusing, with the loop mutation retained in the returned locals. -/
theorem erased_loop_completion {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    Recursive.execute (Recursive.Decoration.legacy _ (loopInput G F state true)) 12 =
      (.ok (.normal (.cons (.bool false) .nil)), (.nil, state)) := rfl

/-- The actual mutated-loop refusal has both a concrete creation trace and a
false-guard witness for the very same receipt. -/
theorem loop_provenance {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    ∃ receipt terminal count,
      Traversal.Trace G (.legacy G.prog) none (Traversal.AggregateEdge G (.legacy G.prog) none)
        receipt (Recursive.root (loopDecoration G F state true) 12) terminal count ∧
      GuardWitness G (.legacy G.prog) none receipt := by
  obtain ⟨receipt, terminal, count, trace⟩ :=
    (Recursive.exhausted_iff_trace (loopDecoration G F state true) 12).mp (loop_exhausted G F state)
  exact ⟨receipt, terminal, count, trace,
    Recursive.exhaustion_guard (loopDecoration G F state true) 12 receipt trace.root_refused⟩

/-- Larger horizons retain the actual loop refusal receipt and entire state. -/
theorem loop_all_later {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E)
    {n : Nat} (more : 12 ≤ n) :
    Recursive.execute (loopDecoration G F state true) 12 =
      Recursive.execute (loopDecoration G F state true) n := by
  rcases Recursive.execute_below (loopDecoration G F state true) more with timeout | stable
  · exact (Recursive.source_failure_not_exhausted _ _ .timeout timeout (loop_exhausted G F state)).elim
  · exact stable

/-- An all-timeout execution family has no finite creation trace at any horizon;
this is an evaluator statement, not an external EVM-divergence identification. -/
theorem timeout_family_no_trace {s : SourceProgram} {e : SourceExecution s}
    (d : Recursive.Decoration s e) (timeout : ∀ n, Recursive.TimedOut d n) (n : Nat) :
    ¬ ∃ receipt terminal count, Traversal.Trace e.glob d.program e.plan
      (Traversal.AggregateEdge e.glob d.program e.plan) receipt (Recursive.root d n) terminal count := by
  intro trace
  exact Recursive.all_timeout_not_exhausted d timeout n ((Recursive.exhausted_iff_trace d n).mpr trace)

/-- No erased-input detector can distinguish these recursive annotations: the
full Source program, state, plan, knowledge and horizon are identical. The
missing data is the typed annotation (including decorated bodies/continuations). -/
theorem no_erased_detector {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    ¬ ∃ detect : (s : SourceProgram) → SourceExecution s → Nat → Prop,
      ∀ s e (d : Recursive.Decoration s e) n, detect s e n ↔ Recursive.Exhausted d n := by
  rintro ⟨detect, correct⟩
  have observed := (correct _ _ (loopDecoration G F state true) 12).mpr (loop_exhausted G F state)
  have legacy := (correct _ _ (Recursive.Decoration.legacy _ (loopInput G F state true)) 12).mp observed
  have lost := (Recursive.forget_none_iff_exhausted _ _).mpr legacy
  rw [Recursive.legacy_compatibility] at lost
  cases lost

end RecursiveControls

end Solidity.Examples.Lowering.Total.LoopExhaustionReference
