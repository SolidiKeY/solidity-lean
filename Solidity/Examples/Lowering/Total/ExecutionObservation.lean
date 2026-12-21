import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Lowering.Total.ExecutionObservation

open Solidity.Source

/-- Empty Source code exhausts horizon zero without modifying its state. -/
theorem empty_timeout {E R M k Γ} (G : Glob E) (F : Fr) (nps : Nat)
    (ph : Option (Ph E)) (ls : Locals E.layout Γ) (st : Locals E.layout [] × St E)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (Source.ExecutionObservation.execute G F 0 nps ph
      (RItems.nil : RItems E R M k Γ Γ) ls st plan known).result =
      (.error .timeout, st) := rfl

/-- The same empty Source code succeeds at horizon one, with all locals and state. -/
theorem empty_success {E R M k Γ} (G : Glob E) (F : Fr) (nps : Nat)
    (ph : Option (Ph E)) (ls : Locals E.layout Γ) (st : Locals E.layout [] × St E)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (Source.ExecutionObservation.execute G F 1 nps ph
      (RItems.nil : RItems E R M k Γ Γ) ls st plan known).result =
      (.ok (.normal ls), st) := by
  rw [Source.ExecutionObservation.execute_result]
  rfl

/-- Revert payloads remain distinguishable in failure observations. -/
theorem revert_data {E Γ Δ} (st : Locals E.layout [] × St E) (a b : Roadmap.Bytes) :
    Source.ExecutionObservation.observe (E := E) (Γ := Γ) (Δ := Δ) (.error (.revert a), st) =
      Source.ExecutionObservation.observe (.error (.revert b), st) ↔ a = b := by
  simp only [Source.ExecutionObservation.observe_injective, Prod.mk.injEq,
    Except.error.injEq, Halt.revert.injEq, and_true]

/-- The actual intrinsic assumeFalse instruction exhausts; it does not diverge. -/
theorem assumeFalse_exhausted {C Γ} (s : State C Γ) :
    (Stmt.assumeFalse : Stmt C Γ Γ).run s = .error .exhausted := rfl

/-- Actual revert execution is retained as a failure, not success or divergence. -/
theorem observed_revert {C Γ} (s : State C Γ) :
    (Solidity.ExecutionObservation.execute
      (.cons .revert .nil : Prog C Γ Γ) s).result = .error .revert := rfl

/-- Actual exhaustion survives observation, with no divergence identification. -/
theorem observed_exhaustion {C Γ} (s : State C Γ) :
    Solidity.ExecutionObservation.Exhausted
      (Solidity.ExecutionObservation.execute (.cons .assumeFalse .nil : Prog C Γ Γ) s) ∧
    ¬ Solidity.ExecutionObservation.Diverges
      (Solidity.ExecutionObservation.execute (.cons .assumeFalse .nil : Prog C Γ Γ) s) :=
  ⟨rfl, Solidity.ExecutionObservation.exhausted_not_diverges rfl⟩

/-- Once empty Source code succeeds, all larger horizons preserve the whole snapshot. -/
theorem empty_later {E R M k Γ} (G : Glob E) (F : Fr) (nps m : Nat)
    (ph : Option (Ph E)) (ls : Locals E.layout Γ) (st : Locals E.layout [] × St E)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (later : 1 ≤ m) :
    Source.ExecutionObservation.execute G F m nps ph (RItems.nil : RItems E R M k Γ Γ)
      ls st plan known = Source.ExecutionObservation.execute G F 1 nps ph
        (RItems.nil : RItems E R M k Γ Γ) ls st plan known :=
  Source.ExecutionObservation.execute_stable G F 1 m nps ph .nil ls st plan known later
    (by intro h; cases h)

/-- The horizon-zero timeout of empty code is not an unresolved full execution. -/
theorem empty_resolves {E R M k Γ} (G : Glob E) (F : Fr) (nps : Nat)
    (ph : Option (Ph E)) (ls : Locals E.layout Γ) (st : Locals E.layout [] × St E)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    ¬ Source.ExecutionObservation.Unresolved (Source.ExecutionObservation.family
      (fun n => (execItems G F n nps ph (RItems.nil : RItems E R M k Γ Γ)
        ls plan known).run st)) := by
  intro h
  have bad := (Source.ExecutionObservation.unresolved_iff _).mp h 1
  cases bad

/-- Executed revert and resource exhaustion are observably different failures. -/
theorem failures_distinct {C Γ} (s : State C Γ) :
    Solidity.ExecutionObservation.execute (.cons .revert .nil : Prog C Γ Γ) s ≠
      Solidity.ExecutionObservation.execute (.cons .assumeFalse .nil : Prog C Γ Γ) s := by
  intro h
  have bad := Solidity.ExecutionObservation.observe_injective.mp h
  cases bad

open Solidity.Correctness.Lowering.Total

/-- The boundary exports recover both complete empty-program results, including
all Source state and the intrinsic heap-extension witness. -/
theorem boundary_empty {E R M k Γ C Δ}
    (e : SourceExecution ⟨E, R, M, k, Γ, Γ, .nil⟩) (t : State C Δ) :
    (Correctness.Lowering.Total.ExecutionObservation.source e 1).result =
        (.ok (.normal e.initial.1), (.nil, e.initial.2)) ∧
      (Correctness.Lowering.Total.ExecutionObservation.target ⟨Δ, .nil⟩ t).result =
        .ok ⟨t, List.prefix_refl _⟩ :=
  (Correctness.Lowering.Total.ExecutionObservation.relation_iff ⟨Δ, .nil⟩ e t 1
    (fun sr tr => sr = (.ok (.normal e.initial.1), (.nil, e.initial.2)) ∧
      tr = .ok ⟨t, List.prefix_refl _⟩)).mpr ⟨rfl, rfl⟩

/-- The consumer can recover the *whole* original V2 contract from the observed
form; neither backward refinement nor any coverage obligation is dropped. -/
example (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (b : SemanticBoundary) (i : RawSourceInterpretation) (decode : Request → Option SourceProgram)
    (original : LowerLoopsCorrectContract b i decode)
    (matching : Simulation.InitialMatching rel decode)
    (bound : ∀ (r : Request) o after parts (p : Blk r.contract r.context.ctx) s,
      decode r = some s → r.pipeline o after parts p →
      ∃ m m' emb, Simulation.Positional m ∧
        Correctness.Lowering.Total.ExecutionObservation.SimulatesAt rel s p m m' emb) :
    LowerLoopsCorrectContractV2 rel b i decode :=
  (Correctness.Lowering.Total.ExecutionObservation.contractV2_iff_observed rel b i decode).mpr
    ⟨original, matching, bound⟩

/-- The full-domain classification selects completion for empty Source code,
even though its horizon-zero observation is timeout. -/
theorem empty_classification {E R M k Γ} (G : Glob E) (F : Fr) (nps : Nat)
    (ph : Option (Ph E)) (ls : Locals E.layout Γ) (st : Locals E.layout [] × St E)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    ∃ n, ¬ Source.ExecutionObservation.TimedOut (Source.ExecutionObservation.family
      (fun fuel => (execItems G F fuel nps ph (RItems.nil : RItems E R M k Γ Γ)
        ls plan known).run st) n) :=
  (Source.ExecutionObservation.full_domain _).resolve_right
    (empty_resolves G F nps ph ls st plan known)

/-- Empty Source success projects to the unchanged legacy success policy. -/
theorem empty_legacy_policy {E R M k Γ}
    (e : SourceExecution ⟨E, R, M, k, Γ, Γ, .nil⟩) :
    (Observe.source _).observe e 1 e.result = Observe.silent (some (.success [])) := by
  rw [← Correctness.Lowering.Total.ExecutionObservation.source_policy]
  rfl

/-- The legacy policy drops exhaustion's completion tag while the new observation
retains the actual resource halt. This is a compatibility check, not faithfulness
of that old projection. -/
theorem exhaustion_legacy_projection {C Γ} (t : State C Γ) :
    let p : Blk C Γ := ⟨Γ, .cons .assumeFalse .nil⟩
    Solidity.ExecutionObservation.Exhausted
        (Correctness.Lowering.Total.ExecutionObservation.target p t) ∧
      (Observe.target p).observe t 0 (fun _ => p.2.run t) = Observe.silent none := by
  constructor
  · rfl
  · rw [← Correctness.Lowering.Total.ExecutionObservation.target_policy]
    rfl

/-- False annotation has the same erased empty input but no ordinary result.
This control forbids substituting execution of the erased program. -/
theorem false_nil_no_ordinary {E R M k Γ} (label : String)
    (e : AnnotationInputProposal.Env
      ⟨E, R, M, k, Γ, Γ, .assume label (.bool false) (.legacy .nil)⟩) :
    LoopExhaustionReference.forget (AnnotationInputProposal.execute
      ⟨E, R, M, k, Γ, Γ, .assume label (.bool false) (.legacy .nil)⟩ e 2) = none := by
  cases e with
  | mk G F nps ph initial plan known => cases known <;> rfl

/-- The actual successful annotated execution cannot match an actual revert.
The positive correspondence must not be satisfied by an arbitrary target. -/
theorem true_nil_revert_mismatch {E R M k Γ C Δ} (label : String)
    (e : AnnotationInputProposal.Env
      ⟨E, R, M, k, Γ, Γ, .assume label (.bool true) (.legacy .nil)⟩)
    (t : State C Δ) (rel : Simulation.StateRelation E C)
    (m : Lowering.V07.ContextMap Γ Δ) :
    ¬ ∃ ordinary, LoopExhaustionReference.forget (AnnotationInputProposal.execute
        ⟨E, R, M, k, Γ, Γ, .assume label (.bool true) (.legacy .nil)⟩ e 2) = some ordinary ∧
      Simulation.Final (s := ⟨E, R, M, k, Γ, Γ, .nil⟩) rel m m Thin.refl
        e.glob e.frame ordinary ((.cons .revert .nil : Prog C Δ Δ).run t) := by
  intro matched
  exact (AnnotationInputProposal.true_legacy_final_iff
    ⟨E, R, M, k, Γ, Γ, .nil⟩ label e 1 rel m m Thin.refl _).mp matched

/-- The same underlying Source inputs match ordinarily under a true annotation,
but have no ordinary projection under a false annotation with identical erasure. -/
theorem annotation_controls_matching {E R M k Γ C Δ} (label : String)
    (e : AnnotationInputProposal.Env
      ⟨E, R, M, k, Γ, Γ, .assume label (.bool true) (.legacy .nil)⟩)
    (t : State C Δ) (rel : Simulation.StateRelation E C)
    (m : Lowering.V07.ContextMap Γ Δ)
    (locals : m.Related (rel.val t.H) e.initial.1 t.env)
    (globals : rel.glob e.glob e.frame e.initial.2 t.glob) :
    (∃ ordinary, LoopExhaustionReference.forget (AnnotationInputProposal.execute
        ⟨E, R, M, k, Γ, Γ, .assume label (.bool true) (.legacy .nil)⟩ e 2) = some ordinary ∧
      Simulation.Final (s := ⟨E, R, M, k, Γ, Γ, .nil⟩) rel m m Thin.refl
        e.glob e.frame ordinary ((Prog.nil : Prog C Δ Δ).run t)) ∧
    LoopExhaustionReference.forget (AnnotationInputProposal.execute
      ⟨E, R, M, k, Γ, Γ, .assume label (.bool false) (.legacy .nil)⟩ e 2) = none :=
  ⟨AnnotationInputProposal.true_nil_final label e t rel m locals globals 0,
    false_nil_no_ordinary label e⟩

/-- Actual annotated `revert()` matches intrinsic revert and rejects intrinsic
success. The witness is fixed by execution, with no matching/admission premise. -/
theorem true_revert_matching_control {E R M k Γ C Δ} (label : String)
    (e : AnnotationInputProposal.Env ⟨E, R, M, k, Γ, Γ,
      .assume label (.bool true) (.legacy (.stmt (.expr (.builtin .revert .nil rfl)) .nil))⟩)
    (t : State C Δ) (rel : Simulation.StateRelation E C)
    (m : Lowering.V07.ContextMap Γ Δ) (n : Nat) :
    ∃ ordinary, LoopExhaustionReference.forget (AnnotationInputProposal.execute
        ⟨E, R, M, k, Γ, Γ,
          .assume label (.bool true) (.legacy (.stmt (.expr (.builtin .revert .nil rfl)) .nil))⟩
        e (n + 6)) = some ordinary ∧
      Simulation.Final (s := ⟨E, R, M, k, Γ, Γ, .stmt (.expr (.builtin .revert .nil rfl)) .nil⟩)
        rel m m Thin.refl e.glob e.frame ordinary ((.cons .revert .nil : Prog C Δ Δ).run t) ∧
      ¬ Simulation.Final (s := ⟨E, R, M, k, Γ, Γ, .stmt (.expr (.builtin .revert .nil rfl)) .nil⟩)
        rel m m Thin.refl e.glob e.frame ordinary ((.nil : Prog C Δ Δ).run t) := by
  rw [AnnotationInputProposal.true_revert_result, LoopExhaustionReference.forget_inject]
  exact ⟨_, rfl, Or.inl rfl, fun impossible => impossible⟩

open Source.SemanticsExamples in
/-- Nonempty Source code: `++x;`, with the normal exit retaining the new local. -/
def incrementSource : SourceProgram :=
  ⟨E0, [], false, .body, [uint], [uint],
    .stmt (.expr (.incDec true true (.local .here))) .nil⟩

open Source.SemanticsExamples in
def incrementInput : SourceExecution incrementSource :=
  ⟨G0 .legacy, F0, 0, none, (l1, s0), none, true⟩

open Source.SemanticsExamples in
/-- `assume(true); ++x;` retains the actual incremented local and full state;
changing only the annotation to false refuses before that mutation. -/
theorem true_wrapper_mutation_control :
    LoopExhaustionReference.forget (AnnotationInputProposal.execute
      ((LoopExhaustionReference.Program.ofSource incrementSource).assume "entry" (.bool true))
      incrementInput 9) =
        some (.ok (.normal (.cons (.int 2 (by decide)) .nil)), (.nil, s0)) ∧
    AnnotationInputProposal.execute
      ((LoopExhaustionReference.Program.ofSource incrementSource).assume "entry" (.bool false))
      incrementInput 9 =
        (.error (.refused ⟨[uint], ⟨[], "entry"⟩, .bool false, G0 .legacy, F0, 8,
          none, true, (l1, s0), (l1, s0), by rfl⟩), (.nil, s0)) := by
  constructor
  · rw [← AnnotationInputProposal.recursive_legacy_true_projection
      incrementSource "entry" incrementInput 8 [3] [4] [5] []]
    rfl
  · rfl

/-- Actual intrinsic exhaustion matches the reached false annotation, but
not the true annotation executing the same nonempty Source program. All
Source runtime inputs and the target execution are identical between cases. -/
theorem annotation_controls_exhaustion (spec : AnnotationInputProposal.Specification)
    {C Δ} (t : State C Δ) (rel : Simulation.StateRelation incrementSource.env C)
    (m : Lowering.V07.ContextMap incrementSource.before Δ) :
    ¬ AnnotationInputProposal.Matches spec
      ((LoopExhaustionReference.Program.ofSource incrementSource).assume "entry" (.bool true))
      rel m m Thin.refl incrementInput 9
      ((.cons .assumeFalse .nil : Prog C Δ Δ).run t) ∧
    AnnotationInputProposal.Matches spec
      ((LoopExhaustionReference.Program.ofSource incrementSource).assume "entry" (.bool false))
      rel m m Thin.refl incrementInput 9
      ((.cons .assumeFalse .nil : Prog C Δ Δ).run t) := by
  constructor
  · rw [show 9 = 8 + 1 from rfl, AnnotationInputProposal.true_legacy_matches_iff]
    change ¬ False
    exact id
  · change LoopExhaustionReference.Exhausted (AnnotationInputProposal.execute
      ((LoopExhaustionReference.Program.ofSource incrementSource).assume "entry" (.bool false))
      incrementInput 9)
    rw [true_wrapper_mutation_control.2]
    exact ⟨_, rfl⟩

open Source.SemanticsExamples in
/-- Source `data;` reads a bytes-calldata local, retaining its input context. -/
def calldataSource : SourceProgram :=
  ⟨E0, [], false, .body, [.bytes .calldata], [.bytes .calldata],
    .stmt (.expr (.local .here)) .nil⟩

open Source.SemanticsExamples in
def calldataInput : SourceExecution calldataSource :=
  ⟨G0 .legacy, F0, 0, none, (.cons (.cdRef rfl 0 0) .nil, s0), none, false⟩

open Source.SemanticsExamples in
/-- Reading `data;` with unknown calldata is stuck; changing only the actual
calldata-knowledge input completes normally with the same locals and state. -/
theorem calldata_knowledge_control (n : Nat) :
    calldataInput.result (n + 3) =
      (.error (.stuck "unsupported calldata observation"), (.nil, s0)) ∧
    ({calldataInput with calldataKnown := true} : SourceExecution calldataSource).result
      (n + 3) = (.ok (.normal calldataInput.initial.1), (.nil, s0)) := by
  constructor <;> rfl

/-- A true annotation does not turn the actual stuck `data;` run into any
matching target result. No Source input is excluded by this negative control. -/
theorem unknown_calldata_unmatched (spec : AnnotationInputProposal.Specification)
    (n : Nat) {C Γ Δ H} (rel : Simulation.StateRelation calldataSource.env C)
    (m : Lowering.V07.ContextMap calldataSource.before Γ)
    (m' : Lowering.V07.ContextMap calldataSource.after Δ) (emb : Thin Γ Δ)
    (tgt : TRes (Out C H Δ)) :
    ¬ AnnotationInputProposal.Matches spec
      ((LoopExhaustionReference.Program.ofSource calldataSource).assume "entry" (.bool true))
      rel m m' emb calldataInput (n + 4) tgt := by
  rw [show n + 4 = (n + 3) + 1 from rfl, AnnotationInputProposal.true_legacy_matches_iff,
    calldata_knowledge_control n |>.1]
  cases tgt <;> exact id

/-- Conditional bridge obstruction for `assume(true); data;`: if an actual
successful request is associated with this input, the unchanged contract
cannot be inhabited. Neither that association nor pipeline success is supplied
here; this does not justify excluding the input or changing the contract. -/
theorem calldata_association_obstruction (spec : AnnotationInputProposal.Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (b : SemanticBoundary) (i : RawSourceInterpretation) (decode : Request → Option SourceProgram)
    (r : Request) o after parts (p : Blk r.contract r.context.ctx)
    (associated : spec.associated r
      ((LoopExhaustionReference.Program.ofSource calldataSource).assume "entry" (.bool true)))
    (pipeline : r.pipeline o after parts p) :
    ¬ AnnotationInputProposal.ProposedContract spec rel b i decode := by
  intro contract
  obtain ⟨m, m', emb, t, N, _, _, _, matched⟩ :=
    contract.execution_witness r o after parts p _ associated pipeline calldataInput
  exact unknown_calldata_unmatched spec N _ m m' emb (p.2.run t)
    (by simpa only [Nat.add_comm] using matched 4)

open Source.SemanticsExamples in
/-- Actual Source `I(target).ping();`, retaining its external call/answer trace. -/
def eventSource : SourceProgram :=
  ⟨EB, [], false, .body, [.address false], [.address false], callOutBody.items⟩

open Source.SemanticsExamples in
def eventInput : SourceExecution eventSource :=
  ⟨GB answerOnly, FC, 0, none, (.cons (.address ext) .nil, sB), none, true⟩

open Source.SemanticsExamples in
/-- The actual external call completes and records its ordered call and answer,
including the target, value, selector payload and static flag. -/
theorem event_run_control :
    (eventInput.result 20).1 = .ok (.normal eventInput.initial.1) ∧
    (eventInput.result 20).2.2.events =
      [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none] := by
  constructor <;> rfl

open Source.SemanticsExamples in
/-- True annotation preserves the actual eventful result and full post-state
at all later horizons. The coarse reference observation remains visibly lossy;
this control does not select it as a faithful policy. -/
theorem annotated_event_control {m : Nat} (later : 21 ≤ m) :
    let a := (LoopExhaustionReference.Program.ofSource eventSource).assume "entry" (.bool true)
    LoopExhaustionReference.forget (AnnotationInputProposal.execute a eventInput m) =
      some (eventInput.result 20) ∧
    (LoopExhaustionReference.forget (AnnotationInputProposal.execute a eventInput m)).map
      (fun result => result.2.2.events) =
      some [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none] ∧
    (LoopExhaustionReference.observe a eventInput m).events ≠ (eventInput.result 20).2.2.events ∧
    ∀ n, ¬ LoopExhaustionReference.Exhausted (AnnotationInputProposal.execute a eventInput n) := by
  dsimp only
  have stable := AnnotationInputProposal.ordinary_stable
    ((LoopExhaustionReference.Program.ofSource eventSource).assume "entry" (.bool true)) eventInput
    (AnnotationInputProposal.true_legacy_forget eventSource "entry" eventInput 20)
    (by rw [event_run_control.1]; intro impossible; cases impossible) later
  refine ⟨stable, ?_, ?_, ?_⟩
  · rw [stable]
    exact congrArg some event_run_control.2
  · rw [event_run_control.2]
    intro impossible
    cases impossible
  · exact AnnotationInputProposal.ordinary_never_refused
      ((LoopExhaustionReference.Program.ofSource eventSource).assume "entry" (.bool true))
      eventInput stable (by rw [event_run_control.1]; intro impossible; cases impossible)

private def emptyScopeBefore : Correctness.Lowering.Checker.Snapshot := ⟨([], 0), {}⟩
private def emptyScopeRequest (unchecked : Bool) : Correctness.Lowering.Total.Request :=
  ⟨{ vars := [] }, ⟨.ofPrefixes "se" "sp" "ie" "mv", none, [],
    { funs := [], unchecked }, emptyScopeBefore⟩, none⟩
private def emptyScopeDecoded (unchecked : Bool) : SourceProgram :=
  ⟨(Source.Syn.unit (.cons (.contract false Decode.contractName .none .nil .nil) .nil)).env,
    [], false, ⟨false, unchecked⟩, [], [], .nil⟩

/-- Actual empty production/elaboration/placement succeeds in both arithmetic
scopes, using only the checked empty equations, without a totalization premise. -/
theorem emptyScope_pipeline (unchecked : Bool) :
    (emptyScopeRequest unchecked).pipeline
      ⟨[], emptyScopeBefore⟩ emptyScopeBefore [] ⟨[], .nil⟩ := by
  refine ⟨?_, ?_, rfl⟩
  · change (((lowerLoops none []).run _).run _).run _ = _
    unfold lowerLoops
    rw [lowerList.eq_def]
    rfl
  · change (((elabStmtsP _ []).run _).run _).run _ = _
    rw [elabStmtsP_nil]
    rfl

/-- The candidate retains the actual arithmetic scope on both empty inputs. -/
theorem emptyScope_decode_control (unchecked : Bool) :
    AnnotationInputProposal.decodeWithEmptyScope (emptyScopeRequest unchecked) =
      some (emptyScopeDecoded unchecked) := by
  cases unchecked with
  | false => exact AnnotationInputProposal.decodeWithEmptyScope_preserves rfl
  | true =>
    apply (AnnotationInputProposal.decodeWithEmptyScope_new (by rfl)).mpr
    exact ⟨rfl, _, [], rfl, rfl, rfl⟩

/-- The unchecked request genuinely succeeds despite the stage-1 decoding gap;
the separate candidate now decodes that exact request. -/
theorem unchecked_empty_repair :
    (emptyScopeRequest true).Succeeds ∧ Decode.decode (emptyScopeRequest true) = none ∧
    AnnotationInputProposal.decodeWithEmptyScope (emptyScopeRequest true) =
      some (emptyScopeDecoded true) :=
  ⟨⟨_, _, _, _, emptyScope_pipeline true⟩, rfl, emptyScope_decode_control true⟩

/-- Unsupported nonempty input is still a decoding gap, never reinterpreted
as empty or removed from the production domain. -/
theorem emptyScope_nonempty_gap (unchecked : Bool) :
    AnnotationInputProposal.decodeWithEmptyScope
      { emptyScopeRequest unchecked with input.raw := [.assumeFalse] } = none := by
  cases unchecked <;> rfl

/-- Callee/return/overflow metadata cannot enter the new fallback case. These
remain coverage obligations, not an admission restriction. -/
theorem emptyScope_metadata_gaps (callee : CalleeRequest) (mode : OFMode) :
    AnnotationInputProposal.decodeWithEmptyScope
      { emptyScopeRequest true with callee := some callee } = none ∧
    AnnotationInputProposal.decodeWithEmptyScope
      { emptyScopeRequest true with input.returnSlots := some [] } = none ∧
    AnnotationInputProposal.decodeWithEmptyScope
      { emptyScopeRequest true with input.scope.overflow := some mode } = none :=
  ⟨rfl, rfl, rfl⟩

/-- The placed empty pipeline and the decoded Source candidate have the
proved local correspondence in both arithmetic scopes. Related initial states
remain the simulation's premises, not an asserted initial-totality witness. -/
theorem emptyScope_pipeline_correspondence (unchecked : Bool)
    (spec : AnnotationInputProposal.Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (m : Lowering.V07.ContextMap [] []) :
    AnnotationInputProposal.decodeWithEmptyScope (emptyScopeRequest unchecked) =
      some (emptyScopeDecoded unchecked) ∧
    (emptyScopeRequest unchecked).pipeline
      ⟨[], emptyScopeBefore⟩ emptyScopeBefore [] ⟨[], .nil⟩ ∧
    AnnotationInputProposal.SimulatesAt spec rel
      (LoopExhaustionReference.Program.ofSource (emptyScopeDecoded unchecked))
      (⟨[], .nil⟩ : Blk (emptyScopeRequest unchecked).contract []) m m Thin.refl :=
  ⟨emptyScope_decode_control unchecked, emptyScope_pipeline unchecked,
    AnnotationInputProposal.emptyScopeSource_simulates (emptyScopeRequest unchecked)
      { env := (emptyScopeDecoded unchecked).env, scope := some Decode.contractName, locals := [] }
      [] spec rel m⟩

/-- The actual successful empty pipeline in either scope selects exactly its
Source-derived legacy input, independently of target results or runtime inputs. -/
theorem emptyScope_associated_pipeline (unchecked : Bool) :
    (emptyScopeRequest unchecked).pipeline
      ⟨[], emptyScopeBefore⟩ emptyScopeBefore [] ⟨[], .nil⟩ ∧
    AnnotationInputProposal.EmptyScopeAssociated (emptyScopeRequest unchecked)
      (LoopExhaustionReference.Program.ofSource (emptyScopeDecoded unchecked)) := by
  refine ⟨emptyScope_pipeline unchecked, rfl, ?_⟩
  exact ⟨{ env := (emptyScopeDecoded unchecked).env, scope := some Decode.contractName, locals := [] },
    [], rfl, rfl, rfl⟩

/-- All annotations associated with the successful empty fixture are exactly
the Source-selected one, not arbitrary equal-erasure annotations. -/
theorem emptyScope_associated_iff (unchecked : Bool) (a : AnnotationInputProposal.Input) :
    AnnotationInputProposal.EmptyScopeAssociated (emptyScopeRequest unchecked) a ↔
      a = LoopExhaustionReference.Program.ofSource (emptyScopeDecoded unchecked) := by
  constructor
  · intro ha
    exact ha.unique (emptyScope_associated_pipeline unchecked).2
  · rintro rfl
    exact (emptyScope_associated_pipeline unchecked).2

/-- Same erased empty syntax is insufficient: the actual selected input never
refuses, whereas inserting a false assumption is not associated. No runtime
input or finite horizon is removed, and this is not full-domain coverage. -/
theorem emptyScope_annotation_control (unchecked : Bool)
    (e : SourceExecution (emptyScopeDecoded unchecked)) (n : Nat) :
    let a := LoopExhaustionReference.Program.ofSource (emptyScopeDecoded unchecked)
    (a.assume "entry" (.bool false)).erase = a.erase ∧
    ¬ AnnotationInputProposal.EmptyScopeAssociated (emptyScopeRequest unchecked)
      (a.assume "entry" (.bool false)) ∧
    ¬ LoopExhaustionReference.Exhausted (AnnotationInputProposal.execute a e n) := by
  refine ⟨rfl, AnnotationInputProposal.emptyScopeAssociated_not_assume _ _ _ _, ?_⟩
  exact (emptyScope_associated_pipeline unchecked).2.never_refused e n

/-- The fallback decoder and the concrete partial association cover precisely
the same unchecked-empty result; this does not assert other request coverage. -/
theorem unchecked_empty_association_frontier :
    ∃ a, AnnotationInputProposal.EmptyScopeAssociated (emptyScopeRequest true) a ∧
      a.erase = emptyScopeDecoded true :=
  (AnnotationInputProposal.emptyScopeAssociated_new_iff (by rfl)).mpr
    (emptyScope_decode_control true)

/-- The selected empty fixture has actual production success and local
correspondence for EVERY associated annotation and actual placed pipeline.
Initial-state relations remain premises inside SimulatesAt, not assumed total. -/
theorem emptyScope_all_pipelines (unchecked : Bool)
    (spec : AnnotationInputProposal.Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C) :
    (emptyScopeRequest unchecked).Succeeds ∧
    ∀ a, AnnotationInputProposal.EmptyScopeAssociated (emptyScopeRequest unchecked) a →
      ∀ m : Lowering.V07.ContextMap a.erase.before (emptyScopeRequest unchecked).context.ctx,
        ∀ o after parts p, (emptyScopeRequest unchecked).pipeline o after parts p →
          ∃ m' emb, AnnotationInputProposal.SimulatesAt spec rel a p m m' emb := by
  refine ⟨⟨_, _, _, _, AnnotationInputProposal.empty_caller_pipeline
    (emptyScopeRequest unchecked) rfl rfl⟩, ?_⟩
  intro a selected m o after parts p pipeline
  exact selected.pipeline_simulates spec rel m pipeline

/-- Unsupported metadata is a real coverage gap even for successful empty
production. It may not be turned into a restriction of the admitted domain. -/
theorem emptyScope_successful_metadata_gap (mode : OFMode) :
    let r := { emptyScopeRequest true with input.returnSlots := some [], input.scope.overflow := some mode }
    r.Succeeds ∧ AnnotationInputProposal.decodeWithEmptyScope r = none ∧
      ∀ a, ¬ AnnotationInputProposal.EmptyScopeAssociated r a := by
  dsimp only
  refine ⟨⟨_, _, _, _, AnnotationInputProposal.empty_caller_pipeline _ rfl rfl⟩, rfl, ?_⟩
  intro a selected
  have impossible := selected.1
  cases impossible

/-- The prior selected annotation survives exactly in the additive decoder. -/
theorem emptyCaller_preserves_selection (unchecked : Bool) :
    AnnotationInputProposal.decodeEmptyCaller (emptyScopeRequest unchecked) =
      some (LoopExhaustionReference.Program.ofSource (emptyScopeDecoded unchecked)) :=
  (emptyScope_associated_pipeline unchecked).2.decodeEmptyCaller

/-- Actual empty caller success and annotated selection with arbitrary return
slots and overflow overrides, in both arithmetic scopes. -/
theorem emptyCaller_metadata_control (unchecked : Bool)
    (returns : Option (List String)) (overflow : Option OFMode) :
    let r := { emptyScopeRequest unchecked with input.returnSlots := returns, input.scope.overflow := overflow }
    r.Succeeds ∧ AnnotationInputProposal.decodeEmptyCaller r =
      some (LoopExhaustionReference.Program.ofSource (emptyScopeDecoded unchecked)) := by
  dsimp only
  exact ⟨⟨_, _, _, _, AnnotationInputProposal.empty_caller_pipeline _ rfl rfl⟩, rfl⟩

/-- The demonstrated successful metadata gap is covered by this DISTINCT
annotated decoder; the earlier decoder's failure remains unchanged. -/
theorem emptyCaller_repairs_metadata_gap (mode : OFMode) :
    let r := { emptyScopeRequest true with input.returnSlots := some [], input.scope.overflow := some mode }
    AnnotationInputProposal.decodeWithEmptyScope r = none ∧
      AnnotationInputProposal.decodeEmptyCaller r =
        some (LoopExhaustionReference.Program.ofSource (emptyScopeDecoded true)) :=
  ⟨(emptyScope_successful_metadata_gap mode).2.1,
    (emptyCaller_metadata_control true (some []) (some mode)).2⟩

/-- The new metadata case has local correspondence with EVERY actual pipeline
and cannot refuse at ANY horizon of ANY actual Source execution. Context maps
and related initial pairs still do not supply a totality or Bound certificate. -/
theorem emptyCaller_metadata_correspondence (unchecked : Bool)
    (returns : Option (List String)) (overflow : Option OFMode)
    (spec : AnnotationInputProposal.Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C) :
    let r := { emptyScopeRequest unchecked with input.returnSlots := returns, input.scope.overflow := overflow }
    let a := LoopExhaustionReference.Program.ofSource (emptyScopeDecoded unchecked)
    (∀ m : Lowering.V07.ContextMap a.erase.before r.context.ctx,
      ∀ o after parts p, r.pipeline o after parts p →
        ∃ m' emb, AnnotationInputProposal.SimulatesAt spec rel a p m m' emb) ∧
    ∀ (e : AnnotationInputProposal.Env a) n,
      ¬ LoopExhaustionReference.Exhausted (AnnotationInputProposal.execute a e n) := by
  have selected := (emptyCaller_metadata_control unchecked returns overflow).2
  exact ⟨fun m _ _ _ _ pipeline =>
    AnnotationInputProposal.decodeEmptyCaller_simulates selected spec rel m pipeline,
    AnnotationInputProposal.decodeEmptyCaller_never_refused selected⟩

private def emptyPrimitiveRequest : Request :=
  { emptyScopeRequest false with input.before.locals :=
      ([("flag", .val .bool 256 []), ("count", .val .uint 256 [])], 0) }
private def emptyPrimitiveSource : SourceProgram :=
  ⟨(emptyScopeDecoded false).env, [], false, ⟨false, false⟩,
    Source.Agreement.sourceContext [.bool, .uint],
    Source.Agreement.sourceContext [.bool, .uint], .nil⟩

/-- An actual empty caller with TWO differently typed locals is decoded and
successfully placed; this is not an empty-context map control. -/
theorem emptyPrimitive_selected :
    emptyPrimitiveRequest.Succeeds ∧
      AnnotationInputProposal.decodeEmptyCaller emptyPrimitiveRequest =
        some (LoopExhaustionReference.Program.ofSource emptyPrimitiveSource) :=
  ⟨⟨_, _, _, _, AnnotationInputProposal.empty_caller_pipeline _ rfl rfl⟩, rfl⟩

/-- For the actual bool/uint request, the SAME positional map supplies related
model locals for every Source value tuple and heap, then simulates every actual
pipeline under loopRel. No related global state or full InitialMatching follows. -/
theorem emptyPrimitive_positional_correspondence (spec : AnnotationInputProposal.Specification) :
    let a := LoopExhaustionReference.Program.ofSource emptyPrimitiveSource
    ∃ m : Lowering.V07.ContextMap a.erase.before emptyPrimitiveRequest.context.ctx,
      Simulation.Positional m ∧
      (∀ (H : HTy) (ls : Source.Locals a.env.layout a.before),
        ∃ env : TEnv emptyPrimitiveRequest.contract H emptyPrimitiveRequest.context.ctx,
          m.Related (Relation.val a.env emptyPrimitiveRequest.contract H) ls env) ∧
      ∀ o after parts p, emptyPrimitiveRequest.pipeline o after parts p →
        ∃ m' emb, AnnotationInputProposal.SimulatesAt spec loopRel a p m m' emb :=
  AnnotationInputProposal.decodeEmptyCaller_positional_pipelines emptyPrimitive_selected.2 spec

open Source.SemanticsExamples in
/-- The actual Source statement `x = 1`, independently of any decoder choice. -/
def staticWriteSource : SourceProgram :=
  ⟨EB, [], false, .body, [], [], .stmt (setX (lit 1)) .nil⟩

open Source.SemanticsExamples in
/-- All runtime inputs are fixed; the static flag is an actual execution input. -/
def staticWriteInput : SourceExecution staticWriteSource :=
  ⟨GB answerOnly, { FC with static := true }, 0, none, (.nil, sB), none, true⟩

/-- The complete Source storage assignment reverts on a static write and retains
its entire initial state. This is a runtime receipt, not a pipeline receipt. -/
theorem staticWrite_result :
    staticWriteInput.result 12 = (.error (.revert []), staticWriteInput.initial) := by
  rfl

private def writeContract : Contract := { vars := [("x", .prim .uint)] }
private def writeProgram : Prog writeContract [] [] :=
  .cons (.assign (.root "x" rfl) (.val (.simple (.lit 1 (by decide))))) .nil

/-- The intrinsic root assignment succeeds for every initial model state;
there is no static-frame input in this execution. -/
theorem rootWrite_success (t : State writeContract []) :
    ∃ out, writeProgram.run t = .ok out := by
  exact ⟨_, rfl⟩

/-- Actual static Source revert cannot match this successful intrinsic write,
regardless of the chosen state relation. No compiler or association witness
is asserted by this pair of execution receipts. -/
theorem staticWrite_unmatched (spec : AnnotationInputProposal.Specification)
    (t : State writeContract []) (rel : Simulation.StateRelation staticWriteSource.env writeContract)
    (m m' : Lowering.V07.ContextMap [] []) (emb : Thin [] []) (n : Nat) :
    ¬ AnnotationInputProposal.Matches spec
      ((LoopExhaustionReference.Program.ofSource staticWriteSource).assume "entry" (.bool true))
      rel m m' emb staticWriteInput (n + 13) (writeProgram.run t) := by
  rw [show n + 13 = (n + 12) + 1 by omega,
    AnnotationInputProposal.true_legacy_matches_iff]
  have stable := Source.ExecutionObservation.execute_stable
    staticWriteInput.glob staticWriteInput.frame 12 (n + 12)
    staticWriteInput.nps staticWriteInput.placeholder staticWriteSource.items
    staticWriteInput.initial.1 (.nil, staticWriteInput.initial.2)
    staticWriteInput.plan staticWriteInput.calldataKnown (by omega)
    (by intro h; cases h)
  obtain ⟨out, run⟩ := rootWrite_success t
  rw [run]
  have result : staticWriteInput.result (n + 12) = staticWriteInput.result 12 :=
    congrArg Source.ExecutionObservation.Observation.result stable
  rw [result, staticWrite_result]
  exact fun h => h

private def flagPart : Source.Syn (.part false) :=
  .stateVar (.elem .bool) none none none false "flag" .none
private def flagUnit : Source.Syn .unit :=
  .unit (.cons (.contract false Decode.contractName .none .nil (.cons flagPart .nil)) .nil)
private def flagDecl : Source.Decl :=
  ⟨.stateVar, "flag", some Decode.contractName, false, flagPart⟩

/-- The canonical decoder input is the plain request `flag = true`. -/
def flagRequest : Correctness.Lowering.Total.Request :=
  ⟨{ vars := [("flag", .prim .bool)] },
    ⟨.ofPrefixes "se" "sp" "ie" "mv", none, [.assign (.name "flag") (.bool true)],
      { funs := [] }, emptyScopeBefore⟩, none⟩

/-- Actual loop lowering preserves this non-loop assignment and both checker
state layers. Elaboration and placement are separate obligations. -/
theorem flag_production : flagRequest.success ⟨flagRequest.input.raw, emptyScopeBefore⟩ := by
  change (((lowerLoops none [.assign (.name "flag") (.bool true)]).run _).run _).run _ = _
  simp only [lowerLoops, lowerList.eq_def, lowerStmt.eq_def]
  rfl

/-- The resolved Source spelling retains the decoder's actual conversion. -/
def flagSource : SourceProgram :=
  ⟨flagUnit.env, [], false, .body, [], [],
    .stmt (.expr (.assign (.state flagDecl (by rfl) rfl)
      (.conv (.bool true) (.inl rfl)))) .nil⟩

/-- Actual decoding succeeds with this exact environment and resolved body. -/
theorem flag_decode : Decode.decode flagRequest = some flagSource := by rfl

private def flagRuntime : Source.Program flagSource.env where
  body _ := none
  consts _ := none
  inits _ := []
  ctor _ := none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := [Decode.contractName]

open Source.SemanticsExamples in
/-- The two executions differ only in the actual static-frame flag. -/
def flagInput (static : Bool) : SourceExecution flagSource :=
  ⟨⟨flagRuntime, .legacy, toyFixed, fun _ => word 0, fun _ _ => false,
      answerOnly, word 0⟩,
    { F0 with static }, 0, none, (.nil, Source.St.init flagSource.env), none, true⟩

/-- The decoded storage write reverts in a static frame with complete state unchanged. -/
theorem flag_static_result :
    (flagInput true).result 12 = (.error (.revert []), (flagInput true).initial) := by rfl

/-- Changing only the frame flag permits the actual decoded write and stores true. -/
theorem flag_ordinary_result :
    ∃ st, (flagInput false).result 12 = (.ok (.normal .nil), (.nil, st)) ∧
      (st.ex.world.accounts (flagInput false).frame.this).storage.read flagDecl.path =
        some (.bool true) := by
  exact ⟨_, rfl, rfl⟩

def flagTarget : Prog flagRequest.contract [] [] :=
  .cons (.assign (.root "flag" rfl) (.val (.simple (.bool true)))) .nil

/-- The corresponding intrinsic root write succeeds for every model state.
This execution equation does not assert a compiler pipeline receipt. -/
theorem flag_target_success (t : State flagRequest.contract []) :
    ∃ out, flagTarget.run t = .ok out := ⟨_, rfl⟩

/-- The actual canonical-decoded static execution cannot match the root write
under any relation at any sufficiently large horizon. -/
theorem flag_static_unmatched (spec : AnnotationInputProposal.Specification)
    (t : State flagRequest.contract []) (rel : Simulation.StateRelation flagSource.env flagRequest.contract)
    (m m' : Lowering.V07.ContextMap [] []) (emb : Thin [] []) (n : Nat) :
    ¬ AnnotationInputProposal.Matches spec
      ((LoopExhaustionReference.Program.ofSource flagSource).assume "entry" (.bool true))
      rel m m' emb (flagInput true) (n + 13) (flagTarget.run t) := by
  rw [show n + 13 = (n + 12) + 1 by omega,
    AnnotationInputProposal.true_legacy_matches_iff]
  have stable := Source.ExecutionObservation.execute_stable
    (flagInput true).glob (flagInput true).frame 12 (n + 12)
    (flagInput true).nps (flagInput true).placeholder flagSource.items
    (flagInput true).initial.1 (.nil, (flagInput true).initial.2)
    (flagInput true).plan (flagInput true).calldataKnown (by omega) (by intro h; cases h)
  obtain ⟨out, run⟩ := flag_target_success t
  rw [run]
  have result : (flagInput true).result (n + 12) = (flagInput true).result 12 :=
    congrArg Source.ExecutionObservation.Observation.result stable
  rw [result, flag_static_result]
  exact fun h => h

/-- A conditional obstruction tied to the actual decoded request. Neither
successful elaboration/placement nor association with this true annotation is
supplied; these premises must not be inferred from decoder/producer success. -/
theorem flag_association_obstruction (spec : AnnotationInputProposal.Specification)
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (b : SemanticBoundary) (i : RawSourceInterpretation) (decode : Request → Option SourceProgram)
    o after parts
    (associated : spec.associated flagRequest
      ((LoopExhaustionReference.Program.ofSource flagSource).assume "entry" (.bool true)))
    (pipeline : flagRequest.pipeline o after parts ⟨[], flagTarget⟩) :
    ¬ AnnotationInputProposal.ProposedContract spec rel b i decode := by
  intro contract
  obtain ⟨m, m', emb, t, N, _, _, _, matched⟩ :=
    contract.execution_witness flagRequest o after parts ⟨[], flagTarget⟩ _
      associated pipeline (flagInput true)
  exact flag_static_unmatched spec t _ m m' emb N
    (by simpa only [Nat.add_comm] using matched 13)

/-- The canonical storage write reverts with unchanged state for EVERY
Source execution in a static frame, including arbitrary plans and calldata knowledge. -/
theorem flag_static_result_all (e : SourceExecution flagSource)
    (static : e.frame.static = true) :
    e.result 12 = (.error (.revert []), e.initial) := by
  rcases e with ⟨⟨program, pipeline, fixed, balance, code, callee, time⟩,
    ⟨self, sender, value, isStatic, contract, checked, depth, cd⟩,
    nps, ph, ⟨locals, st⟩, plan, known⟩
  cases locals
  change isStatic = true at static
  subst isStatic
  cases pipeline <;> cases plan <;> cases known <;> rfl

/-- No horizon of this static write can produce any successful Source exit.
The argument retains complete observations and compares them at a common horizon. -/
theorem flag_static_no_success (e : SourceExecution flagSource)
    (static : e.frame.static = true) (n : Nat) (out) (after) :
    e.result n ≠ (.ok out, after) := by
  intro success
  have stable (k m : Nat) (le : k ≤ m) (done : (e.result k).1 ≠ .error .timeout) :
      e.result m = e.result k :=
    congrArg Source.ExecutionObservation.Observation.result
      (Source.ExecutionObservation.execute_stable e.glob e.frame k m e.nps e.placeholder
        flagSource.items e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown le done)
  have fromSuccess := stable n (max n 12) (Nat.le_max_left _ _)
    (by rw [success]; intro h; cases h)
  have fromRevert := stable 12 (max n 12) (Nat.le_max_right _ _)
    (by rw [flag_static_result_all e static]; intro h; cases h)
  rw [fromSuccess, success, flag_static_result_all e static] at fromRevert
  cases fromRevert

/-- The true annotation cannot make the static write match target success,
for arbitrary runtime inputs and every underlying Source horizon, including zero. -/
theorem flag_static_unmatched_all (spec : AnnotationInputProposal.Specification)
    (e : SourceExecution flagSource) (static : e.frame.static = true)
    (t : State flagRequest.contract []) (rel : Simulation.StateRelation flagSource.env flagRequest.contract)
    (m m' : Lowering.V07.ContextMap [] []) (emb : Thin [] []) (n : Nat) :
    ¬ AnnotationInputProposal.Matches spec
      ((LoopExhaustionReference.Program.ofSource flagSource).assume "entry" (.bool true))
      rel m m' emb e (n + 1) (flagTarget.run t) := by
  rw [AnnotationInputProposal.true_legacy_matches_iff]
  obtain ⟨out, run⟩ := flag_target_success t
  rw [run]
  cases observed : e.result n with
  | mk result after =>
    cases result with
    | ok value => exact (flag_static_no_success e static n value after observed).elim
    | error halt => cases halt <;> exact id

/-- An arbitrary entry guard cannot turn the static write into a successful
exit. Its actual post-state is retained; no guard-purity premise is used. -/
theorem flag_guard_no_success (e : SourceExecution flagSource)
    (static : e.frame.static = true) (label : String)
    (guard : Source.RExpr flagSource.env [] .bool) (n : Nat) (out) (after) :
    LoopExhaustionReference.execute
      ((LoopExhaustionReference.Program.ofSource flagSource).assume label guard) e n ≠
        (.ok out, after) := by
  cases n with
  | zero => intro h; cases h
  | succ n =>
    change LoopExhaustionReference.run e.glob e.frame (n + 1) e.nps e.placeholder
      (.assume label guard (.legacy flagSource.items)) e.initial.1 (.nil, e.initial.2)
      e.plan e.calldataKnown [] ≠ _
    cases observed : (LoopExhaustionReference.guardRun e.glob e.frame n guard
        e.plan e.calldataKnown).run (e.initial.1, e.initial.2) with
    | mk result next =>
      rcases next with ⟨nextLocals, nextState⟩
      cases result with
      | error why =>
        rw [LoopExhaustionReference.assume_failure e.glob e.frame n e.nps e.placeholder
          label guard (.legacy flagSource.items) e.initial.1 (.nil, e.initial.2)
          e.plan e.calldataKnown [] why (nextLocals, nextState) observed]
        intro h; cases h
      | ok accepted =>
        cases accepted with
        | false =>
          rw [LoopExhaustionReference.assume_false e.glob e.frame n e.nps e.placeholder
            label guard (.legacy flagSource.items) e.initial.1 (.nil, e.initial.2)
            e.plan e.calldataKnown [] (nextLocals, nextState) observed]
          intro h; cases h
        | true =>
          rw [LoopExhaustionReference.assume_true e.glob e.frame n e.nps e.placeholder
            label guard (.legacy flagSource.items) e.initial.1 (.nil, e.initial.2)
            e.plan e.calldataKnown [] (nextLocals, nextState) observed]
          change LoopExhaustionReference.inject
            (({ e with initial := (nextLocals, nextState) } : SourceExecution flagSource).result n) ≠ _
          intro h
          have forgotten := congrArg LoopExhaustionReference.forget h
          rw [LoopExhaustionReference.forget_inject] at forgotten
          exact flag_static_no_success { e with initial := (nextLocals, nextState) } static n out after
            (Option.some.inj forgotten)

/-- With every runtime input fixed, true reaches ordinary static revert while
false reaches genuine annotation exhaustion. Neither result is successful. -/
theorem flag_annotation_failure_control (e : SourceExecution flagSource)
    (static : e.frame.static = true) :
    LoopExhaustionReference.execute
      ((LoopExhaustionReference.Program.ofSource flagSource).assume "entry" (.bool true)) e 13 =
        LoopExhaustionReference.inject (.error (.revert []), e.initial) ∧
    LoopExhaustionReference.Exhausted (LoopExhaustionReference.execute
      ((LoopExhaustionReference.Program.ofSource flagSource).assume "entry" (.bool false)) e 13) := by
  constructor
  · exact (AnnotationInputProposal.true_legacy_result flagSource "entry" e 12).trans
      (congrArg LoopExhaustionReference.inject (flag_static_result_all e static))
  · apply LoopExhaustionReference.exhausted_mono
      ((LoopExhaustionReference.Program.ofSource flagSource).assume "entry" (.bool false))
      e (show 2 ≤ 13 by decide)
    change LoopExhaustionReference.Exhausted (LoopExhaustionReference.run e.glob e.frame 2
      e.nps e.placeholder (.assume "entry" (.bool false) (.legacy flagSource.items))
      e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown [])
    rw [LoopExhaustionReference.assume_false e.glob e.frame 1 e.nps e.placeholder
      "entry" (.bool false) (.legacy flagSource.items) e.initial.1 (.nil, e.initial.2)
      e.plan e.calldataKnown [] e.initial
      (LoopExhaustionReference.guardRun_bool e.glob e.frame false e.plan e.calldataKnown e.initial)]
    exact ⟨_, rfl⟩

/-- Every finite entry-guard prefix of the static storage write has no successful
exit, for all incoming locals, complete states, paths and horizons. -/
theorem flag_prefix_no_success (e : SourceExecution flagSource)
    (static : e.frame.static = true)
    (guards : List (String × Source.RExpr flagSource.env [] .bool)) :
    AnnotationInputProposal.NoSuccessfulRun e.glob e.frame e.nps e.placeholder
      (AnnotationInputProposal.guardPrefix guards (.legacy flagSource.items))
      e.plan e.calldataKnown := by
  apply AnnotationInputProposal.guardPrefix_no_success _ guards
  intro n locals state path out after
  rcases state with ⟨outer, st⟩
  cases outer
  change LoopExhaustionReference.inject
    (({ e with initial := (locals, st) } : SourceExecution flagSource).result n) ≠ _
  intro h
  have forgotten := congrArg LoopExhaustionReference.forget h
  rw [LoopExhaustionReference.forget_inject] at forgotten
  exact flag_static_no_success { e with initial := (locals, st) } static n out after
    (Option.some.inj forgotten)

/-- The selected finite prefix is retained as annotation syntax, in list order. -/
def flagPrefixed (guards : List (String × Source.RExpr flagSource.env [] .bool)) :
    LoopExhaustionReference.Program :=
  { LoopExhaustionReference.Program.ofSource flagSource with
    items := AnnotationInputProposal.guardPrefix guards (.legacy flagSource.items) }

/-- Entry annotations preserve this canonical Source program's exact erasure. -/
theorem flagPrefixed_erase (guards : List (String × Source.RExpr flagSource.env [] .bool)) :
    (flagPrefixed guards).erase = flagSource := by
  change SourceProgram.mk _ _ _ _ _ _
    (AnnotationInputProposal.guardPrefix guards (.legacy flagSource.items)).erase = _
  rw [AnnotationInputProposal.guardPrefix_erase]
  rfl

/-- Actual execution of any finite entry prefix cannot turn the static write
into success. Runtime inputs are unchanged, and no association is assumed. -/
theorem flagPrefixed_execute_no_success
    (guards : List (String × Source.RExpr flagSource.env [] .bool))
    (e : SourceExecution (flagPrefixed guards).erase) (static : e.frame.static = true)
    (n : Nat) (out) (after) :
    LoopExhaustionReference.execute (flagPrefixed guards) e n ≠ (.ok out, after) := by
  let base : SourceExecution flagSource :=
    ⟨e.glob, e.frame, e.nps, e.placeholder, e.initial, e.plan, e.calldataKnown⟩
  exact flag_prefix_no_success base static guards n e.initial.1 (.nil, e.initial.2) [] out after

/-- Actual static-write failure skips every annotated suffix, preserving the
ordinary revert and complete state rather than reaching a later refusal. -/
theorem flag_thenLegacy_result (e : SourceExecution flagSource)
    (static : e.frame.static = true) {Δ}
    (rest : LoopExhaustionReference.Items flagSource.env [] false .body [] Δ) :
    LoopExhaustionReference.run e.glob e.frame 13 e.nps e.placeholder
      (.thenLegacy flagSource.items rest) e.initial.1 (.nil, e.initial.2)
      e.plan e.calldataKnown [] =
        LoopExhaustionReference.inject (.error (.revert []), e.initial) :=
  AnnotationInputProposal.thenLegacy_failure e.glob e.frame 12 e.nps e.placeholder
    flagSource.items rest e.initial.1 (.nil, e.initial.2) e.initial e.plan e.calldataKnown []
    (.revert []) (flag_static_result_all e static)

/-- Effectful entry guards and arbitrary following annotations cannot make the
static write succeed. Every incoming state, horizon and successful exit remains quantified. -/
theorem flag_surrounded_no_success (e : SourceExecution flagSource)
    (static : e.frame.static = true)
    (guards : List (String × Source.RExpr flagSource.env [] .bool)) {Δ}
    (rest : LoopExhaustionReference.Items flagSource.env [] false .body [] Δ) :
    AnnotationInputProposal.NoSuccessfulRun e.glob e.frame e.nps e.placeholder
      (AnnotationInputProposal.guardPrefix guards (.thenLegacy flagSource.items rest))
      e.plan e.calldataKnown := by
  apply AnnotationInputProposal.guardPrefix_no_success _ guards
  apply AnnotationInputProposal.noSuccessfulRun_thenLegacy _ rest
  exact flag_prefix_no_success e static []

/-- Actual false-guard receipt reached after an empty legacy segment. Its
origin is the continuation edge, and every runtime field/state is retained. -/
def afterEmptyReceipt {E Γ} (G : Source.Glob E) (F : Source.Fr) (label : String)
    (locals : Source.Locals E.layout Γ) (state : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    LoopExhaustionReference.Refusal E :=
  ⟨Γ, ⟨[1], label⟩, .bool false, G, F, 1, plan, known,
    (locals, state.2), (locals, state.2),
    LoopExhaustionReference.guardRun_bool G F false plan known (locals, state.2)⟩

/-- Empty legacy execution really reaches the false annotation at horizon three.
The iff recovers the actual normal prefix, exact receipt and complete final state. -/
theorem empty_then_false_refusal {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr)
    (nps : Nat) (ph : Option (Source.Ph E)) (label : String)
    (rest : LoopExhaustionReference.Items E R M k Γ Δ)
    (locals : Source.Locals E.layout Γ) (state : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    LoopExhaustionReference.run G F 3 nps ph
      (.thenLegacy .nil (.assume label (.bool false) rest)) locals state plan known [] =
      (.error (.refused (afterEmptyReceipt G F label locals state plan known)), state) := by
  apply (AnnotationInputProposal.thenLegacy_refusal_iff G F 2 nps ph .nil
    (.assume label (.bool false) rest) locals state state plan known [] _).mpr
  refine ⟨locals, state, rfl, ?_⟩
  exact LoopExhaustionReference.assume_false G F 1 nps ph label (.bool false) rest
    locals state plan known [1] (locals, state.2)
    (LoopExhaustionReference.guardRun_bool G F false plan known (locals, state.2))

/-- At the preceding horizon the same execution times out while evaluating
its guard; timeout is not the refusal observed at horizon three. -/
theorem empty_then_false_timeout {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr)
    (nps : Nat) (ph : Option (Source.Ph E)) (label : String)
    (rest : LoopExhaustionReference.Items E R M k Γ Δ)
    (locals : Source.Locals E.layout Γ) (state : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    LoopExhaustionReference.run G F 2 nps ph
      (.thenLegacy .nil (.assume label (.bool false) rest)) locals state plan known [] =
      LoopExhaustionReference.inject (.error .timeout, state) := by
  cases known <;> rfl

/-- The creating false guard follows an empty legacy edge and an accepted guard. -/
def nestedSegmentReceipt {E Γ} (G : Source.Glob E) (F : Source.Fr) (label : String)
    (locals : Source.Locals E.layout Γ) (state : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    LoopExhaustionReference.Refusal E :=
  { afterEmptyReceipt G F label locals state plan known with origin := ⟨[1, 0], label⟩ }

/-- An actual nested trace exercises both continuation edge types. Every
runtime input and the complete intermediate/final states remain explicit. -/
theorem empty_true_false_trace {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr)
    (nps : Nat) (ph : Option (Source.Ph E)) (label : String)
    (rest : LoopExhaustionReference.Items E R M k Γ Δ)
    (locals : Source.Locals E.layout Γ) (state : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    AnnotationInputProposal.SegmentRefusalTrace G F nps ph plan known 4
      (.thenLegacy .nil (.assume "entry" (.bool true) (.assume label (.bool false) rest)))
      locals state [] (nestedSegmentReceipt G F label locals state plan known) state := by
  apply AnnotationInputProposal.SegmentRefusalTrace.legacy (next := locals) (middle := state)
  · rfl
  · apply AnnotationInputProposal.SegmentRefusalTrace.guard (after := (locals, state.2))
    · cases known <;> rfl
    · exact AnnotationInputProposal.SegmentRefusalTrace.leaf
        (LoopExhaustionReference.guardRun_bool G F false plan known (locals, state.2))

/-- Trace soundness recovers the actual complete refusal result, including the
nested origin [1,0] and terminal guard horizon one, from the concrete trace. -/
theorem empty_true_false_result {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr)
    (nps : Nat) (ph : Option (Source.Ph E)) (label : String)
    (rest : LoopExhaustionReference.Items E R M k Γ Δ)
    (locals : Source.Locals E.layout Γ) (state : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    LoopExhaustionReference.run G F 4 nps ph
      (.thenLegacy .nil (.assume "entry" (.bool true) (.assume label (.bool false) rest)))
      locals state plan known [] =
        (.error (.refused (nestedSegmentReceipt G F label locals state plan known)), state) :=
  (empty_true_false_trace G F nps ph label rest locals state plan known).sound

/-- A concrete annotation input retains the canonical body under two entry edges. -/
def flagNested (label : String) : AnnotationInputProposal.Input :=
  { LoopExhaustionReference.Program.ofSource flagSource with
    items := .thenLegacy .nil (.assume "entry" (.bool true)
      (.assume label (.bool false) (.legacy flagSource.items))) }

/-- The nested annotations preserve the exact canonical Source input. -/
theorem flagNested_erase (label : String) : (flagNested label).erase = flagSource := rfl

/-- Invert actual Input/Env execution through the public iff, then recover the
exact nested path and horizon accounting from the derived trace. -/
theorem flag_nested_boundary_control (label : String)
    (e : AnnotationInputProposal.Env (flagNested label)) :
    let receipt := nestedSegmentReceipt e.glob e.frame label e.initial.1
      (.nil, e.initial.2) e.plan e.calldataKnown
    AnnotationInputProposal.SegmentRefusalTrace e.glob e.frame e.nps e.placeholder
      e.plan e.calldataKnown 4 (flagNested label).items e.initial.1 (.nil, e.initial.2)
      [] receipt (.nil, e.initial.2) ∧
    ∃ trail, trail = [1, 0] ∧ receipt.origin.path = [] ++ trail ∧
      receipt.horizon + trail.length + 1 = 4 := by
  dsimp only
  have executed := empty_true_false_result e.glob e.frame e.nps e.placeholder label
    (.legacy flagSource.items) e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown
  have trace := (AnnotationInputProposal.execute_refusal_iff_segmentTrace
    (flagNested label) e 4 _ (.nil, e.initial.2)).mp executed
  refine ⟨trace, ?_⟩
  obtain ⟨trail, origin, fuel⟩ := trace.path_fuel
  refine ⟨trail, ?_, origin, fuel⟩
  simpa only [nestedSegmentReceipt, afterEmptyReceipt, List.nil_append] using origin.symm

/-- Equal labels do not identify an annotation: the path retains the exact guard. -/
theorem repeated_label_sites :
    AnnotationInputProposal.segmentAnnotationAt (flagNested "entry").items [1] =
      some ⟨[], "entry", .bool true⟩ ∧
    AnnotationInputProposal.segmentAnnotationAt (flagNested "entry").items [1, 0] =
      some ⟨[], "entry", .bool false⟩ := ⟨rfl, rfl⟩

/-- Invalid edge choices and the opaque legacy body contain no segment site. -/
theorem nested_invalid_sites :
    AnnotationInputProposal.segmentAnnotationAt (flagNested "entry").items [0] = none ∧
    AnnotationInputProposal.segmentAnnotationAt (flagNested "entry").items [1, 1] = none ∧
    AnnotationInputProposal.segmentAnnotationAt (flagNested "entry").items [1, 0, 0] = none :=
  ⟨rfl, rfl, rfl⟩

/-- Actual execution selects the false guard despite the repeated label. Lookup
alone does not assert reachability; this control supplies the execution receipt. -/
theorem nested_refusal_site (e : AnnotationInputProposal.Env (flagNested "entry")) :
    let receipt := nestedSegmentReceipt e.glob e.frame "entry" e.initial.1
      (.nil, e.initial.2) e.plan e.calldataKnown
    AnnotationInputProposal.segmentAnnotationAt (flagNested "entry").items
      receipt.origin.path = some ⟨receipt.ctx, receipt.origin.label, receipt.guard⟩ := by
  dsimp only
  apply AnnotationInputProposal.execute_refusal_annotation (flagNested "entry") e 4
    _ (.nil, e.initial.2)
  exact empty_true_false_result e.glob e.frame e.nps e.placeholder "entry"
    (.legacy flagSource.items) e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown

open Source.SemanticsExamples in
/-- The eventful call's complete terminal result and ordered call/answer are
retained together; earlier timeout horizons expose prefixes of this same trace. -/
theorem event_prefix_control (n : Nat) (le : n ≤ 20) :
    let observation := ExecutionObservation.source eventInput 20
    (Source.ExecutionObservation.completedPrefix observation).events =
      [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none] ∧
    (Source.ExecutionObservation.completedPrefix observation).final = some (eventInput.result 20) ∧
    (ExecutionObservation.source eventInput n).result.2.2.events <+:
      (Source.ExecutionObservation.completedPrefix observation).events := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Source.ExecutionObservation.completedPrefix_events]
    exact event_run_control.2
  · apply (Source.ExecutionObservation.completedPrefix_final_iff _ _).mpr
    refine ⟨?_, rfl⟩
    change (eventInput.result 20).1 ≠ .error .timeout
    rw [event_run_control.1]
    intro impossible
    cases impossible
  · exact (Source.ExecutionObservation.completedPrefix_consistent eventInput.glob eventInput.frame
      eventInput.nps eventInput.placeholder eventSource.items eventInput.initial.1
      (.nil, eventInput.initial.2) eventInput.plan eventInput.calldataKnown n 20 le).1

/-- Finite timeout retains the entire initial state in the lossless observation
and all existing events in its prefix; it does not invent a terminal outcome. -/
theorem empty_timeout_prefix {E : Source.Env} (G : Source.Glob E) (F : Source.Fr)
    (state : Source.St E) (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    let observation := Source.ExecutionObservation.execute G F 0 0 none
      (Source.RItems.nil : Source.RItems E [] false .body [] []) .nil (.nil, state) plan known
    observation.result = (.error .timeout, (.nil, state)) ∧
    (Source.ExecutionObservation.completedPrefix observation).events = state.events ∧
    (Source.ExecutionObservation.completedPrefix observation).final = none := by
  refine ⟨rfl, rfl, ?_⟩
  simp [Source.ExecutionObservation.completedPrefix, Source.ExecutionObservation.TimedOut,
    Source.ExecutionObservation.execute, Source.ExecutionObservation.observe, Source.execItems]
  rfl

/-- The actual eventful call followed by a Source-side false annotation. -/
def eventThenRefusal : AnnotationInputProposal.Input :=
  { LoopExhaustionReference.Program.ofSource eventSource with
    items := .thenLegacy eventSource.items (.assume "after-call" (.bool false) (.legacy .nil)) }

open Source.SemanticsExamples in
/-- Refusal retains the actual call/answer events. Every earlier annotated
horizon has a prefix of that same trace, including finite timeout horizons. -/
theorem event_refusal_prefix_control (n : Nat) (le : n ≤ 22) :
    LoopExhaustionReference.Exhausted (AnnotationInputProposal.execute eventThenRefusal eventInput 22) ∧
    (AnnotationInputProposal.execute eventThenRefusal eventInput 22).2.2.events =
      [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none] ∧
    (AnnotationInputProposal.execute eventThenRefusal eventInput n).2.2.events <+:
      (AnnotationInputProposal.execute eventThenRefusal eventInput 22).2.2.events := by
  refine ⟨?_, rfl, AnnotationInputProposal.execute_events_mono eventThenRefusal eventInput n 22 le⟩
  exact ⟨_, rfl⟩

/-- The same annotated input at zero horizon times out; refusal is not inferred
from a missing terminal observation or from the eventual event trace. -/
theorem event_refusal_zero_timeout :
    LoopExhaustionReference.TimedOut (AnnotationInputProposal.execute eventThenRefusal eventInput 0) ∧
    ¬ LoopExhaustionReference.Exhausted (AnnotationInputProposal.execute eventThenRefusal eventInput 0) := by
  refine ⟨rfl, ?_⟩
  exact LoopExhaustionReference.source_failure_not_exhausted .timeout _

open Source.SemanticsExamples in
/-- After actual refusal, consistency retains the whole semantic prefix, not
just its event list. The raw receipt may still carry a different horizon. -/
theorem event_refusal_prefix_stable (n : Nat) :
    let observed := fun m => AnnotationInputProposal.segmentPrefix
      (AnnotationInputProposal.execute eventThenRefusal eventInput m)
    observed (22 + n) = observed 22 ∧
    (∃ receipt, (observed 22).final = some (.error (.inr receipt),
      (AnnotationInputProposal.execute eventThenRefusal eventInput 22).2)) ∧
    (observed (22 + n)).events =
      [.call ext (word 0) (selOf "ping()") false, .answer (.success []) none] := by
  dsimp only
  obtain ⟨receipt, terminal⟩ := (AnnotationInputProposal.segmentPrefix_refusal_iff _).mpr
    (event_refusal_prefix_control 22 (Nat.le_refl 22)).1
  have stable := (AnnotationInputProposal.segmentPrefix_consistent eventThenRefusal eventInput
    22 (22 + n) (by omega)).final_eq terminal
  dsimp only at stable
  refine ⟨stable, ⟨receipt, terminal⟩, ?_⟩
  rw [stable, AnnotationInputProposal.segmentPrefix_events]
  exact (event_refusal_prefix_control 22 (Nat.le_refl 22)).2.1

/-- The same annotated execution's zero horizon has no terminal snapshot,
because it actually times out, not because it is classified as divergence. -/
theorem event_segmentPrefix_zero :
    (AnnotationInputProposal.segmentPrefix
      (AnnotationInputProposal.execute eventThenRefusal eventInput 0)).final = none :=
  (AnnotationInputProposal.segmentPrefix_none_iff _).mpr event_refusal_zero_timeout.1

open Source.SemanticsExamples in
/-- Actual unknown-calldata stuck remains a full terminal ordinary snapshot;
it is neither dropped like timeout nor relabeled as assumption refusal. -/
theorem calldata_stuck_segmentPrefix (n : Nat) :
    (AnnotationInputProposal.segmentPrefix (AnnotationInputProposal.execute
      (LoopExhaustionReference.Program.ofSource calldataSource) calldataInput (n + 3))).final =
      some (.error (.inl (.stuck "unsupported calldata observation")), (.nil, s0)) := by
  apply (AnnotationInputProposal.segmentPrefix_final_iff _ _).mpr
  unfold AnnotationInputProposal.execute
  rw [LoopExhaustionReference.execute_ofSource, (calldata_knowledge_control n).1]
  constructor
  · intro impossible
    cases impossible
  · rfl

/-- The actual eventful refusal has stable semantic prefixes but distinct raw
receipts at every greater horizon. Dropping the public horizon would therefore
make the new snapshot reconstruction theorem false. -/
theorem event_refusal_horizon_control (n : Nat) :
    AnnotationInputProposal.execute eventThenRefusal eventInput 22 ≠
      AnnotationInputProposal.execute eventThenRefusal eventInput (23 + n) ∧
    AnnotationInputProposal.segmentPrefix
        (AnnotationInputProposal.execute eventThenRefusal eventInput 22) =
      AnnotationInputProposal.segmentPrefix
        (AnnotationInputProposal.execute eventThenRefusal eventInput (23 + n)) := by
  refine ⟨AnnotationInputProposal.execute_refused_ne_of_horizon_ne _ _ _ _ _
    (event_refusal_prefix_control 22 (Nat.le_refl 22)).1 (by omega), ?_⟩
  have stable := (event_refusal_prefix_stable (n + 1)).1.symm
  simpa only [Nat.add_comm n 1, ← Nat.add_assoc] using stable

/-- At the same horizon the completed call/answer/refusal prefix recovers every
raw result field of any other actual execution, including the refusal fuel. -/
theorem event_refusal_prefix_recovers (other : AnnotationInputProposal.Env eventThenRefusal)
    (same : AnnotationInputProposal.segmentPrefix
        (AnnotationInputProposal.execute eventThenRefusal eventInput 22) =
      AnnotationInputProposal.segmentPrefix
        (AnnotationInputProposal.execute eventThenRefusal other 22)) :
    AnnotationInputProposal.execute eventThenRefusal eventInput 22 =
      AnnotationInputProposal.execute eventThenRefusal other 22 := by
  apply (AnnotationInputProposal.execute_segmentPrefix_eq_iff _ _ _ _ ?_).mp same
  intro timeout
  obtain ⟨receipt, refused⟩ := (event_refusal_prefix_control 22 (Nat.le_refl 22)).1
  unfold LoopExhaustionReference.TimedOut at timeout
  rw [refused] at timeout
  cases timeout

/-- Timeout is covered by the snapshot theorem itself: its full state is
retained even though the completed-prefix terminal is absent. -/
theorem event_timeout_snapshot_recovers (other : AnnotationInputProposal.Env eventThenRefusal)
    (same : LoopExhaustionReference.snapshot
        (AnnotationInputProposal.execute eventThenRefusal eventInput 0) =
      LoopExhaustionReference.snapshot
        (AnnotationInputProposal.execute eventThenRefusal other 0)) :
    AnnotationInputProposal.execute eventThenRefusal other 0 =
      AnnotationInputProposal.execute eventThenRefusal eventInput 0 :=
  ((AnnotationInputProposal.execute_snapshot_eq_iff _ _ _ _).mp same).symm


private def flagPrefixGuards : List (String × Source.RExpr flagSource.env [] .bool) :=
  [("store", .assign (.state flagDecl (by rfl) rfl) (.conv (.bool true) (.inl rfl))),
    ("refuse", .bool false)]

/-- The recursive prefix retains the exact decoded body under syntactic erasure,
even though its actual guards may mutate state or refuse execution. -/
theorem flag_prefix_recursive_erasure :
    (AnnotationInputProposal.recursiveGuardPrefix flagPrefixGuards flagSource.items).erase =
      flagSource.items := AnnotationInputProposal.recursiveGuardPrefix_erase _ _

private def flagPrefixSegment (static : Bool) (n : Nat) :=
  let e := flagInput static
  LoopExhaustionReference.run e.glob e.frame n e.nps e.placeholder
    (AnnotationInputProposal.guardPrefix flagPrefixGuards
      (.legacy (.nil : Source.RItems flagSource.env [] false .body [] [])))
    e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown []

open Source.AssumptionV2 in
private def flagPrefixRecursive (static : Bool) (n : Nat) :=
  let e := flagInput static
  ((family e.glob (Program.legacy e.glob.prog) e.plan n).items e.frame e.calldataKnown [] []
    e.nps none (AnnotationInputProposal.recursiveGuardPrefix flagPrefixGuards
      (.nil : Source.RItems flagSource.env [] false .body [] [])) e.initial.1).run (.nil, e.initial.2)

open Source.AssumptionV2 in
private theorem flagPrefix_views (static : Bool) (n : Nat) :
    (AM.forget (flagPrefixRecursive static n), (flagPrefixRecursive static n).2) =
      (LoopExhaustionReference.forget (flagPrefixSegment static n), (flagPrefixSegment static n).2) :=
  AnnotationInputProposal.guardPrefix_recursive_projection
    (flagInput static).glob (flagInput static).frame n 0 none none true flagPrefixGuards
    (.nil : Source.RItems flagSource.env [] false .body [] []) .nil
    (.nil, (flagInput static).initial.2) [] [] [] [] []

open Source.AssumptionV2 in
/-- Refusal after an actual storage-mutating guard retains that mutation in the
recursive result. Equality of forget projections alone could not establish it. -/
theorem flag_prefix_recursive_refusal_state :
    AM.forget (flagPrefixRecursive false 14) = none ∧
      ((flagPrefixRecursive false 14).2.2.ex.world.accounts (flagInput false).frame.this).storage.read
        flagDecl.path = some (.bool true) := by
  have projection := congrArg Prod.fst (flagPrefix_views false 14)
  have stateEq := congrArg Prod.snd (flagPrefix_views false 14)
  constructor
  · exact projection.trans (by rfl)
  · change ((flagPrefixRecursive false 14).2.2.ex.world.accounts _).storage.read _ = _
    rw [show (flagPrefixRecursive false 14).2 = (flagPrefixSegment false 14).2 from stateEq]
    rfl

open Source.AssumptionV2 in
/-- Flipping only the actual static frame makes the first guard revert, rather
than reaching the later false annotation, with the whole initial state kept. -/
theorem flag_prefix_recursive_static_failure :
    AM.forget (flagPrefixRecursive true 14) = some (.error (.revert []), (flagInput true).initial) :=
  (congrArg Prod.fst (flagPrefix_views true 14)).trans (by rfl)

open Source.AssumptionV2 in
/-- Horizon zero remains ordinary timeout, including its complete initial state. -/
theorem flag_prefix_recursive_timeout (static : Bool) :
    AM.forget (flagPrefixRecursive static 0) = some (.error .timeout, (flagInput static).initial) :=
  (congrArg Prod.fst (flagPrefix_views static 0)).trans (by rfl)

open Source.AssumptionV2 in
/-- Two accepted guards preserve the actual call/answer continuation and its
complete ordinary result at the common horizon in both execution models. -/
theorem event_prefix_recursive_success :
    AM.forget (((family eventInput.glob (Program.legacy eventInput.glob.prog) eventInput.plan 22).items
      eventInput.frame true [] [] 0 none
      (AnnotationInputProposal.recursiveGuardPrefix [("one", .bool true), ("two", .bool true)]
        eventSource.items) eventInput.initial.1).run (.nil, eventInput.initial.2)) =
      some (eventInput.result 20) := by
  have shared := AnnotationInputProposal.guardPrefix_recursive_projection eventInput.glob eventInput.frame
    22 0 none none true [("one", .bool true), ("two", .bool true)] eventSource.items
    eventInput.initial.1 (.nil, eventInput.initial.2) [] [] [] [] []
  exact (congrArg Prod.fst shared).trans (by rfl)

open Source.AssumptionV2 in
/-- The state-mutating prefix produces linked complete receipts, rather than
only equal refusal tags or erased observations. -/
theorem flag_prefix_refusal_link :
    ∃ segment recursive after,
      flagPrefixSegment false 14 = (.error (.refused segment), after) ∧
      flagPrefixRecursive false 14 = (.error (.refused recursive), after) ∧
      AnnotationInputProposal.PrefixReceiptLink (flagInput false).glob (flagInput false).frame
        0 none none true (.nil : Source.RItems flagSource.env [] false .body [] []) []
        14 flagPrefixGuards .nil (flagInput false).initial.2 [] [] segment recursive ∧
      segment.origin.path = [0] ∧ recursive.point.path = [1] := by
  obtain ⟨segment, after, refused⟩ : ∃ segment after,
      flagPrefixSegment false 14 = (.error (.refused segment), after) := ⟨_, _, rfl⟩
  obtain ⟨recursive, execution, linked⟩ := AnnotationInputProposal.guardPrefix_refusal_link
    (flagInput false).glob (flagInput false).frame 14 0 none none true flagPrefixGuards
    (.nil : Source.RItems flagSource.env [] false .body [] []) .nil
    (.nil, (flagInput false).initial.2) [] [] [] segment after refused
  have segmentPath : segment.origin.path = [0] := by cases refused; rfl
  have recursivePath : recursive.point.path = [1] := by
    cases linked with
    | here _ _ _ _ _ _ _ _ evaluated => cases evaluated
    | next _ tail =>
      cases tail with
      | here => rfl
      | next evaluated _ => cases evaluated
  exact ⟨segment, recursive, after, refused, execution, linked, segmentPath, recursivePath⟩

open Source.AssumptionV2 in
/-- Equal labels on distinct typed sites do not collapse the creation leaf:
the actual false guard and its still-unexecuted true continuation are retained. -/
theorem repeated_label_prefix_leaf (path : List Nat) (calls : List Source.Decl) :
    let e := flagInput false
    let rest : Source.RItems flagSource.env [] false .body [] [] := .nil
    let tail := AnnotationInputProposal.recursiveGuardPrefix [("same", .bool true)] rest
    let receipt : Refusal flagSource.env := ⟨[], Traversal.point e.glob e.plan e.frame true 0 none
      path calls (.items ⟨"same", .bool false⟩ tail), e.initial, e.initial⟩
    Traversal.Leaf e.glob (Program.legacy e.glob.prog) e.plan
      (Traversal.Config.of 2 (.items e.frame true path calls 0 none
        (.assume ⟨"same", .bool false⟩ tail) .nil) e.initial) receipt := by
  exact AnnotationInputProposal.recursive_guardPrefix_leaf
    (flagInput false).glob (flagInput false).frame 1 0 none none true ("same", .bool false)
    [("same", .bool true)] (.nil : Source.RItems flagSource.env [] false .body [] [])
    .nil (flagInput false).initial path calls (flagInput false).initial rfl

end Solidity.Examples.Lowering.Total.ExecutionObservation
