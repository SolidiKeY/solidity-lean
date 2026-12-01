import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Lowering.Total.LoopExhaustionReference

open Solidity.Roadmap Solidity.Correctness.Lowering.Total

open Correctness.Lowering.Total.LoopExhaustionReference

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
  ⟨G0 .legacy, F0, 0, none, (.nil, Source.St.init E0), none, true⟩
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
/-- Exact H4019-domain erasure collision: same full old input and horizon,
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
  ⟨G0 .legacy, F0, 0, none, (l255, Source.St.init E0), none, true⟩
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

end Solidity.Examples.Lowering.Total.LoopExhaustionReference
