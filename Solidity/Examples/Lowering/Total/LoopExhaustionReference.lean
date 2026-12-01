import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Lowering.Total.LoopExhaustionReference

open Solidity.Roadmap Solidity.Correctness.Lowering.Total

/-- Empty Source code is an exact counterexample to classifying finite timeout
as terminal exhaustion. The SAME full execution input is used at both horizons,
including arbitrary initial state, runtime plan and calldata knowledge. The
complete timeout and successful snapshots are retained. This is not a genuine
exhaustion witness or a proof that every independent detector is impossible. -/
theorem empty_timeout_is_not_exhaustion {E R M k Γ O}
    (e : SourceExecution ⟨E, R, M, k, Γ, Γ, .nil⟩)
    (rich : Nat → Prefix Event O) (erase : O → Option Outcome)
    (consistent : Prefixes.Consistent rich)
    (projection : ∀ n,
      ((Observe.source _).observe e n e.result).final = (rich n).final.bind erase)
    (exhausted : O) (erased : erase exhausted = none) :
    e.result 0 = (.error .timeout, (.nil, e.initial.2)) ∧
    e.result 1 = (.ok (.normal e.initial.1), (.nil, e.initial.2)) ∧
    (rich 0).final ≠ some exhausted := by
  refine ⟨rfl, rfl, ?_⟩
  intro terminal
  have noFinal := Correctness.Lowering.Total.LoopExhaustionReference.projected_terminal_no_later_final
    rich (fun n => (Observe.source _).observe e n e.result) erase consistent projection
    erased (show 0 ≤ 1 by decide) terminal
  have completed : ((Observe.source _).observe e 1 e.result).final = some (.success []) := rfl
  rw [completed] at noFinal
  cases noFinal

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
  cases known : e.calldataKnown <;>
    simp only [execute, Program.assume, Program.ofSource, run, known, guardRun,
      Source.evalE, Source.getV, literalReceipt] <;> rfl

/-- A false guard is an exhaustion witness, not merely an arbitrary predicate. -/
theorem false_assumption_exhausted (s : SourceProgram) (e : SourceExecution s) (label : String) :
    Exhausted (execute ((Program.ofSource s).assume label (.bool false)) e 2) :=
  ⟨literalReceipt s e label, congrArg Prod.fst (false_assumption_result s e label)⟩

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
      (.ok (.normal .nil), (.nil, emptyInput.initial.2)) := rfl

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
      inject (.error (.revert (Source.panicData .arithmetic)), (.nil, overflowInput.initial.2)) := rfl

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

end Solidity.Examples.Lowering.Total.LoopExhaustionReference
