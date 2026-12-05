import Solidity.Backend.Passes.Bytes.FullMachine.NegatedCheck
import Solidity.Backend.Passes.Bytes.FullMachine.CheckSuccess
import Solidity.Backend.Passes.Bytes.FullMachine.ObservationPrefix
import Solidity.Backend.Passes.Bytes.FullMachine.SourceIntrinsic
import Solidity.Backend.Passes.Bytes.FullMachine.JumpFailure
import Solidity.Backend.Passes.Bytes.FullMachine.CheckedDivergence

/-!
# Byte exit observations and source-intrinsic outcomes, in both directions

Prerequisite for `Solidity.Goals.compilerTotal` (bxa-full-machine-model, H1606/H1611).
`ExitView` is a projection of the unchanged `ByteObservation`: success keeps its
output and reached state; a revert or fault keeps its payload and the ENTRY
state (rollback), never the reached diagnostic state. An exhausted instruction
budget is not a view. `sourceExit` is the exit the original typed result
prescribes; its failure tag is the existing `Failure.inputOfResult`.

Coverage boundary (nothing is narrowed to obtain a proof):
* `CheckFragment.exit_iff`, `CheckFragment.source_iff`: the static require/assert
  fragment with empty continuation; the entry word representing the evaluated
  source condition is an explicit premise, as in `CheckFragmentSource`.
* `CheckFragment.false_exit_iff`: the failing arm with any continuation.
* `NegatedCheck.exit_iff`: the compiled nonliteral condition, no such premise.
* `accepted_exit_iff`, `accepted_source_exit_iff`: the v1 scalar `Bytes.Accepted`
  stage against the intrinsic outcome, and against the source outcome when the
  accepted code is that of a `Compilation` under its original `Input`.
Not covered: conditions whose evaluation halts, nonempty successful
continuations, returned data, `revertWith` producers, source `diverge` and
`exhausted` (`sourceExit` is `none` there; no byte view is claimed for them),
and any compiled program outside the modules above.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- What a caller sees of a byte observation. Failure restores the entry state. -/
inductive ExitView where
  | success (output : List UInt8) (final : State)
  | reverted (payload : List UInt8) (restored : State)
  | fault (restored : State)
  | diverges
  | refused

/-- Total projection of every observation; only failures forget reached state. -/
def exitView (entry : State) : ByteObservation → ExitView
  | .finite final (.completed (.success output)) => .success output final
  | .finite _ (.completed (.revert payload)) => .reverted payload entry
  | .finite _ .fault => .fault entry
  | .diverges => .diverges
  | .refused => .refused

/-- The exit view of the independent byte semantics; no new execution rule. -/
def ObservesExit (bytes : List UInt8) (entry : State) (view : ExitView) : Prop :=
  ∃ observation, ObservesBytes bytes entry observation ∧ exitView entry observation = view

theorem observesExit_exists (bytes : List UInt8) (entry : State) :
    ∃ view, ObservesExit bytes entry view := by
  obtain ⟨observation, actual⟩ := observesBytes_exists bytes entry
  exact ⟨_, observation, actual, rfl⟩

theorem observesExit_unique (bytes : List UInt8) (entry : State) (a b : ExitView)
    (left : ObservesExit bytes entry a) (right : ObservesExit bytes entry b) : a = b := by
  obtain ⟨x, hx, rfl⟩ := left
  obtain ⟨y, hy, rfl⟩ := right
  rw [observesBytes_unique bytes entry x y hx hy]

/-- When every observation is one known observation, so is every exit view. -/
theorem observesExit_of_all (bytes : List UInt8) (entry : State) (only : ByteObservation)
    (all : ∀ observation, ObservesBytes bytes entry observation ↔ observation = only)
    (view : ExitView) : ObservesExit bytes entry view ↔ exitView entry only = view := by
  constructor
  · rintro ⟨observation, actual, rfl⟩
    rw [(all observation).mp actual]
  · exact fun same => ⟨only, (all only).mpr rfl, same⟩

/-- Success retains the exact output and the complete reached state. -/
theorem observesExit_success_iff (bytes : List UInt8) (entry final : State)
    (output : List UInt8) : ObservesExit bytes entry (.success output final) ↔
      ObservesBytes bytes entry (.finite final (.completed (.success output))) := by
  constructor
  · rintro ⟨observation, actual, same⟩
    cases observation with
    | finite t exit =>
      cases exit with
      | completed outcome => cases outcome <;> cases same; exact actual
      | fault => cases same
    | diverges => cases same
    | refused => cases same
  · exact fun actual => ⟨_, actual, rfl⟩

/-- Rollback: a revert shows its exact payload and the entry state, whatever
state the emitter reached; the reached state is existentially forgotten. -/
theorem observesExit_reverted_iff (bytes : List UInt8) (entry restored : State)
    (payload : List UInt8) : ObservesExit bytes entry (.reverted payload restored) ↔
      restored = entry ∧ ∃ reached,
        ObservesBytes bytes entry (.finite reached (.completed (.revert payload))) := by
  constructor
  · rintro ⟨observation, actual, same⟩
    cases observation with
    | finite t exit =>
      cases exit with
      | completed outcome => cases outcome <;> cases same; exact ⟨rfl, t, actual⟩
      | fault => cases same
    | diverges => cases same
    | refused => cases same
  · rintro ⟨rfl, reached, actual⟩
    exact ⟨_, actual, rfl⟩

/-- A fault is a finite exit with rollback; it is neither revert data nor divergence. -/
theorem observesExit_fault_iff (bytes : List UInt8) (entry restored : State) :
    ObservesExit bytes entry (.fault restored) ↔
      restored = entry ∧ ∃ reached n, checkedAdvance n bytes entry = some (reached, some .fault) := by
  constructor
  · rintro ⟨observation, actual, same⟩
    cases observation with
    | finite t exit =>
      cases exit with
      | completed outcome => cases outcome <;> cases same
      | fault => cases same; exact ⟨rfl, t, actual⟩
    | diverges => cases same
    | refused => cases same
  · rintro ⟨rfl, reached, actual⟩
    exact ⟨.finite reached .fault, actual, rfl⟩

/-- The diverging view is the actual infinite trace: unbounded raw continuation
with every reached stack within capacity (`CheckedDivergence`), never a budget. -/
theorem observesExit_diverges_iff (bytes : List UInt8) (entry : State) :
    ObservesExit bytes entry .diverges ↔ ContinuesForever bytes entry ∧
      ∀ n t, advance n bytes entry = some (t, none) → t.data.stack.length ≤ 1024 := by
  rw [← diverges_iff_bounded_raw]
  constructor
  · rintro ⟨observation, actual, same⟩
    cases observation with
    | finite t exit =>
      cases exit with
      | completed outcome => cases outcome <;> cases same
      | fault => cases same
    | diverges => exact actual
    | refused => cases same
  · exact fun actual => ⟨.diverges, actual, rfl⟩

/-- Exhausting one budget decides no exit: the view is whatever the reached
state goes on to show, and a later failure still restores the ORIGINAL entry. -/
theorem observesExit_of_exhausted (bytes : List UInt8) (entry reached : State) (budget : Nat)
    (exhausted : checkedAdvance budget bytes entry = some (reached, none)) (view : ExitView) :
    ObservesExit bytes entry view ↔
      ∃ observation, ObservesBytes bytes reached observation ∧
        exitView entry observation = view := by
  constructor
  · rintro ⟨observation, actual, same⟩
    exact ⟨observation,
      (observesBytes_prefix_iff bytes entry reached budget exhausted observation).mp actual, same⟩
  · rintro ⟨observation, actual, same⟩
    exact ⟨observation,
      (observesBytes_prefix_iff bytes entry reached budget exhausted observation).mpr actual, same⟩

/-- Exhaustion is not divergence: any finite exit refutes the diverging view,
however many budgets were exhausted before it. -/
theorem exhausted_not_diverges (bytes : List UInt8) (entry final : State) (exit : Exit)
    (finite : ObservesBytes bytes entry (.finite final exit)) :
    ¬ ObservesExit bytes entry .diverges := by
  rintro ⟨observation, actual, same⟩
  cases observesBytes_unique bytes entry _ _ actual finite
  cases exit with
  | completed outcome => cases outcome <;> cases same
  | fault => cases same

/-- A supported entry instruction with an exact `JumpFailure` cause (capacity,
operand underflow, taken invalid jump) shows the fault view at the entry state. -/
theorem observesExit_fault_of_cause (code : List UInt8) (i : Instr) (rest : List UInt8)
    (s : State) (inside : s.pc < code.length)
    (fetched : Creation.fetch (code.drop s.pc) = some (i, rest))
    (support : supported i = true) (nonstop : i ≠ .op .STOP)
    (cause : ¬ s.data.stack.length ≤ 1024 ∨
      (s.data.stack.length < operands i ∨ invalidJump code i s.data.stack = true) ∨
      ∃ t outcome, effect code i s = some (t, outcome) ∧ ¬ t.data.stack.length ≤ 1024)
    (view : ExitView) : ObservesExit code s view ↔ view = .fault s := by
  have step : checkedAdvance 1 code s = some (s, some .fault) := by
    rw [checkedAdvance, runFor_one, checkedStep_fetch code s i rest inside fetched]
    exact (checked_fault_causes code i s support nonstop).mpr cause
  have actual : ObservesExit code s (.fault s) := ⟨.finite s .fault, ⟨1, step⟩, rfl⟩
  exact ⟨fun h => observesExit_unique code s _ _ h actual, fun h => h ▸ actual⟩

/-- The exit prescribed by the original typed result. `commit` represents a
successful source output as a byte state; failures restore `entry`. Source
divergence and exhaustion prescribe no finite exit and are not identified. -/
def sourceExit {α : Type} (encodeReturn : α → List UInt8) (commit : α → State)
    (entry : State) : TRes α → Option ExitView
  | .ok a => some (.success (encodeReturn a) (commit a))
  | .error .revert => some (.reverted [] entry)
  | .error .panic => some (.reverted (Semantics.encodePanic 1) entry)
  | .error (.revertWith d) => some (.reverted d entry)
  | .error .diverge | .error .exhausted => none

/-- Failure views carry exactly the existing source-derived tag and its bytes. -/
theorem sourceExit_failure_tag {α : Type} (encodeReturn : α → List UInt8)
    (commit : α → State) (entry : State) (halt : THalt) :
    sourceExit encodeReturn commit entry (.error halt) =
      (Failure.inputOfResult (.error halt)).map fun tag => .reverted tag.bytes entry := by
  cases halt <;> rfl

/-- Coverage boundary of the source side, exactly. -/
theorem sourceExit_none_iff {α : Type} (encodeReturn : α → List UInt8)
    (commit : α → State) (entry : State) (result : TRes α) :
    sourceExit encodeReturn commit entry result = none ↔
      result = .error .diverge ∨ result = .error .exhausted := by
  cases result with
  | ok a => simp [sourceExit]
  | error halt => cases halt <;> simp [sourceExit]

namespace CheckFragment

/-- The source failure tag selected statically by the check kind. -/
def halt (assertion : Bool) : THalt := if assertion then .panic else .revert

/-- The original singleton check halts with exactly its own tag. -/
theorem source_false (assertion : Bool) {C : Contract} {Γ : Ctx}
    (condition : Val C Γ .bool) (σ : Solidity.State C Γ)
    (evaluated : condition.evalT σ = .ok false) :
    (source assertion condition).run σ = .error (halt assertion) := by
  cases assertion with
  | false =>
    have stops : (Solidity.Stmt.require condition).run σ = .error .revert :=
      Failure.require_false_intrinsic condition σ evaluated
    exact Evm.Memory.Loops.source_cons_halt (P := .nil) stops
  | true =>
    have stops : (Solidity.Stmt.assert condition).run σ = .error .panic :=
      Failure.assert_false_intrinsic condition σ evaluated
    exact Evm.Memory.Loops.source_cons_halt (P := .nil) stops

/-- Failing arm, any continuation: every exit view is the source-prescribed one,
with the exact payload and the entry state restored over the emitter's writes. -/
theorem false_exit_iff (assertion : Bool) {C : Contract} {Γ : Ctx}
    (condition : Val C Γ .bool) (σ : Solidity.State C Γ)
    (evaluated : condition.evalT σ = .ok false)
    (encodeReturn : Solidity.Out C σ.H Γ → List UInt8)
    (commit : Solidity.Out C σ.H Γ → State)
    (suffix : Program) (tail : Scalar.Stack) (s : State)
    (capacity : tail.length + 2 ≤ 1024) (view : ExitView) :
    ObservesExit (encode (artifact assertion suffix).code) (s.withControl ⟨0, 0 :: tail⟩) view ↔
      sourceExit encodeReturn commit (s.withControl ⟨0, 0 :: tail⟩)
        ((source assertion condition).run σ) = some view := by
  obtain ⟨_, _, all⟩ := false_observes_iff assertion suffix tail s capacity
  rw [observesExit_of_all _ _ _ all, source_false assertion condition σ evaluated]
  cases assertion <;> exact ⟨fun h => congrArg some h, fun h => Option.some.inj h⟩

/-- Both arms, both directions: with the entry word representing the evaluated
source condition, the byte exit views are exactly the source-prescribed exit. -/
theorem exit_iff (assertion : Bool) {C : Contract} {Γ : Ctx}
    (condition : Val C Γ .bool) (σ : Solidity.State C Γ) (value : Bool)
    (evaluated : condition.evalT σ = .ok value)
    (encodeReturn : Solidity.Out C σ.H Γ → List UInt8)
    (silent : encodeReturn ⟨σ, List.prefix_refl _⟩ = [])
    (word : Scalar.Word) (represents : word = 0 ↔ value = false)
    (tail : Scalar.Stack) (s : State) (capacity : tail.length + 2 ≤ 1024) (view : ExitView) :
    ObservesExit (encode (artifact assertion []).code) (s.withControl ⟨0, word :: tail⟩) view ↔
      sourceExit encodeReturn (fun _ => s.withControl ⟨destination assertion + 1, tail⟩)
        (s.withControl ⟨0, word :: tail⟩) ((source assertion condition).run σ) = some view := by
  cases value with
  | false =>
    cases represents.mpr rfl
    exact false_exit_iff assertion condition σ evaluated encodeReturn _ [] tail s capacity view
  | true =>
    have nonzero : word ≠ 0 := fun zero => Bool.noConfusion (represents.mp zero)
    rw [observesExit_of_all _ _ _
      (true_observes_iff assertion word nonzero tail s capacity),
      source_true assertion condition σ evaluated]
    simp only [sourceExit, silent, exitView, Option.some.injEq]

/-- The reverse reading: the byte exit view alone decides the exact source
result, tag included, under the same premises as `exit_iff`. -/
theorem source_iff (assertion : Bool) {C : Contract} {Γ : Ctx}
    (condition : Val C Γ .bool) (σ : Solidity.State C Γ) (value : Bool)
    (evaluated : condition.evalT σ = .ok value)
    (word : Scalar.Word) (represents : word = 0 ↔ value = false)
    (tail : Scalar.Stack) (s : State) (capacity : tail.length + 2 ≤ 1024) :
    ((source assertion condition).run σ = .error (halt assertion) ↔
      ObservesExit (encode (artifact assertion []).code) (s.withControl ⟨0, word :: tail⟩)
        (.reverted (input assertion).bytes (s.withControl ⟨0, word :: tail⟩))) ∧
    ((source assertion condition).run σ = .ok ⟨σ, List.prefix_refl _⟩ ↔
      ObservesExit (encode (artifact assertion []).code) (s.withControl ⟨0, word :: tail⟩)
        (.success [] (s.withControl ⟨destination assertion + 1, tail⟩))) := by
  have exact := exit_iff assertion condition σ value evaluated (fun _ => []) rfl
    word represents tail s capacity
  cases value with
  | false =>
    have run := source_false assertion condition σ evaluated
    simp only [exact, run, true_iff, reduceCtorEq, false_iff]
    cases assertion <;> simp [sourceExit, halt, input, Failure.Input.bytes]
  | true =>
    have run := source_true assertion condition σ evaluated
    simp only [exact, run, true_iff, reduceCtorEq, false_iff]
    simp [sourceExit]

end CheckFragment

/-- The compiled nonliteral condition needs no representation premise: every
exit view of the assembled bytes is the exit its original source prescribes. -/
theorem NegatedCheck.exit_iff (assertion : Bool) {C : Contract} {Γ : Ctx}
    (σ : Solidity.State C Γ) (encodeReturn : Solidity.Out C σ.H Γ → List UInt8)
    (commit : Solidity.Out C σ.H Γ → State)
    (suffix : Program) (tail : Scalar.Stack) (s : State)
    (capacity : tail.length + 2 ≤ 1024) (view : ExitView) :
    ObservesExit (encode (NegatedCheck.artifact assertion suffix).code)
        (s.withControl ⟨0, tail⟩) view ↔
      sourceExit encodeReturn commit (s.withControl ⟨0, tail⟩)
        ((CheckFragment.source assertion
          (.unop .not rfl rfl (.simple (.bool true)))).run σ) = some view := by
  obtain ⟨_, _, all⟩ := NegatedCheck.observes_iff assertion suffix tail s capacity
  rw [observesExit_of_all _ _ _ all,
    CheckFragment.source_false assertion _ σ (Scalar.negatedTrue_source σ)]
  cases assertion <;> exact ⟨fun h => congrArg some h, fun h => Option.some.inj h⟩

/-- Accepted scalar stage: the exit views are exactly intrinsic success with its
output stack; the view decides the intrinsic result and conversely. -/
theorem accepted_exit_iff {ir : List Evm.Instr} {n : Nat}
    (accepted : Bytes.Accepted ir n) (s : State) (input : Scalar.Stack)
    (height : input.length = n) (m : Evm.Machine)
    (stack : m.stack = Selection.irStack input) (view : ExitView) :
    ObservesExit accepted.bytes (s.withControl ⟨0, input⟩) view ↔
      ∃ output, Evm.run ir m = .ok { m with stack := Selection.irStack output } 0 ∧
        view = .success [] (s.withControl ⟨accepted.finish, output⟩) := by
  constructor
  · intro observed
    obtain ⟨output, run⟩ := accepted.never_faults input height m stack
    have actual := (accepted_observes_iff accepted s input output height m stack).mp run
    exact ⟨output, run, observesExit_unique _ _ _ _ observed ⟨_, actual, rfl⟩⟩
  · rintro ⟨output, run, rfl⟩
    exact ⟨_, (accepted_observes_iff accepted s input output height m stack).mp run, rfl⟩

/-- Source, intrinsic and byte outcomes together, when accepted scalar code is
the code of a compilation under its ORIGINAL `Input`: the byte exit is success
exactly with a successful source result. Whether a given compilation's code is
scalar-accepted is a premise here, not a claim. -/
theorem accepted_source_exit_iff {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame n : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {σ : Solidity.State C Γ} {m : Evm.Machine} (entry : r.Input L frame base σ m)
    (accepted : Bytes.Accepted r.code n) (s : State) (input : Scalar.Stack)
    (height : input.length = n) (stack : m.stack = Selection.irStack input)
    (view : ExitView) :
    ObservesExit accepted.bytes (s.withControl ⟨0, input⟩) view ↔
      ∃ o output, (observe P σ r.code m).source = .ok o ∧
        (observe P σ r.code m).intrinsic =
          .ok { m with stack := Selection.irStack output } 0 ∧
        view = .success [] (s.withControl ⟨accepted.finish, output⟩) := by
  rw [accepted_exit_iff accepted s input height m stack view]
  constructor
  · rintro ⟨output, run, same⟩
    rcases r.correct_exact entry with ⟨o, _, source, _⟩ | ⟨_, other⟩ | ⟨_, other⟩
    · exact ⟨o, output, source, run, same⟩
    · rw [run] at other; cases other
    · rw [run] at other; cases other
  · rintro ⟨_, output, _, run, same⟩
    exact ⟨output, run, same⟩

#print axioms observesExit_exists
#print axioms observesExit_unique
#print axioms observesExit_success_iff
#print axioms observesExit_reverted_iff
#print axioms observesExit_fault_iff
#print axioms observesExit_diverges_iff
#print axioms observesExit_of_exhausted
#print axioms exhausted_not_diverges
#print axioms observesExit_fault_of_cause
#print axioms sourceExit_failure_tag
#print axioms sourceExit_none_iff
#print axioms CheckFragment.false_exit_iff
#print axioms CheckFragment.exit_iff
#print axioms CheckFragment.source_iff
#print axioms NegatedCheck.exit_iff
#print axioms accepted_exit_iff
#print axioms accepted_source_exit_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2
