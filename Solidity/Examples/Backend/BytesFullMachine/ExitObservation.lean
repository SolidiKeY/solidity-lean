import Solidity.Backend.Passes.Bytes.FullMachine.ExitObservation

/-! Checks and negative controls for the byte exit views. Each control is a
wrong tag, payload, restored state or exit kind that the unchanged byte
semantics never shows; none restricts the observations or accepted programs. -/
namespace Solidity.Examples.Backend.BytesFullMachine.ExitObservation
open Solidity.Backend
open Backend.Passes.Bytes.FullMachine
open Backend.Passes.Bytes.FullMachine.V2

def contract : Contract := { vars := [] }
def initial : Solidity.State contract [] := Solidity.State.init contract
def falsum : Val contract [] .bool := .simple (.bool false)
def verum : Val contract [] .bool := .simple (.bool true)

/-- A literal false `require`, from PC 0 with no premise on the condition word:
every exit view is the empty revert at the entry. -/
example (tail : Scalar.Stack) (s : V2.State) (capacity : tail.length + 2 ≤ 1024)
    (view : ExitView) :
    ObservesExit (encode (SymbolicCheck.artifact false false []).code)
        (s.withControl ⟨0, tail⟩) view ↔ view = .reverted [] (s.withControl ⟨0, tail⟩) := by
  rw [SymbolicCheck.exit_iff false false initial (fun _ => []) rfl tail s capacity view]
  exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩

/-- A literal true `assert` from PC 0: the only view is empty success. -/
example (tail : Scalar.Stack) (s : V2.State) (capacity : tail.length + 2 ≤ 1024)
    (view : ExitView) :
    ObservesExit (encode (SymbolicCheck.artifact true true []).code)
        (s.withControl ⟨0, tail⟩) view ↔ view = .success []
          (s.withControl ⟨SymbolicCheck.target true true [] + 1, tail⟩) := by
  rw [SymbolicCheck.exit_iff true true initial (fun _ => []) rfl tail s capacity view]
  exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩

/-- Tag control: a failing `require` never shows the assert Panic(1) payload,
and a failing `assert` never shows the empty revert. -/
theorem wrong_tag_unobserved (assertion : Bool) (tail : Scalar.Stack) (s : V2.State)
    (capacity : tail.length + 2 ≤ 1024) (restored : V2.State) :
    ¬ ObservesExit (encode (CheckFragment.artifact assertion []).code)
      (s.withControl ⟨0, 0 :: tail⟩)
      (.reverted (CheckFragment.input (!assertion)).bytes restored) := by
  rw [CheckFragment.exit_iff assertion falsum initial false rfl (fun _ => []) rfl 0
    (by simp) tail s capacity, CheckFragment.source_false assertion falsum initial rfl]
  intro same
  cases assertion
  · injection Option.some.inj same with payload _
    exact absurd ((congrArg List.length payload).trans (CheckFragment.input_length true))
      (by decide)
  · injection Option.some.inj same with payload _
    exact absurd (((CheckFragment.input_length true).symm.trans
      (congrArg List.length payload)).trans (CheckFragment.input_length false)) (by decide)

/-- Rollback control (definitional for the view): no bytes ever show a revert
view with a state other than the entry. -/
theorem unrestored_unobserved (bytes : List UInt8) (entry restored : V2.State)
    (payload : List UInt8) (different : restored ≠ entry) :
    ¬ ObservesExit bytes entry (.reverted payload restored) :=
  fun observed => different ((observesExit_reverted_iff bytes entry restored payload).mp observed).1

/-- Success control: a true check is observed as success and never as failure. -/
theorem true_never_fails (assertion : Bool) (word : Scalar.Word) (nonzero : word ≠ 0)
    (tail : Scalar.Stack) (s : V2.State) (capacity : tail.length + 2 ≤ 1024)
    (payload : List UInt8) (restored : V2.State) :
    ¬ ObservesExit (encode (CheckFragment.artifact assertion []).code)
      (s.withControl ⟨0, word :: tail⟩) (.reverted payload restored) := by
  rw [CheckFragment.exit_iff assertion verum initial true rfl (fun _ => []) rfl word
    ⟨fun zero => absurd zero nonzero, fun h => Bool.noConfusion h⟩ tail s capacity,
    CheckFragment.source_true assertion verum initial rfl]
  simp [sourceExit]

/-- Exhaustion is not divergence: budget 2 of a true check is exhausted with no
exit, yet the diverging view is never observed; four steps complete. -/
theorem exhausted_then_success (assertion : Bool) (word : Scalar.Word) (nonzero : word ≠ 0)
    (tail : Scalar.Stack) (s : V2.State) (capacity : tail.length + 2 ≤ 1024) :
    (∃ reached, checkedAdvance 2 (encode (CheckFragment.artifact assertion []).code)
      (s.withControl ⟨0, word :: tail⟩) = some (reached, none)) ∧
    ¬ ObservesExit (encode (CheckFragment.artifact assertion []).code)
      (s.withControl ⟨0, word :: tail⟩) .diverges :=
  ⟨⟨_, CheckFragment.entry assertion [] word tail s capacity⟩,
    finite_not_diverges _ _ _ _
      ⟨4, CheckFragment.true_trace assertion word nonzero tail s capacity⟩⟩

/-- The compiled `!true` condition: a closed program whose only exit view is
the source-selected payload at the restored entry, for any continuation. -/
example (assertion : Bool) (suffix : Program) (tail : Scalar.Stack) (s : V2.State)
    (capacity : tail.length + 2 ≤ 1024) (view : ExitView) :
    ObservesExit (encode (NegatedCheck.artifact assertion suffix).code)
        (s.withControl ⟨0, tail⟩) view ↔
      view = .reverted (CheckFragment.input assertion).bytes (s.withControl ⟨0, tail⟩) := by
  rw [NegatedCheck.exit_iff assertion initial (fun _ => []) (fun _ => s) suffix tail s
    capacity view, CheckFragment.source_false assertion _ initial (Scalar.negatedTrue_source _)]
  cases assertion <;> exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩

/-- Fault control: ADD on an empty stack is operand underflow, so its only view
is the fault at the entry state: not revert data, divergence or refusal. -/
example (s : V2.State) (view : ExitView) :
    ObservesExit (encode [.op .ADD]) (s.withControl ⟨0, []⟩) view ↔
      view = .fault (s.withControl ⟨0, []⟩) :=
  observesExit_fault_of_cause _ (.op .ADD) [] _ (by show 0 < _; decide) rfl rfl (by decide)
    (.inr (.inl (.inl (by show 0 < _; decide)))) view

/-- Source divergence and exhaustion are distinct constructors; neither
prescribes an exit, so no byte view is claimed for either (boundary, not a link). -/
example (entry : V2.State) :
    (Except.error THalt.diverge : TRes Unit) ≠ .error .exhausted ∧
    sourceExit (fun _ => []) (fun _ => entry) entry (.error .diverge : TRes Unit) = none ∧
    sourceExit (fun _ => []) (fun _ => entry) entry (.error .exhausted : TRes Unit) = none :=
  ⟨(fun same => by cases same), rfl, rfl⟩

#print axioms wrong_tag_unobserved
#print axioms unrestored_unobserved
#print axioms true_never_fails
#print axioms exhausted_then_success

end Solidity.Examples.Backend.BytesFullMachine.ExitObservation
