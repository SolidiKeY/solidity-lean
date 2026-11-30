import Solidity.Backend.Passes.Bytes.FullMachine.Accepted

/-! Independent byte observations approved by H3034/H3035. Finite observations
retain the entire state and exit; refusal is checked coverage refusal, not producer
failure. Divergence is an actual infinite trace, never exhausted finite fuel. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

inductive ByteObservation where
  | finite (final : State) (exit : Exit)
  | diverges
  | refused

/-- Observations depend only on bytes and their initial full machine state. -/
def ObservesBytes (bytes : List UInt8) (initial : State) : ByteObservation → Prop
  | .finite final exit => ∃ n, checkedAdvance n bytes initial = some (final, some exit)
  | .diverges => Diverges bytes initial
  | .refused => ∃ n, checkedAdvance n bytes initial = none

theorem observesBytes_finite_iff (bytes : List UInt8) (s t : State) (exit : Exit) :
    ObservesBytes bytes s (.finite t exit) ↔
      ∃ n, checkedAdvance n bytes s = some (t, some exit) := Iff.rfl

theorem observesBytes_diverges_iff (bytes : List UInt8) (s : State) :
    ObservesBytes bytes s .diverges ↔ Diverges bytes s := Iff.rfl

theorem observesBytes_refused_iff (bytes : List UInt8) (s : State) :
    ObservesBytes bytes s .refused ↔ ∃ n, checkedAdvance n bytes s = none := Iff.rfl

/-- Refusal, like a terminal exit, persists when the instruction budget grows. -/
theorem checkedAdvance_refusal_stable (bytes : List UInt8) (s : State) (n m : Nat)
    (refused : checkedAdvance n bytes s = none) :
    checkedAdvance (n + m) bytes s = none := by
  rw [checkedAdvance_add, refused]
  rfl

private theorem exit_not_refused (bytes : List UInt8) (s t : State) (exit : Exit)
    (n m : Nat) (finite : checkedAdvance n bytes s = some (t, some exit))
    (refused : checkedAdvance m bytes s = none) : False := by
  have a := checkedAdvance_exit_stable bytes s t n m exit finite
  have b := checkedAdvance_refusal_stable bytes s m n refused
  rw [Nat.add_comm m n, a] at b
  cases b

/-- The independent relation has at most one observation, including full state.
This does not assert that an accepted source program has been emitted correctly. -/
theorem observesBytes_unique (bytes : List UInt8) (s : State)
    (a b : ByteObservation) (left : ObservesBytes bytes s a)
    (right : ObservesBytes bytes s b) : a = b := by
  cases a with
  | finite t exit =>
    obtain ⟨n, hn⟩ := left
    cases b with
    | finite u other =>
      obtain ⟨m, hm⟩ := right
      have h := checkedExit_unique bytes s t u n m exit other hn hm
      cases Prod.mk.inj h with
      | intro state outcome =>
        cases state
        cases Option.some.inj outcome
        rfl
    | diverges => exact False.elim (not_diverges_of_exit bytes s t n exit hn right)
    | refused =>
      obtain ⟨m, hm⟩ := right
      exact False.elim (exit_not_refused bytes s t exit n m hn hm)
  | diverges =>
    cases b with
    | finite t exit =>
      obtain ⟨n, hn⟩ := right
      exact False.elim (not_diverges_of_exit bytes s t n exit hn left)
    | diverges => rfl
    | refused =>
      obtain ⟨n, hn⟩ := right
      exact False.elim (not_diverges_of_refusal bytes s n hn left)
  | refused =>
    obtain ⟨n, hn⟩ := left
    cases b with
    | finite t exit =>
      obtain ⟨m, hm⟩ := right
      exact False.elim (exit_not_refused bytes s t exit m n hm hn)
    | diverges => exact False.elim (not_diverges_of_refusal bytes s n hn right)
    | refused => rfl

/-- The original accepted scalar stage is observed with its original premises. -/
theorem accepted_observes_iff {ir : List Evm.Instr} {n : Nat}
    (accepted : Bytes.Accepted ir n) (s : State) (input output : Scalar.Stack)
    (height : input.length = n) (m : Evm.Machine)
    (stack : m.stack = Selection.irStack input) :
    Evm.run ir m = .ok { m with stack := Selection.irStack output } 0 ↔
      ObservesBytes accepted.bytes (s.withControl ⟨0, input⟩)
        (.finite (s.withControl ⟨accepted.finish, output⟩) (.completed (.success []))) :=
  accepted_checked_iff accepted s input output height m stack

#print axioms observesBytes_unique
#print axioms accepted_observes_iff
#print axioms checkedAdvance_refusal_stable

end Solidity.Backend.Passes.Bytes.FullMachine.V2
