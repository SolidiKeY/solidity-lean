import Solidity.Evm.Machine

/-!
# Version 2 of the EVM machine's loop

Additive next to the frozen `Evm/Machine.lean`.

* `V2.loopRun` is one definition, a least fixed point, compiled from its own
  recursion. It carries no compiler override, and `V2.loopRun_eq` proves it
  equal to the frozen logical `Evm.loopRun` on every input, a loop no number of turns ends included.

No existing consumer uses it yet; `exec` and its importers are unchanged.
-/

namespace Solidity
namespace Evm

/-! ## The loop as one definition -/

namespace V2
open Lean.Order

/-- The loop in the flat order whose least element is `fault`. It is compiled
from this recursion, with no override attribute. -/
def loopFlat (rc rb : Machine → Out) (m : Machine) : FlatOrder Out.fault :=
  match loopTurn rc rb m with
  | .inl m' => loopFlat rc rb m'
  | .inr r => r
partial_fixpoint

/-- **A loop's outcome, version 2**: one definition for both readings. -/
def loopRun (rc rb : Machine → Out) (m : Machine) : Out := loopFlat rc rb m

/-- One turn either ends the loop or continues from the next machine. -/
theorem loopRun_turn (rc rb : Machine → Out) (m : Machine) :
    loopRun rc rb m = match loopTurn rc rb m with
      | .inl m' => loopRun rc rb m'
      | .inr r => r := by
  unfold loopRun
  rw [loopFlat]
  rfl

/-- A loop some number of turns ends has that outcome. -/
theorem loopRun_of_iterN {rc rb : Machine → Out} {n : Nat} {m : Machine} {r : Out}
    (h : loopIterN rc rb n m = .inr r) : loopRun rc rb m = r := by
  induction n generalizing m with
  | zero => cases h
  | succ n ih =>
    rw [loopRun_turn]
    simp only [loopIterN] at h
    split <;> rename_i heq <;> rw [heq] at h
    · exact ih h
    · exact Sum.inr.inj h

/-- The frozen logical loop is unchanged by one continuing turn. -/
theorem legacy_turn {rc rb : Machine → Out} {m m' : Machine}
    (h : loopTurn rc rb m = .inl m') : Evm.loopRun rc rb m = Evm.loopRun rc rb m' := by
  classical
  by_cases done : ∃ r n, loopIterN rc rb n m' = .inr r
  · obtain ⟨r, n, hn⟩ := done
    have hs : loopIterN rc rb (n + 1) m = .inr r := by
      simp only [loopIterN, h, hn]
    rw [Evm.loopRun_of_iterN hn, Evm.loopRun_of_iterN hs]
  · have done' : ¬ ∃ r n, loopIterN rc rb n m = .inr r := by
      rintro ⟨r, n, hn⟩
      cases n with
      | zero => cases hn
      | succ n =>
        simp only [loopIterN, h] at hn
        exact done ⟨r, n, hn⟩
    simp only [Evm.loopRun, done, done', dite_false]

/-- The fixed point never exceeds the frozen loop: it is `fault` or equal. -/
theorem loopFlat_approx (rc rb : Machine → Out) (m : Machine) :
    loopFlat rc rb m = Out.fault ∨ loopFlat rc rb m = Evm.loopRun rc rb m := by
  refine loopFlat.fixpoint_induct rc rb
    (fun f => ∀ m, f m = Out.fault ∨ f m = Evm.loopRun rc rb m) ?_ ?_ m
  · exact admissible_pi_apply
      (fun m (y : FlatOrder Out.fault) => y = Out.fault ∨ y = Evm.loopRun rc rb m)
      (fun m => admissible_flatOrder _ (Or.inl rfl))
  · intro f ih m
    dsimp only
    split <;> rename_i heq
    · rw [legacy_turn heq]
      exact ih _
    · exact Or.inr (Evm.loopRun_of_iterN (n := 1) (by simp only [loopIterN, heq])).symm

/-- **Version 2 equals the frozen logical loop on every input**, including a
loop no number of turns ends (`fault` in both). -/
theorem loopRun_eq (rc rb : Machine → Out) (m : Machine) :
    loopRun rc rb m = Evm.loopRun rc rb m := by
  classical
  by_cases done : ∃ r n, loopIterN rc rb n m = .inr r
  · obtain ⟨r, n, hn⟩ := done
    rw [loopRun_of_iterN hn, Evm.loopRun_of_iterN hn]
  · rcases loopFlat_approx rc rb m with h | h
    · simp only [loopRun, h, Evm.loopRun, done, dite_false]
    · exact h

-- `#guard` runs the version-2 loop: a condition leaving `0` ends it, the word popped.
#guard match loopRun (fun m => .ok { m with stack := [.val ⟨0, W_pos⟩] } 0)
    (fun _ => .fault) Machine.init with | .ok m 0 => m.stack.isEmpty | _ => false
example (m : Machine) (rb : Machine → Out) :
    Evm.loopRun (fun m => .ok { m with stack := [.val ⟨0, W_pos⟩] } 0) rb m =
      .ok { m with stack := [] } 0 :=
  (loopRun_eq _ _ _).symm.trans (loopRun_of_iterN (n := 1) rfl)

end V2

end Evm
end Solidity
