import Solidity.Evm.Machine

/-!
# Version 2 of the EVM machine's loop

Additive next to the frozen `Evm/Machine.lean`.

* `V2.loopRun` is one definition, a least fixed point, compiled from its own
  recursion. It carries no compiler override, and `V2.loopRun_eq` proves it
  equal to the frozen logical `Evm.loopRun` on every input, a loop no number of turns ends included.

`V2.execFix` runs code with that loop and equals the frozen `exec`
(`V2.execFix_eq`). No tool calls `execFix` yet; `exec` and its importers are unchanged.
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

/-! ## Code run with the version-2 loop -/

mutual

/-- One instruction, a loop run by `V2.loopRun`; every other instruction is the
frozen `Instr.step`. -/
def stepFix : Instr → Machine → Out
  | .loop c b, m => loopRun (fun m => execFix c 0 m) (fun m => execFix b 0 m) m
  | i, m => i.step m

/-- Run code with version-2 loops, skipping `k` instructions first. -/
def execFix : List Instr → Nat → Machine → Out
  | [], k, m => .ok m k
  | _ :: c, k + 1, m => execFix c k m
  | i :: c, 0, m => (stepFix i m).bind (fun m' k' => execFix c k' m')

end

mutual

/-- A version-2 step is the frozen step. -/
theorem stepFix_eq (i : Instr) (m : Machine) : stepFix i m = i.step m := by
  cases i with
  | loop c b =>
    have hc : (fun m => execFix c 0 m) = fun m => exec c 0 m := funext (execFix_eq c 0)
    have hb : (fun m => execFix b 0 m) = fun m => exec b 0 m := funext (execFix_eq b 0)
    rw [stepFix, hc, hb, loopRun_eq, Instr.step]
  | _ => first | rfl | simp only [stepFix]

/-- **Code run with version-2 loops is the frozen run**, on every code, pending
skip and machine: no compiled loop twin stands between this run and the kernel's. -/
theorem execFix_eq : (c : List Instr) → (k : Nat) → (m : Machine) → execFix c k m = exec c k m
  | [], _, _ => rfl
  | _ :: c, k + 1, m => by rw [execFix, exec, execFix_eq c k m]
  | i :: c, 0, m => by
    have h : (fun m' k' => execFix c k' m') = fun m' k' => exec c k' m' :=
      funext fun m' => funext fun k' => execFix_eq c k' m'
    rw [execFix, exec, stepFix_eq i m, h]

end

-- `#guard` runs compiled version-2 code: a loop whose condition holds a nested loop ends.
#guard match execFix
    [.loop [.loop [.push (.val ⟨0, W_pos⟩)] [], .push (.val ⟨0, W_pos⟩)] []] 0 Machine.init with
  | .ok m 0 => m.stack.isEmpty | _ => false
/-- A client running code from its first instruction with version-2 loops gets the frozen `run`. -/
example (c : List Instr) (m : Machine) : execFix c 0 m = Evm.run c m := execFix_eq c 0 m
example (m : Machine) (rb : Machine → Out) :
    Evm.loopRun (fun m => .ok { m with stack := [.val ⟨0, W_pos⟩] } 0) rb m =
      .ok { m with stack := [] } 0 :=
  (loopRun_eq _ _ _).symm.trans (loopRun_of_iterN (n := 1) rfl)

end V2

end Evm
end Solidity
