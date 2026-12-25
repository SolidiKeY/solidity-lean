import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Charge
import Solidity.Correctness.Elab.KnotStable.ReceiverPushDecreases

/-! `ReceiverPushBounds` is satisfiable, at every output relation: `cost` meets all inequalities,
so every `f(args).push(a);` decreases with no premise. This is consistency only, not `rankV3`.
`potential_getter` checks the getter inequality alone, at the landed `potential`. -/
namespace Solidity.Examples.ElabTotal.ReceiverPushDecreases
open Semantics ElabV2 ElabAgree.StmtArmConditional ElabAgree.ReceiverPushDecreases
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)
open ElabKnotLaws.RankPotential

/-- Call statements cost one, every other request nothing. -/
def cost : Call → ElabScope → Nat
  | .stmt (.call _ _), _ => 1
  | _, _ => 0

/-- Hoisting never requests a call statement. -/
theorem request_free {C : Contract} {R e i} (h : Requests C R e i) (sc) : 0 = cost i sc := by
  induction h with
  | operand _ _ ih => exact ih
  | generated g => cases g <;> first | rfl | (
      rename_i h; simp only [powerBlock, List.mem_cons] at h
      rcases h with rfl | rfl | rfl | h <;> first | rfl | cases h)
  | _ => rfl

theorem cost_bounds (C : Contract) [FreshNames] (R) : ReceiverPushBounds C R cost where
  first _ _ _ sc _ _ _ _ _ _ _ request := request_free request sc ▸ Nat.one_pos
  late _ _ _ _ _ _ _ := Nat.one_pos
  getter _ _ _ _ _ _ _ _ _ _ _ _ := Nat.one_pos
  pushed _ _ _ sc _ _ _ _ _ _ _ _ _ request := request_free request sc ▸ Nat.one_pos

/-- Every receiver-return push at the concrete cost, with the trivial output relation. -/
theorem cost_selected (C : Contract) [FreshNames] (f args a sc st memo) :
    StmtSelectedDecreasesAt C cost (.call (.field (.call f args) "push") [a]) sc st memo :=
  receiverPush (cost_bounds C fun _ _ => True) (fun _ _ _ _ => trivial) f args a sc st memo

/-- **The getter inequality at the landed `potential`**, where the passes leave the receiver no
heavier than it was written, as in `potential_ownBounds`. -/
theorem potential_getter {C : Contract} {sc f args a r b g as b'}
    (low : weight C r ≤ weight C (.call f args)) (h : Received (Within C) b r g as b') :
    potential C (getterCall g as) sc < potential C (.stmt (pushOn (.call f args) a)) sc := by
  have call : weight C (.call g as) ≤ weight C r := by
    cases h with
    | value _ le _ => exact le
    | @getter _ xs _ same prepared =>
      have : weights C as ≤ weights C xs := weights_le.mpr fun e he => by
        rcases prepared e he with own | ⟨x, hx, ⟨z, rfl⟩ | le⟩
        · exact weight_le_weights own
        · exact Nat.le_trans (weight_pos (C := C) x) (weight_le_weights hx)
        · exact Nat.le_trans le (weight_le_weights hx)
      rw [call_weight, call_weight, same]; omega
  have own : 1 + weight C (.call f args) < potential C (.stmt (pushOn (.call f args) a)) sc :=
    charge_lt_stmtCost (s := pushOn (.call f args) a) (e := .field (.call f args) "push")
      (by simp [ElabV3.statementCallExprs, RawStmt.exprs])
  have := unit_le_reserve (C := C) g as.length
  rw [call_weight] at call; unfold unit at this
  change callCost C sc g as < _; unfold callCost; split <;> (try rw [call_weight]) <;> omega
/-- info: 'Solidity.Examples.ElabTotal.ReceiverPushDecreases.cost_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cost_selected
end Solidity.Examples.ElabTotal.ReceiverPushDecreases
