import Solidity.Correctness.Elab.KnotStable.ReceiverPushDecreases

/-! `ReceiverPushBounds` is satisfiable, at every output relation: a weight of one for call
statements and zero for the rest meets all inequalities together. Every `f(args).push(a);`
then decreases with no premise. Zero-cost hoists and getter calls show consistency only, not
a rank that serves the other arms: this is not `rankV3`. A constant potential fails. -/
namespace Solidity.Examples.ElabTotal.ReceiverPushDecreases
open Semantics ElabV2 ElabAgree.StmtArmConditional ElabAgree.ReceiverPushDecreases
open ElabAgree.HoistCallTailDecreases (Requests powerBlock)

/-- Call statements cost one, every other request nothing. -/
def weight : Call → ElabScope → Nat
  | .stmt (.call _ _), _ => 1
  | _, _ => 0

/-- Hoisting never requests a call statement. -/
theorem request_free {C : Contract} {R e i} (h : Requests C R e i) (sc) : weight i sc = 0 := by
  induction h with
  | operand _ _ ih => exact ih
  | generated g =>
    cases g <;> first | rfl | (rename_i h; simp only [powerBlock, List.mem_cons] at h
                               rcases h with rfl | rfl | rfl | h <;> first | rfl | cases h)
  | _ => rfl

theorem weight_bounds (C : Contract) [FreshNames] (R) : ReceiverPushBounds C R weight where
  first _ _ _ sc _ _ _ _ _ _ _ request := (request_free request sc).symm ▸ Nat.one_pos
  late _ _ _ _ _ _ _ := Nat.one_pos
  getter _ _ _ _ _ _ _ _ _ _ _ _ := Nat.one_pos
  pushed _ _ _ sc _ _ _ _ _ _ _ _ _ request :=
    (request_free request sc).symm ▸ Nat.one_pos

/-- The copy inequality alone refuses a potential that ignores its entry. -/
example (C : Contract) [FreshNames] (R) (n : Nat) (sc : ElabScope) :
    ¬ReceiverPushBounds C R fun _ _ => n :=
  fun b => Nat.lt_irrefl _ (b.late "f" [] (.num 0) sc (.named "uint") "y" "x")

/-- Every receiver-return push at the concrete weight, with the trivial output relation. -/
theorem weight_selected (C : Contract) [FreshNames] (f args a sc st memo) :
    StmtSelectedDecreasesAt C weight (.call (.field (.call f args) "push") [a]) sc st memo :=
  receiverPush (weight_bounds C fun _ _ => True) (fun _ _ _ _ => trivial) f args a sc st memo

/-- info: 'Solidity.Examples.ElabTotal.ReceiverPushDecreases.weight_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weight_selected

end Solidity.Examples.ElabTotal.ReceiverPushDecreases
