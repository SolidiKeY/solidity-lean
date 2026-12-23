import Solidity.Correctness.Elab.KnotStable.StmtDecreases

/-! `StmtBounds` is satisfiable: the lowering's statement weight, with every
request at zero, meets every inequality, so the block, unchecked and checked decreases hold at it with no
other premise. A constant potential does not. This is not `rankV3`. -/
namespace Solidity.Examples.ElabTotal.StmtDecreases
open Semantics ElabV2 ElabAgree.StmtArmConditional ElabAgree.StmtDecreases CalleeKernel

/-- The statement weight; requests cost nothing. -/
def weight : Call → ElabScope → Nat
  | .stmt s, _ => stmtWeight s
  | _, _ => 0

theorem weight_bounds : StmtBounds weight where
  block _ _ t ht := by
    have le := (mem_le ht).2.2
    simp only [weight, stmtWeight]
    omega
  unchecked ss body _ lowered t ht := by
    have le := (mem_le ht).2.2
    have same := uncheckStmts_weight ss body lowered
    simp only [weight, stmtWeight]
    omega
  checked _ _ _ _ t ht := by
    have le := (mem_le ht).2.2
    simp only [weight, stmtWeight]
    omega

/-- A potential that ignores its entry pays for no nested statement. -/
example (n : Nat) (sc : ElabScope) : ¬StmtBounds fun _ _ => n := fun b =>
  Nat.lt_irrefl _ (b.block [.brk] sc .brk (by simp))

variable (C : Contract) [FreshNames]

/-- The three families at the concrete weight, from every reader, state and memo. -/
theorem weight_selected (ss : List RawStmt) (o : OFMode) (sc st memo) :
    StmtSelectedDecreasesAt C weight (.block ss) sc st memo ∧
      StmtSelectedDecreasesAt C weight (.unchecked ss) sc st memo ∧
      StmtSelectedDecreasesAt C weight (.checked o ss) sc st memo :=
  ⟨block weight_bounds ss sc st memo, unchecked weight_bounds ss sc st memo,
    checked weight_bounds o ss sc st memo⟩

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weight_selected

end Solidity.Examples.ElabTotal.StmtDecreases
