import Solidity.Site.Playground.GoalProof.RenameClean

/-! # Checks for `Site/Playground/GoalProof/`

Controls and axiom pins for the steps toward `RetryAgreeProof.ObligationsAgree`
(plan step `pg2-playground-proof`, `Solidity.Goals.playground`). -/

namespace Solidity.Site.Playground.GoalProof.Checks

open Solidity Solidity.Tools.DirectRuntime Solidity.Site.Playground.GoalProof

/-! ## Why the cast-name premise is needed

`RawExpr.hasIncDec` reads a call head: a cast is not effectful, a call of any
other name is (below). `RawExpr.rename` renames call heads, so a local named `uint256`,
renamed to a fresh `se1`, would make `uint256(x)` effectful. -/

/-- A call's own effect is exactly that its head is not cast-like. -/
example (f : String) (args : List RawExpr) : incP (.call f args) = !castLike f := by
  unfold incP castLike
  cases hc : castTy? f <;> cases hb : bytesTy? f <;> by_cases h : f = bytesLitName <;> simp [h, hc, hb, bne]

/-- Fresh names are never cast-like, at any index. -/
example (k : Nat) : castLike (toString (Var.fresh "sp" k)) = false :=
  castLike_fresh "sp" (.inr (.inl rfl)) k

/-! ## Axioms -/

/--
info: 'Solidity.Site.Playground.GoalProof.renameStmts_unrollLoops' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms renameStmts_unrollLoops

/--
info: 'Solidity.Site.Playground.GoalProof.lowerBodyLoops_unrollLoops_erase' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms lowerBodyLoops_unrollLoops_erase

/--
info: 'Solidity.Site.Playground.GoalProof.castLike_fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms castLike_fresh

/--
info: 'Solidity.Site.Playground.GoalProof.hasIncDec_rename' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasIncDec_rename

end Solidity.Site.Playground.GoalProof.Checks
