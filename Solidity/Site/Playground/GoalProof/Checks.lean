import Solidity.Site.Playground.GoalProof.ReturnPath

/-! # Checks for `Site/Playground/GoalProof/`

Controls for the steps toward `RetryAgreeProof.ObligationsAgree`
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

/-! ## The steps, by name -/


example := @renameStmts_unrollLoops
example := @lowerBodyLoops_unrollLoops_erase
example := @castLike_fresh
example := @hasIncDec_rename
example := @renameStmts_ok
example := @renameLower_unrollLoops
example := @prepareRet_unrollLoops
example := @declName_unrollStmt

end Solidity.Site.Playground.GoalProof.Checks
