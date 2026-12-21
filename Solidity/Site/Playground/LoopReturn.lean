import Solidity.Frontend.Import

/-! # `hasLoopReturn`'s defining equation

Plan step `pg-hasloopreturn-total-def`, part of `Solidity.Goals.playground`
(H9363), toward `RetryAgreeProof.ObligationsAgree` (H10080).
`Frontend.hasLoopReturn` (`Frontend/Import.lean`) is now structural, mutual
with `anyHasLoopReturn`, instead of a `partial def`; `hasLoopReturn_eq` is the
equation the `partial def` was written as, word for word, `RawStmt.hasReturn`
included. It is the hypothesis `HasLoopReturnEq` of `Site/Playground/LoopReturnUnroll.lean`. -/

namespace Solidity.Site.Playground.LoopReturnProof

open Solidity Solidity.Frontend

/-- The per-list helper `hasLoopReturn` recurses through is `List.any`. -/
theorem anyHasLoopReturn_eq_any (ss : List RawStmt) :
    anyHasLoopReturn ss = ss.any hasLoopReturn := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [anyHasLoopReturn, ih, List.any_cons]

/-- The defining equation of the old `partial def hasLoopReturn`. -/
theorem hasLoopReturn_eq (s : RawStmt) :
    hasLoopReturn s =
      (((s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..) && s.hasReturn) ||
        s.blocks.any (·.any hasLoopReturn)) := by
  cases s <;> simp only [hasLoopReturn, RawStmt.blocks, anyHasLoopReturn_eq_any, List.any_cons,
    List.any_nil, Bool.or_false, Bool.true_and, Bool.false_and, Bool.false_or]

end Solidity.Site.Playground.LoopReturnProof
