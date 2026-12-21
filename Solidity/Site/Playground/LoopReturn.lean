import Solidity.Frontend.Import

/-! # `hasLoopReturn`'s defining equation

Plan step `pg-hasloopreturn-total-def`, part of `Solidity.Goals.playground`
(H9363), toward `RetryAgreeProof.ObligationsAgree` (H10080).
`Frontend.hasLoopReturn` (`Frontend/Import.lean`) is now a well-founded
definition instead of a `partial def`; `hasLoopReturn_eq` is the equation the
`partial def` was written as, word for word, `RawStmt.hasReturn` included. It
is the hypothesis `HasLoopReturnEq` of `Site/Playground/LoopReturnUnroll.lean`. -/

namespace Solidity.Site.Playground.LoopReturnProof

open Solidity Solidity.Frontend

/-- The attached traversal `hasLoopReturn` recurses through is `List.any`. -/
theorem any_attach_hasLoopReturn (l : List RawStmt) :
    (l.attach.any fun x => hasLoopReturn x.1) = l.any hasLoopReturn := by
  simp

/-- The defining equation of the old `partial def hasLoopReturn`. -/
theorem hasLoopReturn_eq (s : RawStmt) :
    hasLoopReturn s =
      (((s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..) && s.hasReturn) ||
        s.blocks.any (·.any hasLoopReturn)) := by
  cases s <;> rw [hasLoopReturn.eq_def] <;> simp only [RawStmt.blocks, any_attach_hasLoopReturn, List.any_cons, List.any_nil,
    Bool.or_false]

end Solidity.Site.Playground.LoopReturnProof
