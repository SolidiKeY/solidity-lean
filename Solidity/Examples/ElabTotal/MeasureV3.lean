import Solidity.Examples.ElabTotal.MeasureV2

/-!
# The v3 measure's synthetic-edge boundary

The actual loop-lowering edge is `forT → blk`. Its reverse in the older
counterexample comes from replacing `hoistStmt` by an arbitrary callback.
The real helper preserves a block, independently of its expression callbacks.
Likewise, actual assignment hoisting cannot manufacture `revert E(x = 0);`.
These boundary checks do not yet establish a rank for every real knot call.
-/

namespace Solidity.Examples.ElabTotalMeasureV3

open Solidity Semantics
open Solidity.Examples.ElabTotalMeasure Solidity.Examples.ElabTotalGuard

/-- Hoisting `{ ... }` preserves the block, so it cannot produce a source
`for` loop through the synthetic callback used by the earlier counterexample. -/
theorem block_hoist_keeps [FreshNames] (C : Contract) (rc : ElabRec C)
    (body : List RawStmt) :
    hoistStmtWith C rc (.block body) = pure ([], .block body) := rfl

/-- The actual helper at `{ e; loop (true) {} }` differs from the synthetic
callback returning `for (e; ; ) {}`; the actual lowering edge remains required. -/
example [FreshNames] (rc : ElabRec C0) :
    hoistStmtWith C0 rc blk ≠ pure ([], forT) := by
  intro h
  have he := congrArg (fun action => action.runFrom' sc0 ([], 0)) h
  cases he

/-- Actual hoisting of `x = 0;` cannot return the synthetic
`revert E(x = 0);`, even with an arbitrary expression callback. -/
example [FreshNames] (hoist : RawExpr → ElabM (SProg C0 × RawExpr))
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (P : SProg C0) :
    (((hoistAssignWith C0 hoist (.name "x") (.num 0)).run sc).run st).run m ≠
      .ok (((P, sS), st'), m') := by
  intro h
  obtain ⟨l, r, he⟩ := hoistAssignWith_shape C0 hoist (.name "x") (.num 0)
    sc st st' m m' (P, sS) h
  cases he

end Solidity.Examples.ElabTotalMeasureV3
