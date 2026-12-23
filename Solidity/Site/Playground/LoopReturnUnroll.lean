import Solidity.Frontend.Import
import Solidity.Site.Playground.RetryAgree

/-! # `hasLoopReturn` ignores loop annotations, from its defining equation

Plan step `pg-hasloopreturn-total-rest`, part of `Solidity.Goals.playground`
(H9363), toward `RetryAgreeProof.ObligationsAgree`. `lowerBodyLoops` renames a
body when `raw.any Frontend.hasLoopReturn`; `DirectRuntime.unrollLoops` clears
loop annotations only, so the branch agrees on a body and on its
`unrollLoops` (`lowerBodyLoops_cond_unrollLoops_of_eq`).

`Frontend.hasLoopReturn` is a `partial def` here; step
`pg-hasloopreturn-total-def` makes it total and proves its defining equation
`hasLoopReturn_eq`, which discharges `HasLoopReturnEq`.

`RawStmt.hasReturn` is `RawStmt.anyDeep (· matches .ret _)`, and
`RawStmt.anyDeep` (`Syntax/Elab/Context.lean`) is a `partial def` too: the
kernel cannot unfold it, so its invariance under `unrollStmt` needs its own
defining equation, `HasReturnEq`, as a hypothesis. Both hypotheses are the
equations of the definitions as written; nothing else is assumed. -/

namespace Solidity.Site.Playground.LoopReturnProof

open Solidity Solidity.Frontend Solidity.Tools.DirectRuntime
open Solidity.Site.Playground.RetryAgreeProof

/-- The defining equation of `Frontend.hasLoopReturn`, as
`pg-hasloopreturn-total-def`'s `hasLoopReturn_eq` states it. -/
def HasLoopReturnEq : Prop :=
  ∀ s : RawStmt, hasLoopReturn s =
    (((s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..) && s.hasReturn) ||
      s.blocks.any (·.any hasLoopReturn))

/-- The defining equation of `RawStmt.hasReturn`, that is of
`RawStmt.anyDeep (· matches .ret _)`: a `return`, or one in a block. -/
def HasReturnEq : Prop :=
  ∀ s : RawStmt, s.hasReturn = ((s matches .ret _) || s.blocks.any (·.any RawStmt.hasReturn))

/-- `unrollLoops` is `unrollStmt` on each statement (`unrollLoops_eq_map`). -/
theorem unrollLoops_eq_map_unrollStmt (ss : List RawStmt) : unrollLoops ss = ss.map unrollStmt := by
  rw [unrollLoops_eq_map]
  congr 1
  funext s
  cases s <;> rfl

/-! ## `RawStmt.hasReturn` -/

mutual

/-- `unrollStmt` keeps every `return`. -/
theorem hasReturn_unrollStmt_of_eq (hR : HasReturnEq) (s : RawStmt) :
    (unrollStmt s).hasReturn = s.hasReturn := by
  rw [hR (unrollStmt s), hR s]
  cases s <;> simp [unrollStmt, RawStmt.blocks, any_hasReturn_unrollLoops_of_eq hR]

/-- List form of `hasReturn_unrollStmt_of_eq`. -/
theorem any_hasReturn_unrollLoops_of_eq (hR : HasReturnEq) (ss : List RawStmt) :
    (unrollLoops ss).any RawStmt.hasReturn = ss.any RawStmt.hasReturn := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp [unrollLoops, hasReturn_unrollStmt_of_eq hR s, any_hasReturn_unrollLoops_of_eq hR ss]

end

/-! ## `hasLoopReturn` -/

mutual

/-- `unrollStmt` changes no loop's `return`: it clears annotations only. -/
theorem hasLoopReturn_unrollStmt_of_eq (hEq : HasLoopReturnEq) (hR : HasReturnEq) (s : RawStmt) :
    hasLoopReturn (unrollStmt s) = hasLoopReturn s := by
  rw [hEq (unrollStmt s), hEq s, hasReturn_unrollStmt_of_eq hR s]
  cases s <;> simp [unrollStmt, RawStmt.blocks, any_hasLoopReturn_unrollLoops_of_eq hEq hR]

/-- The list form: a body and its `unrollLoops` have a loop `return` alike. -/
theorem any_hasLoopReturn_unrollLoops_of_eq (hEq : HasLoopReturnEq) (hR : HasReturnEq)
    (ss : List RawStmt) : (unrollLoops ss).any hasLoopReturn = ss.any hasLoopReturn := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp [unrollLoops, hasLoopReturn_unrollStmt_of_eq hEq hR s,
      any_hasLoopReturn_unrollLoops_of_eq hEq hR ss]

end

/-- `lowerBodyLoops` takes the same rename branch on a body and on its
`unrollLoops`: the branch condition `raw.any hasLoopReturn` agrees. -/
theorem lowerBodyLoops_cond_unrollLoops_of_eq (hEq : HasLoopReturnEq) (hR : HasReturnEq)
    (raw : List RawStmt) :
    ((unrollLoops raw).any hasLoopReturn = true) ↔ (raw.any hasLoopReturn = true) := by
  rw [any_hasLoopReturn_unrollLoops_of_eq hEq hR]

end Solidity.Site.Playground.LoopReturnProof
