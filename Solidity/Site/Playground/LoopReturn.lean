import Solidity.Site.Playground.RetryAgree

/-! # `hasLoopReturn` ignores loop annotations

Plan step `pg-hasloopreturn-total`, part of `Solidity.Goals.playground` (H9363),
toward `RetryAgreeProof.ObligationsAgree` (H10080). `Frontend.hasLoopReturn`
(`Frontend/Import.lean`), read by `lowerBodyLoops` on the plain path, is now
structural, and so is the `return` test it reads, `Frontend.hasReturnDeep`
(`RawStmt.hasReturn` without the partial `RawStmt.anyDeep`).

* `hasReturnDeep_eq`, `hasLoopReturn_eq`: the defining equations of the
  `partial def`s they replace, `RawStmt.anyDeep (· matches .ret _)` and the
  old `hasLoopReturn`, with `hasReturnDeep` in place of `RawStmt.hasReturn`.
* `hasReturnDeep_unrollStmt`, `hasLoopReturn_unrollStmt` and their list forms:
  `DirectRuntime.unrollStmt` changes neither, at any statement form.
* `lowerBodyLoops_cond_unrollLoops`: `lowerBodyLoops` takes the same rename
  branch on a body and on its `unrollLoops`.

`RawStmt.hasReturn` itself stays the partial `RawStmt.anyDeep`
(`Syntax/Elab/Context.lean`), so `hasReturnDeep = RawStmt.hasReturn` is not
provable here; the controls check it on samples. `ObligationsAgree` stays open:
it still needs `elabStmtP`'s equations (`Goals.elabKernelTotal`) and the
`lowerLoop` relation. -/

namespace Solidity.Site.Playground.LoopReturnProof

open Solidity Solidity.Frontend Solidity.Tools.DirectRuntime
open Solidity.Site.Playground.RetryAgreeProof

/-! ## Defining equations -/

theorem anyHasReturnDeep_eq_any (ss : List RawStmt) :
    anyHasReturnDeep ss = ss.any hasReturnDeep := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [anyHasReturnDeep, ih, List.any_cons]

theorem anyLoopReturn_eq_any (ss : List RawStmt) :
    anyLoopReturn ss = ss.any hasLoopReturn := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [anyLoopReturn, ih, List.any_cons]

/-- `RawStmt.anyDeep (· matches .ret _)`'s equation: a `return`, or one in a
block. -/
theorem hasReturnDeep_eq (s : RawStmt) :
    hasReturnDeep s = ((s matches .ret _) || s.blocks.any (·.any hasReturnDeep)) := by
  cases s <;> simp [hasReturnDeep, RawStmt.blocks, anyHasReturnDeep_eq_any, Bool.or_assoc]

/-- The defining equation of the `partial def` that `hasLoopReturn` replaces,
with `hasReturnDeep` for `RawStmt.hasReturn`. -/
theorem hasLoopReturn_eq (s : RawStmt) :
    hasLoopReturn s =
      (((s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..) && hasReturnDeep s) ||
        s.blocks.any (·.any hasLoopReturn)) := by
  cases s <;> simp [hasLoopReturn, hasReturnDeep, RawStmt.blocks, anyHasReturnDeep_eq_any,
    anyLoopReturn_eq_any, Bool.or_assoc]

/-! ## Invariance under `unrollLoops` -/

/-- `unrollLoops` is `unrollStmt` on each statement (`unrollLoops_eq_map`). -/
theorem unrollLoops_eq_map_unrollStmt (ss : List RawStmt) : unrollLoops ss = ss.map unrollStmt := by
  rw [unrollLoops_eq_map]
  congr 1
  funext s
  cases s <;> rfl

mutual

/-- `unrollStmt` keeps every `return`. -/
theorem hasReturnDeep_unrollStmt (s : RawStmt) : hasReturnDeep (unrollStmt s) = hasReturnDeep s := by
  cases s <;> simp [unrollStmt, hasReturnDeep, anyHasReturnDeep_unrollLoops]

theorem anyHasReturnDeep_unrollLoops (ss : List RawStmt) :
    anyHasReturnDeep (unrollLoops ss) = anyHasReturnDeep ss := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp [unrollLoops, anyHasReturnDeep, hasReturnDeep_unrollStmt s, anyHasReturnDeep_unrollLoops ss]

end

/-- List form of `hasReturnDeep_unrollStmt`. -/
theorem any_hasReturnDeep_unrollLoops (ss : List RawStmt) :
    (unrollLoops ss).any hasReturnDeep = ss.any hasReturnDeep := by
  rw [← anyHasReturnDeep_eq_any, ← anyHasReturnDeep_eq_any, anyHasReturnDeep_unrollLoops]

mutual

/-- `unrollStmt` changes no loop's `return`: it clears annotations only. -/
theorem hasLoopReturn_unrollStmt (s : RawStmt) : hasLoopReturn (unrollStmt s) = hasLoopReturn s := by
  cases s <;> simp [unrollStmt, hasLoopReturn, anyHasReturnDeep_unrollLoops, anyLoopReturn_unrollLoops]

theorem anyLoopReturn_unrollLoops (ss : List RawStmt) :
    anyLoopReturn (unrollLoops ss) = anyLoopReturn ss := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp [unrollLoops, anyLoopReturn, hasLoopReturn_unrollStmt s, anyLoopReturn_unrollLoops ss]

end

/-- The list form: a body and its `unrollLoops` have a loop `return` alike. -/
theorem any_hasLoopReturn_unrollLoops (ss : List RawStmt) :
    (unrollLoops ss).any hasLoopReturn = ss.any hasLoopReturn := by
  rw [unrollLoops_eq_map_unrollStmt, List.any_map]
  congr 1
  funext s
  exact hasLoopReturn_unrollStmt s

/-- `lowerBodyLoops` takes the same rename branch on a body and on its
`unrollLoops`: the branch condition `raw.any hasLoopReturn` agrees. -/
theorem lowerBodyLoops_cond_unrollLoops (raw : List RawStmt) :
    ((unrollLoops raw).any hasLoopReturn = true) ↔ (raw.any hasLoopReturn = true) := by
  rw [any_hasLoopReturn_unrollLoops]

end Solidity.Site.Playground.LoopReturnProof
