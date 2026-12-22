import Solidity.Site.Playground.GoalProof.RenamePost

/-! # The returning plain obligation's preparation, unrolled

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-playground-proof`).
`Shared.primitiveReturnObligation` renames its return declarations and the body
as one block, reads the return names from the renamed prefix, and lowers loops
past them. `prepareRet_unrollLoops`: given `AnyDeepEq` and a clean block
(`okList`, the source premise of H12407 extended to return names), preparing
with the body unrolled is preparing with the body, then erasing every loop
specification of the lowered block; the return names agree. Elaboration and
`Holds` are not covered. -/

namespace Solidity.Site.Playground.GoalProof

open Solidity Solidity.Frontend Solidity.Tools.DirectRuntime

/-- On a body with `okList`, `lowerBodyLoops` of its unrolling is its lowering, erased. -/
theorem lowerBodyLoops_unrollLoops_ok (hD : AnyDeepEq) (rets : List String) (nRets : Nat)
    {b : List RawStmt} (hb : okList b = true) :
    lowerBodyLoops rets nRets (unrollLoops b) =
      LowerUnrollProof.eraseSpecs <$> lowerBodyLoops rets nRets b := by
  rw [lowerBodyLoops_unrollLoops_erase hD, lowerBodyLoops_eq, map_bind]
  refine bind_congr_post (prepBody_ok nRets hb) fun r hr => ?_
  rw [if_pos (effAnnFree_of_ok r hr)]

/-- The preparation `primitiveReturnObligation` runs, over its return declarations `pre`. -/
def prepareRet (f : RawStmt → Option String) (pre body : List RawStmt) (k : Nat) :
    ElabM (List String × List RawStmt) := do
  let b ← renameStmts [] (pre ++ body)
  let returns := (b.take k).filterMap f
  let raw ← lowerBodyLoops returns returns.length b
  pure (returns, raw)

/-- `primitiveReturnObligation`'s return-name reader ignores loop specifications. -/
theorem declName_unrollStmt (s : RawStmt) :
    (fun | RawStmt.decl _ name _ => some name | _ => none) (unrollStmt s) =
      (fun | RawStmt.decl _ name _ => some name | _ => (none : Option String)) s := by
  cases s <;> rfl

/-- **The returning preparation, unrolled**: with declarations `pre` that
unrolling fixes and a reader `f` it does not affect, on a clean block, preparing
the unrolled body yields the same return names and the original lowering, erased. -/
theorem prepareRet_unrollLoops (hD : AnyDeepEq) (f : RawStmt → Option String)
    (hf : ∀ s, f (unrollStmt s) = f s) {pre body : List RawStmt} (hpre : unrollLoops pre = pre)
    (k : Nat) (hok : okList (pre ++ body) = true) :
    prepareRet f pre (unrollLoops body) k =
      (fun p => (p.1, LowerUnrollProof.eraseSpecs p.2)) <$> prepareRet f pre body k := by
  unfold prepareRet
  have happ : pre ++ unrollLoops body = unrollLoops (pre ++ body) := by
    rw [LowerUnrollProof.unrollLoops_append, hpre]
  rw [happ, renameStmts_unrollLoops, bind_map_left, map_bind]
  refine bind_congr_post (renameStmts_ok _ [] _ (Nat.le_refl _) keysClean_nil hok) fun b hb => ?_
  have hr : ((unrollLoops b).take k).filterMap f = (b.take k).filterMap f := by
    rw [LoopReturnProof.unrollLoops_eq_map_unrollStmt, ← List.map_take, List.filterMap_map]
    congr 1
    funext s
    exact hf s
  simp only [hr, lowerBodyLoops_unrollLoops_ok hD _ _ hb, bind_map_left, map_bind, map_pure]

end Solidity.Site.Playground.GoalProof
