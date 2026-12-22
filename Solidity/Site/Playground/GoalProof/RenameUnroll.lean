import Solidity.Site.Playground.LowerUnroll
import Solidity.Site.Playground.LoopReturnClosed

/-! # `renameStmts` commutes with `unrollLoops`

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-playground-proof`,
`Solidity.Goals.playground`). The plain obligation renames a body fresh
(`renameStmts`) before it lowers its loops. `DirectRuntime.unrollLoops`
clears loop specifications only. Renaming draws fresh names from the
statements' shape, not from specifications, so renaming the unrolled body
is renaming the body and then unrolling, as one `ElabM` computation
(output, fresh counter, errors): `renameStmts_unrollLoops`. -/

namespace Solidity.Site.Playground.GoalProof

open Solidity Solidity.Tools.DirectRuntime

/-- The empty specification, renamed, is empty. -/
theorem rename_empty (ρ : List (String × String)) : RawLoopSpec.rename ρ {} = {} := rfl

theorem unrollLoops_dropLast (l : List RawStmt) :
    unrollLoops l.dropLast = (unrollLoops l).dropLast := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => simp only [List.dropLast_cons₂, unrollLoops, ih]

theorem unrollLoops_getLast? (l : List RawStmt) :
    (unrollLoops l).getLast? = l.getLast?.map unrollStmt := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => simp only [unrollLoops, List.getLast?_cons_cons] at ih ⊢; exact ih

theorem unrollStmt_mapExprs (s : RawStmt) (h : s.renameLeaf = true) (f : RawExpr → RawExpr) :
    unrollStmt (Id.run (s.mapExprsM (pure ∘ f))) = Id.run (s.mapExprsM (pure ∘ f)) := by
  cases s <;> first | rfl | simp [RawStmt.renameLeaf] at h

theorem unrollStmt_renameLeaf (s : RawStmt) (h : s.renameLeaf = true) : unrollStmt s = s := by
  cases s <;> first | rfl | simp [RawStmt.renameLeaf] at h

section Rename

variable [FreshNames]

/-- The step of `renameStmts_unrollLoops` at a statement renamed by its expressions alone. -/
theorem renameStmts_unrollLoops_leaf (s : RawStmt) (h : s.renameLeaf = true) (ss : List RawStmt)
    (ρ : List (String × String))
    (ih : renameStmts ρ (unrollLoops ss) = unrollLoops <$> renameStmts ρ ss) :
    renameStmts ρ (unrollLoops (s :: ss)) = unrollLoops <$> renameStmts ρ (s :: ss) := by
  simp only [unrollLoops, unrollStmt_renameLeaf s h, renameStmts_leaf _ _ s h, ih, map_bind,
    bind_map_left, map_pure, unrollStmt_mapExprs s h]

theorem renameStmts_unrollLoops (ss : List RawStmt) (ρ : List (String × String)) :
    renameStmts ρ (unrollLoops ss) = unrollLoops <$> renameStmts ρ ss := by
  match ss with
  | [] => simp [unrollLoops, renameStmts_nil]
  | s :: ss =>
    have ih : ∀ ρ, renameStmts ρ (unrollLoops ss) = unrollLoops <$> renameStmts ρ ss :=
      fun ρ => renameStmts_unrollLoops ss ρ
    cases s with
    | decl T x i =>
      simp only [unrollLoops, unrollStmt, renameStmts_decl, ih, map_bind, bind_map_left, map_pure]
    | declStorage T x i =>
      simp only [unrollLoops, unrollStmt, renameStmts_declStorage, ih, map_bind, bind_map_left,
        map_pure]
    | declMemory T x i =>
      simp only [unrollLoops, unrollStmt, renameStmts_declMemory, ih, map_bind, bind_map_left,
        map_pure]
    | declStoragePush T x b =>
      simp only [unrollLoops, unrollStmt, renameStmts_declStoragePush, ih, map_bind, bind_map_left,
        map_pure]
    | declPush T x b =>
      simp only [unrollLoops, unrollStmt, renameStmts_declPush, ih, map_bind, bind_map_left,
        map_pure]
    | tupleDecl vs e =>
      simp only [unrollLoops, unrollStmt, renameStmts_tupleDecl, ih, map_bind, bind_map_left,
        map_pure]
    | ite c t e =>
      have ht := renameStmts_unrollLoops t
      have he := renameStmts_unrollLoops e
      simp only [unrollLoops, unrollStmt, renameStmts_ite, ih, ht, he, map_bind, bind_map_left,
        map_pure]
    | unchecked b =>
      have hb := renameStmts_unrollLoops b
      simp only [unrollLoops, unrollStmt, renameStmts_unchecked, ih, hb, map_bind, bind_map_left,
        map_pure]
    | checked o b =>
      have hb := renameStmts_unrollLoops b
      simp only [unrollLoops, unrollStmt, renameStmts_checked, ih, hb, map_bind, bind_map_left,
        map_pure]
    | block b =>
      have hb := renameStmts_unrollLoops b
      simp only [unrollLoops, unrollStmt, renameStmts_block, ih, hb, map_bind, bind_map_left,
        map_pure]
    | tryCall e g args rets ok err code pnc other =>
      have h1 := renameStmts_unrollLoops ok
      have h2 := renameStmts_unrollLoops err
      have h3 := renameStmts_unrollLoops pnc
      have h4 := renameStmts_unrollLoops other
      cases code <;> simp only [unrollLoops, unrollStmt, renameStmts_tryCall, ih, h1, h2, h3, h4,
        map_bind, bind_map_left, map_pure]
    | whileLoop a c b =>
      have hb := renameStmts_unrollLoops b
      simp only [unrollLoops, unrollStmt, renameStmts_whileLoop, ih, hb, map_bind, bind_map_left,
        map_pure, rename_empty]
    | doWhile a b c =>
      have hb := renameStmts_unrollLoops b
      simp only [unrollLoops, unrollStmt, renameStmts_doWhile, ih, hb, map_bind, bind_map_left,
        map_pure, rename_empty]
    | loop a c b =>
      have hb := renameStmts_unrollLoops b
      simp only [unrollLoops, unrollStmt, renameStmts_loop, ih, hb, map_bind, bind_map_left,
        map_pure, rename_empty]
    | forLoop a i c u b =>
      have hu := renameStmts_unrollLoops u
      have hb := renameStmts_unrollLoops b
      cases i with
      | nil =>
        simp only [unrollLoops, unrollStmt, renameStmts_forLoop_nil, ih, hu, hb, map_bind,
          bind_map_left, map_pure, rename_empty]
      | cons s₀ i =>
        have hi := renameStmts_unrollLoops (s₀ :: i ++ [.forLoop a [] c u b]) ρ
        have hx : unrollStmt s₀ :: unrollLoops i ++ [.forLoop {} [] c (unrollLoops u) (unrollLoops b)]
            = unrollLoops (s₀ :: i ++ [.forLoop a [] c u b]) := by
          simp only [List.cons_append, unrollLoops, LowerUnrollProof.unrollLoops_append, unrollStmt]
        simp only [unrollLoops, unrollStmt, renameStmts_forLoop_cons, hx, hi, map_bind,
          bind_map_left]
        congr 1
        funext out
        rw [unrollLoops_getLast?, ← unrollLoops_dropLast]
        cases out.getLast? with
        | none => rfl
        | some s' =>
          cases s' <;> try rfl
          rename_i a' i' c' u' b'
          cases i' with
          | nil =>
            simp only [Option.map, unrollStmt, unrollLoops, ih, map_bind, bind_map_left, map_pure]
          | cons _ _ => rfl
    | send T x e a g =>
      cases T with
      | none => exact renameStmts_unrollLoops_leaf _ rfl ss ρ (ih ρ)
      | some T =>
        cases x <;> first
          | exact renameStmts_unrollLoops_leaf _ rfl ss ρ (ih ρ)
          | simp only [unrollLoops, unrollStmt, renameStmts_send, ih, map_bind, bind_map_left,
              map_pure]
    | _ => exact renameStmts_unrollLoops_leaf _ rfl ss ρ (ih ρ)
termination_by CalleeKernel.listWeight ss
decreasing_by
  all_goals simp_wf
  all_goals simp only [CalleeKernel.listWeight, CalleeKernel.stmtWeight,
    CalleeKernel.listWeight_append]
  all_goals first
    | omega
    | (have := CalleeKernel.stmtWeight_pos ‹RawStmt›; omega)

end Rename

/-! ## `Frontend.lowerBodyLoops` -/

open Solidity.Frontend Solidity.Site.Playground.LoopReturnProof

/-- What `lowerBodyLoops` lowers: the body, renamed fresh past its `nRets`
return variables when it has a loop `return`. -/
def prepBody (nRets : Nat) (raw : List RawStmt) : ElabM (List RawStmt) :=
  if raw.any hasLoopReturn then (raw.take nRets ++ ·) <$> renameStmts [] (raw.drop nRets)
  else pure raw

/-- `lowerBodyLoops` is `prepBody`, then `lowerLoops`. -/
theorem lowerBodyLoops_eq (rets : List String) (nRets : Nat) (raw : List RawStmt) :
    lowerBodyLoops rets nRets raw = prepBody nRets raw >>= lowerLoops (some rets) := by
  unfold lowerBodyLoops prepBody
  split <;> simp

/-- Given `HasReturnEq` (the defining equation of the `partial def`
`RawStmt.anyDeep` at `return`), preparing the unrolled body is preparing the
body, then unrolling: both take the same rename branch, and renaming
commutes with unrolling (`renameStmts_unrollLoops`). -/
theorem prepBody_unrollLoops (hR : HasReturnEq) (nRets : Nat) (raw : List RawStmt) :
    prepBody nRets (unrollLoops raw) = unrollLoops <$> prepBody nRets raw := by
  unfold prepBody
  rw [any_hasLoopReturn_unrollLoops hR]
  split
  · have ht : (unrollLoops raw).take nRets = unrollLoops (raw.take nRets) := by
      simp only [unrollLoops_eq_map_unrollStmt, List.map_take]
    have hd : (unrollLoops raw).drop nRets = unrollLoops (raw.drop nRets) := by
      simp only [unrollLoops_eq_map_unrollStmt, List.map_drop]
    rw [ht, hd, renameStmts_unrollLoops, Functor.map_map, Functor.map_map]
    congr 1
    funext r
    exact (LowerUnrollProof.unrollLoops_append _ _).symm
  · rfl

/-- The plain obligation's loop lowering on the unrolled body: the original
body prepared, unrolled, then lowered. With `LowerUnrollProof.lowerLoops_unrollLoops`,
this is the original's lowering with every loop specification erased, on a
prepared body with `unrollCommutes`. -/
theorem lowerBodyLoops_unrollLoops (hR : HasReturnEq) (rets : List String) (nRets : Nat)
    (raw : List RawStmt) :
    lowerBodyLoops rets nRets (unrollLoops raw) =
      prepBody nRets raw >>= fun r => lowerLoops (some rets) (unrollLoops r) := by
  rw [lowerBodyLoops_eq, prepBody_unrollLoops hR, bind_map_left]

end Solidity.Site.Playground.GoalProof
