import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Syntax.Elab.MeasureV2

namespace Solidity.ElabAgree

open Solidity Semantics

/-- The wrapper around the production element-copy request. -/
def sliceCopyBody (v : SliceView) (T : RawTy) (L j r : String)
    (copy : List RawStmt) : List RawStmt :=
  [.decl (.named "uint") L (some v.len),
    .declMemory T r (some (.newArr T (.name L))),
    .decl (.named "uint") j (some (.num 0)),
    .whileLoop {} (.binop .lt (.name j) (.name L)) (copy ++ [
      .assign (.name j) (.binop .add (.name j) (.num 1))])]

open ElabCallHeight ElabLoopMeasure ElabControlProof

private theorem listHeight_append (xs ys : List RawStmt) :
    ElabV2.listHeight (xs ++ ys) = max (ElabV2.listHeight xs) (ElabV2.listHeight ys) := by
  induction xs with
  | nil => simp only [List.nil_append, ElabV2.listHeight, Nat.zero_max]
  | cons x xs ih => simp only [List.cons_append, ElabV2.listHeight, ih, Nat.max_assoc]

/-- The copy wrapper adds one loop and only constant-height scaffolding
besides the view's computed length. -/
theorem sliceCopyBody_measure (v : SliceView) (T : RawTy) (L j r : String)
    (copy : List RawStmt) :
    listCount (sliceCopyBody v T L j r copy) = listCount copy + 1 ∧
      ElabV2.listHeight (sliceCopyBody v T L j r copy) =
        max (height v.len) (max 2 (ElabV2.listHeight copy)) := by
  constructor
  · simp only [sliceCopyBody, listCount, stmtCount, listCount_append, Nat.zero_add, Nat.add_zero]
  · simp only [sliceCopyBody, ElabV2.listHeight, ElabV2.stmtHeight, RawLoopSpec.exprs,
      RawStmt.exprs, Option.toList, List.flatMap_nil, List.nil_append, listHeight_append]
    simp only [heights, height, Nat.max_zero, Nat.max_self]
    omega

private theorem sliceElementCopy_measure [FreshNames] (E : Ty) (ws : List (String × Nat))
    (source target : RawExpr) :
    Obs (sliceElementCopy E ws source target) fun copy =>
      listCount copy ≤ 1 ∧ ElabV2.listHeight copy ≤ 1 + max (height source) (height target) := by
  have hs := height_pos source
  have ht := height_pos target
  unfold sliceElementCopy
  split
  · apply obs_pure
    simp only [listCount, stmtCount, ElabV2.listHeight, ElabV2.stmtHeight, RawStmt.exprs,
      heights, Nat.max_zero]
    omega
  · apply obs_any
    intro row
    apply obs_any
    intro idx
    apply obs_pure
    simp only [listCount, stmtCount, ElabV2.listHeight, ElabV2.stmtHeight,
      RawLoopSpec.exprs, RawStmt.exprs, Option.toList, List.flatMap_nil, List.nil_append,
      heights, height, Nat.max_zero, Nat.max_self]
    omega
  · exact obs_throw

/-- For either supported element shape, the exact production copy list has
at most two loops and reserves at most three levels over the view offset. -/
theorem sliceCopyBody_measure_of_copy [FreshNames] (sc : ElabScope) (v : SliceView)
    (T : RawTy) (L j r : String) (E : Ty) (ws : List (String × Nat)) (copy : List RawStmt)
    (hout : Out sc (sliceElementCopy E ws (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j))) copy) :
    listCount (sliceCopyBody v T L j r copy) ≤ 2 ∧
      ElabV2.listHeight (sliceCopyBody v T L j r copy) ≤ max (height v.len) (height v.off + 3) := by
  obtain ⟨st, m, st', m', hrun⟩ := hout
  obtain ⟨count, heightCopy⟩ := sliceElementCopy_measure E ws _ _ sc st m copy st' m' hrun
  obtain ⟨countBody, heightBody⟩ := sliceCopyBody_measure v T L j r copy
  have hadd := sliceAdd_height_le v.off (.name j)
  have hoff := height_pos v.off
  simp only [height] at heightCopy hadd
  omega

private theorem out_lift {α : Type} {sc : ElabScope} {e : Except String α} {out : α}
    (ho : Out sc (ElabM.lift e) out) : e = .ok out := by
  obtain ⟨st, m, st', m', run⟩ := ho
  exact ElabControlProof.obs_lift (fun _ h => h) sc st m out st' m' run

variable (C : Contract) [FreshNames]

/-- Only the opened prelude and the actual generated allocation and copy loop
require statement-list callback agreement. -/
theorem hoistWith_sliceCopy_agree (rc rd : ElabRec C) (sc : ElabScope) (view : RawExpr)
    (hpre : ∀ t opened, Out sc (freshCapture "mv") t →
      inlineSliceOpen (toString t) view = .ok opened →
      Agree sc (rc.elabStmtsP opened.2) (rd.elabStmtsP opened.2))
    (hbody : ∀ t opened P Γ E (p : MPath C Γ.toNCtx.ctx (.ref (.array E))) L j r copy,
      inlineSliceOpen (toString t) view = .ok opened → Out sc (freshCapture "mv") t →
      Out sc (rc.elabStmtsP opened.2) P → Out sc ctx Γ →
      synth C Γ.toNCtx (.name opened.1.base) = .ok (.mpath (.ref (.array E)) p) →
      Out sc (freshCapture "se") L → Out sc (freshCapture "se") j → Out sc (freshCapture "mv") r →
      let v := opened.1
      let ws := exprShape C Γ (.name v.base)
      (ws.any (fun (k, _) => k.endsWith "#enum" || (k.splitOn "#function").length > 1)) ≠ true →
      Out sc (sliceElementCopy E ws (.index (.name v.base) (sliceAdd v.off (.name (toString j))))
        (.index (.name (toString r)) (.name (toString j)))) copy →
      let T := if abiTyName ws "" (.ref (.array E)) == some "bytes" then RawTy.named "bytes"
        else rawTyW ws (.ref (.array E)) ""
      let body := sliceCopyBody v T (toString L) (toString j) (toString r) copy
      Agree sc (rc.elabStmtsP body) (rd.elabStmtsP body)) :
    Agree sc (hoistWith C rc (.call "#sliceCopy" [view]))
      (hoistWith C rd (.call "#sliceCopy" [view])) := by
  have hlift : (liftM (RawExpr.call "#sliceCopy" [view]).foldConst :
      ElabM RawExpr) = pure (.call "#sliceCopy" [view]) := rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goal ← goal.replaceTargetDefEq (← goal.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [0] (← IO.mkRef 0) goal)
  all_goals first
    | (apply hpre
       · assumption
       · apply out_lift
         assumption)
    | (apply hbody
       · apply out_lift
         assumption
       · assumption
       · assumption
       · assumption
       · apply out_lift (sc := sc)
         rename_i hsynth _ _ _ heq _ _ _ _ _ _ _ _ _ _ _ _ _ _
         exact heq ▸ hsynth
       all_goals assumption)

end Solidity.ElabAgree
