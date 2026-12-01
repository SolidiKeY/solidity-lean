import Solidity.Correctness.Elab.HoistCongruence

namespace Solidity.ElabAgree

open Solidity Semantics

variable (C : Contract) [FreshNames]

/-- The wrapper around the production element-copy request. -/
def sliceCopyBody (v : SliceView) (T : RawTy) (L j r : String)
    (copy : List RawStmt) : List RawStmt :=
  [.decl (.named "uint") L (some v.len),
    .declMemory T r (some (.newArr T (.name L))),
    .decl (.named "uint") j (some (.num 0)),
    .whileLoop {} (.binop .lt (.name j) (.name L)) (copy ++ [
      .assign (.name j) (.binop .add (.name j) (.num 1))])]

private theorem out_lift {α : Type} {sc : ElabScope} {e : Except String α} {out : α}
    (ho : Out sc (ElabM.lift e) out) : e = .ok out := by
  obtain ⟨st, m, st', m', run⟩ := ho
  exact ElabControlProof.obs_lift (fun _ h => h) sc st m out st' m' run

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
