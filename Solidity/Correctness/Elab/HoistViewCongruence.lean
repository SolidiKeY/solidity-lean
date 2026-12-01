import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Correctness.Elab.StmtClosureCongruence

namespace Solidity.ElabAgree

open Solidity Semantics

variable (C : Contract) [FreshNames]

private def hoistOpenedSlice (rc : ElabRec C) (next : SliceView → RawExpr)
    (out : SliceView × SProg C) : ElabM (SProg C × RawExpr) := do
  let (Q, e) ← rc.hoist (next out.1)
  pure (out.2 ++ Q, e)

private theorem hoistAfterSlice_agree (rc rd : ElabRec C) (sc : ElabScope) (view : RawExpr)
    (next : SliceView → RawExpr)
    (hp : ∀ opened, Out sc (sliceDecodeOpen view) opened →
      Agree sc (rc.elabStmtsP opened.2) (rd.elabStmtsP opened.2))
    (hr : ∀ out, Out sc (sliceDecodePrefix C rc view) out →
      Agree sc (rc.hoist (next out.1)) (rd.hoist (next out.1))) :
    Agree sc (sliceDecodePrefix C rc view >>= hoistOpenedSlice C rc next)
      (sliceDecodePrefix C rd view >>= hoistOpenedSlice C rd next) := by
  apply agree_bind (sliceDecodePrefix_agree C rc rd sc view hp)
  intro out ho
  unfold hoistOpenedSlice
  apply agree_bind (hr out ho)
  intro _ _
  exact agree_refl _ _

/-- The successful shared opening retains the actual fresh-capture and pure
opening witnesses used by the slice request bounds. -/
theorem sliceDecodeOpen_origin (sc : ElabScope) (view : RawExpr)
    (out : SliceView × List RawStmt) (ho : Out sc (sliceDecodeOpen view) out) :
    ∃ fresh, Out sc (freshCapture "mv") fresh ∧
      inlineSliceOpen (toString fresh) view = .ok out := by
  unfold sliceDecodeOpen at ho
  obtain ⟨fresh, hfresh, hopened⟩ := Out.bind ho
  obtain ⟨st, m, st', m', run⟩ := hopened
  exact ⟨fresh, hfresh, ElabControlProof.obs_lift (fun _ h => h) sc st m out st' m' run⟩

/-- Only the length of the successfully opened view is hoisted. -/
theorem hoistWith_sliceLength_agree (rc rd : ElabRec C) (sc : ElabScope) (view : RawExpr)
    (hp : ∀ opened, Out sc (sliceDecodeOpen view) opened →
      Agree sc (rc.elabStmtsP opened.2) (rd.elabStmtsP opened.2))
    (hr : ∀ out, Out sc (sliceDecodePrefix C rc view) out →
      Agree sc (rc.hoist out.1.len) (rd.hoist out.1.len)) :
    Agree sc (hoistWith C rc (.call "#sliceLength" [view]))
      (hoistWith C rd (.call "#sliceLength" [view])) := by
  have h := hoistAfterSlice_agree C rc rd sc view SliceView.len hp hr
  simp only [sliceDecodePrefix, sliceDecodeOpen, hoistOpenedSlice, bind_assoc, pure_bind] at h
  exact h

/-- The subscript uses the successfully opened base, offset and length. -/
theorem hoistWith_sliceAt_agree (rc rd : ElabRec C) (sc : ElabScope) (view k : RawExpr)
    (hp : ∀ opened, Out sc (sliceDecodeOpen view) opened →
      Agree sc (rc.elabStmtsP opened.2) (rd.elabStmtsP opened.2))
    (hr : ∀ out, Out sc (sliceDecodePrefix C rc view) out →
      let v := out.1
      let e := RawExpr.index (.name v.base)
        (.call "#sliceIndex" [v.off, v.len, k, .field (.name v.base) "length"])
      Agree sc (rc.hoist e) (rd.hoist e)) :
    Agree sc (hoistWith C rc (.call "#sliceAt" [view, k]))
      (hoistWith C rd (.call "#sliceAt" [view, k])) := by
  have h := hoistAfterSlice_agree C rc rd sc view (fun v =>
    .index (.name v.base) (.call "#sliceIndex" [v.off, v.len, k, .field (.name v.base) "length"])) hp hr
  simp only [sliceDecodePrefix, sliceDecodeOpen, hoistOpenedSlice, bind_assoc, pure_bind] at h
  exact h

/-- A successful slice decode resumes with the opened view and the original arguments. -/
theorem hoistWith_sliceDecode_agree (rc rd : ElabRec C) (sc : ElabScope)
    (view : RawExpr) (rest : List RawExpr)
    (hp : ∀ opened, Out sc (sliceDecodeOpen view) opened →
      Agree sc (rc.elabStmtsP opened.2) (rd.elabStmtsP opened.2))
    (hr : ∀ out, Out sc (sliceDecodePrefix C rc view) out →
      let v := out.1
      let e := RawExpr.call "abi.decode" (.call sliceViewName [.name v.base, v.off, v.len] :: rest)
      Agree sc (rc.hoist e) (rd.hoist e)) :
    Agree sc (hoistWith C rc (.call "#sliceDecode" (view :: rest)))
      (hoistWith C rd (.call "#sliceDecode" (view :: rest))) := by
  have h := hoistAfterSlice_agree C rc rd sc view (fun v =>
    .call "abi.decode" (.call sliceViewName [.name v.base, v.off, v.len] :: rest)) hp hr
  simp only [sliceDecodePrefix, sliceDecodeOpen, hoistOpenedSlice, bind_assoc, pure_bind] at h
  exact h

/-- The shifted byte is computed from the actual captures of the base and index. -/
theorem hoistWith_bytesIndex_agree (rc rd : ElabRec C) (sc : ElabScope) (b i : RawExpr) (n : Nat)
    (hb : Agree sc (rc.hoist b) (rd.hoist b))
    (hi : Agree sc (rc.hoist i) (rd.hoist i))
    (hbyte : ∀ bh ih bc ic,
      Out sc (rc.hoist b) bh → Out sc (rc.hoist i) ih →
      Out sc (captureExpr C bh.2) bc → Out sc (captureExpr C ih.2) ic →
      let shift := RawExpr.binop .mulW (.num 8) (.binop .subW (.num (n - 1)) ic.2)
      let e := RawExpr.binop .mod (.binop .shr bc.2 shift) (.num 256)
      Agree sc (rc.hoist e) (rd.hoist e)) :
    Agree sc (hoistWith C rc (.call "#bytesIndex" [b, i, .num n]))
      (hoistWith C rd (.call "#bytesIndex" [b, i, .num n])) := by
  have hlift : (liftM (RawExpr.call "#bytesIndex" [b, i, .num n]).foldConst :
      ElabM RawExpr) = pure (.call "#bytesIndex" [b, i, .num n]) := rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goal ← goal.replaceTargetDefEq (← goal.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [0] (← IO.mkRef 0) goal)
  all_goals first
    | exact hb
    | exact hi
    | exact hbyte _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)

end Solidity.ElabAgree
