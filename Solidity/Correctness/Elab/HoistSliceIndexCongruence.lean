import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Syntax.Elab.MeasureV2

namespace Solidity.ElabAgree

open Solidity Semantics

variable (C : Contract) [FreshNames]

/-- The subscript reads literals and names of type uint256 directly. -/
def sliceIndexDirect (Γ : ECtx) (k : RawExpr) : Bool :=
  match k with
  | .num _ => true
  | .name _ => (intTyOf C Γ k).any fun (p, n) => p == .uint && n == 256
  | _ => false

/-- The declaration produced when a subscript must hold its index. -/
def sliceIndexDecl (k : RawExpr) (fresh : Var) : List RawStmt :=
  [.decl (.named "uint") (toString fresh) (some k)]

/-- Provenance of the index sent to the final addition. -/
inductive SliceIndexValue (rc : ElabRec C) (sc : ElabScope) (k : RawExpr) : RawExpr → Prop
  | direct {Γ : ECtx} : Out sc ctx Γ → sliceIndexDirect C Γ k = true →
      SliceIndexValue rc sc k k
  | captured {Γ : ECtx} {fresh : Var} {body : SProg C} :
      Out sc ctx Γ → sliceIndexDirect C Γ k ≠ true →
      Out sc (freshCapture "se") fresh →
      Out sc (rc.elabStmtsP (sliceIndexDecl k fresh)) body →
      SliceIndexValue rc sc k (.name (toString fresh))

/-- A subscript keeps the index itself for a literal or a word-sized name and
otherwise uses the fresh name whose index declaration succeeded. -/
theorem hoistWith_sliceIndex_agree (rc rd : ElabRec C) (sc : ElabScope)
    (off len k past : RawExpr)
    (hk : Agree sc (rc.hoist k) (rd.hoist k))
    (hhold : ∀ kh Γ fresh, Out sc (rc.hoist k) kh → Out sc ctx Γ →
      sliceIndexDirect C Γ kh.2 ≠ true → Out sc (freshCapture "se") fresh →
      Agree sc (rc.elabStmtsP (sliceIndexDecl kh.2 fresh))
        (rd.elabStmtsP (sliceIndexDecl kh.2 fresh)))
    (hlen : Agree sc (rc.hoist len) (rd.hoist len))
    (hsum : ∀ kh xv, Out sc (rc.hoist k) kh → SliceIndexValue C rc sc kh.2 xv →
      Agree sc (rc.hoist (sliceAdd off xv)) (rd.hoist (sliceAdd off xv))) :
    Agree sc (hoistWith C rc (.call "#sliceIndex" [off, len, k, past]))
      (hoistWith C rd (.call "#sliceIndex" [off, len, k, past])) := by
  have hlift : (liftM (RawExpr.call "#sliceIndex" [off, len, k, past]).foldConst :
      ElabM RawExpr) = pure (.call "#sliceIndex" [off, len, k, past]) := rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goal ← goal.replaceTargetDefEq (← goal.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [0] (← IO.mkRef 0) goal)
  all_goals first
    | exact hk
    | exact hlen
    | exact hhold _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
    | (apply hsum
       · assumption
       · first
         | apply SliceIndexValue.direct <;> assumption
         | apply SliceIndexValue.captured <;> assumption)

open ElabCallHeight

private theorem sliceIndexValue_height (rc : ElabRec C) (sc : ElabScope) {k xv : RawExpr}
    (h : SliceIndexValue C rc sc k xv) : height xv = 1 := by
  cases h with
  | direct _ direct =>
    cases k <;> first | rfl | simp only [sliceIndexDirect, Bool.false_eq_true] at direct
  | captured => rfl

/-- The production subscript arm only needs agreement on requests below its
entry rank, provided the actual index hoist does not increase height. The
optional declaration and final addition use the index that run returns. -/
theorem hoistWith_sliceIndex_agree_below (rc rd : ElabRec C)
    (stmt stmt' : RawStmt → ElabM (SProg C)) (sc : ElabScope)
    (off len k past : RawExpr)
    (hsize : ∀ kh, Out sc (rc.hoist k) kh → height kh.2 ≤ height k)
    (hhoist : ∀ e, WellFoundedRelation.rel (ElabV2.rank C (.hoist e) sc)
        (ElabV2.rank C (.hoist (.call "#sliceIndex" [off, len, k, past])) sc) →
      Agree sc (rc.hoist e) (rd.hoist e))
    (hstmt : ∀ s, WellFoundedRelation.rel (ElabV2.rank C (.stmt s) sc)
        (ElabV2.rank C (.hoist (.call "#sliceIndex" [off, len, k, past])) sc) →
      Agree sc (stmt s) (stmt' s)) :
    Agree sc
      (hoistWith C {rc with elabStmtsP := elabStmtsPWith C stmt}
        (.call "#sliceIndex" [off, len, k, past]))
      (hoistWith C {rd with elabStmtsP := elabStmtsPWith C stmt'}
        (.call "#sliceIndex" [off, len, k, past])) := by
  have hk : height k < height (.call "#sliceIndex" [off, len, k, past]) :=
    argument_lt_call "#sliceIndex" (by simp)
  apply hoistWith_sliceIndex_agree
  · exact hhoist _ (ElabV2.rank_hoist C sc (.inl hk))
  · intro kh Γ fresh out _ _ _
    apply elabStmtsPWith_agree
    intro s hs
    simp only [sliceIndexDecl, List.mem_singleton] at hs
    subst s
    apply hstmt
    refine ElabV2.rank_written C sc (.inl rfl) rfl ?_
    simpa only [ElabV2.stmtHeight, RawStmt.exprs, Option.toList, heights, Nat.max_zero] using
      Nat.lt_of_le_of_lt (hsize kh out) hk
  · apply hhoist
    exact ElabV2.rank_hoist C sc (.inl (argument_lt_call "#sliceIndex" (by simp)))
  · intro kh xv _ hxv
    apply hhoist
    have bound : height xv ≤ height k := by
      rw [sliceIndexValue_height C _ sc hxv]
      exact height_pos k
    exact ElabV2.rank_hoist C sc (.inl (slice_index_request_lt off len k past xv bound))

end Solidity.ElabAgree
