import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Place

/-! Checked compound assignments: the value's requests, then the target's. -/

namespace Solidity.ElabAgree.StmtDecreases

open ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The final arm of a checked compound assignment calls nothing. -/
theorem compound_arm (op : BinOp) (l r : RawExpr) (sc st memo)
    (compound : op.hasCompoundAssign = true) :
    Below C k B (fun K => elabStmt1With C (callBodyRec C K) (.opAssign op l r)) sc st memo := by
  cases op <;> first | cases compound; done | exact .const _ _ _ _

/-- The value is hoisted, captured where the target has effects, and then the target. -/
theorem pair_shape {w : RawExpr → RawExpr → RawStmt} (op : BinOp)
    (form : w = .opAssign op ∨ w = .pushOpAssign op) (l r : RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (w l r) = (callBodyRec C K).hoist r >>= fun v =>
      (if l.hasIncDec then captureExpr C v.2 else pure ([], v.2)) >>= fun c =>
        (callBodyRec C K).hoist l >>= fun u => pure (v.1 ++ c.1 ++ u.1, w u.2 c.2) := by
  rcases form with rfl | rfl <;> rw [StmtConditional.statementPrepare_eq]
  all_goals
    unfold hoistStmtWith
    dsimp only
    cases l.hasIncDec <;> rfl

theorem pair_hoist {w : RawExpr → RawExpr → RawStmt} (op : BinOp)
    (form : w = .opAssign op ∨ w = .pushOpAssign op) (l r : RawExpr) (ql : quiet l = true) (qr : quiet r = true)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (sc st memo)
    (req : ∀ e ∈ requests C l ++ requests C r, ∀ st memo, B ⟨.hoist e, sc, st, memo⟩)
    (tail : ∀ P l' r' st memo, Below C k B (fun K => G K (P, w l' r')) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (w l r) >>= G K) sc st memo := by
  simp only [pair_shape op form, bind_assoc, pure_bind]
  refine .bind (hoist_below _ qr sc _ _ fun e he => req e (by simp [he])) fun _ _ _ _ => ?_
  refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
  exact .bind (hoist_below _ ql sc _ _ fun e he => req e (by simp [he])) fun _ _ _ _ => tail _ _ _ _ _

/-- `l op= r;` for an operation with its own compound form. -/
theorem opAssign_below (op : BinOp) (l r : RawExpr) (sc st memo)
    (compound : op.hasCompoundAssign = true)
    (own : ∀ l' r', Prepared C sc st.1 (.opAssign op l r) (.opAssign op l' r') →
      (quiet l' = true ∧ quiet r' = true) ∧
        ∀ e ∈ requests C l' ++ requests C r', ∀ st memo, B ⟨.hoist e, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.opAssign op l r))) sc st memo := by
  pair_preprocess
  all_goals
    have facts := own _ _ own_recorded
    obtain ⟨⟨ql, qr⟩, req⟩ := facts
    refine pair_hoist op (.inl rfl) _ _ ql qr _ _ _ _ req fun _ _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    exact .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq])
      (compound_arm op _ _ _ _ _ compound)) fun _ _ _ _ =>
        .bind (.const _ _ _ _) fun _ _ _ _ => .const _ _ _ _

end Solidity.ElabAgree.StmtDecreases
