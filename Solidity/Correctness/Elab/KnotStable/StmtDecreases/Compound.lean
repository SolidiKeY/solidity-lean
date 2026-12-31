import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Place

/-! The preparation of `.opAssign` and `.pushOpAssign` hoists the value before
the target. The `Hoists` certificates cover callbacks in both hoists, including
generated statements. For the final arm of `.opAssign op`, `compound_arm`
shows it adds no callback when `op.hasCompoundAssign = true`. -/

namespace Solidity.ElabAgree.StmtDecreases

open ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The final arm of `.opAssign op` makes no callback when `op.hasCompoundAssign = true`. -/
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

theorem pair_hoists {w : RawExpr → RawExpr → RawStmt} (op : BinOp)
    (form : w = .opAssign op ∨ w = .pushOpAssign op) (l r : RawExpr) {sc} (hl : Hoists k B sc l) (hr : Hoists k B sc r)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P l' r' st memo, Below C k B (fun K => G K (P, w l' r')) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (w l r) >>= G K) sc st memo := by
  simp only [pair_shape op form, bind_assoc, pure_bind]
  refine .bind (hr _ _) fun _ _ _ _ => ?_
  refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
  exact .bind (hl _ _) fun _ _ _ _ => tail _ _ _ _ _

/-- `pair_hoists` where the expressions are `quiet`. -/
theorem pair_hoist {w : RawExpr → RawExpr → RawStmt} (op : BinOp)
    (form : w = .opAssign op ∨ w = .pushOpAssign op) (l r : RawExpr) (ql : quiet l = true) (qr : quiet r = true)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (sc st memo)
    (req : ∀ e ∈ requests C l ++ requests C r, ∀ st memo, B ⟨.hoist e, sc, st, memo⟩)
    (tail : ∀ P l' r' st memo, Below C k B (fun K => G K (P, w l' r')) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (w l r) >>= G K) sc st memo :=
  pair_hoists op form l r (quiet_hoists ⟨ql, fun e he => req e (by simp [he])⟩)
    (quiet_hoists ⟨qr, fun e he => req e (by simp [he])⟩) G st memo tail

/-- `l op= r;` when `op.hasCompoundAssign = true`. -/
theorem opAssign_hoists (op : BinOp) (l r : RawExpr) (sc st memo)
    (compound : op.hasCompoundAssign = true)
    (own : ∀ l' r', Prepared C sc st.1 (.opAssign op l r) (.opAssign op l' r') →
      Hoists k B sc l' ∧ Hoists k B sc r') :
    Below C k B (fun K => knotF C K (.stmt (.opAssign op l r))) sc st memo := by
  pair_preprocess
  all_goals
    obtain ⟨hl, hr⟩ := own _ _ own_recorded
    refine pair_hoists op (.inl rfl) _ _ hl hr _ _ _ fun _ _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    exact .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq])
      (compound_arm op _ _ _ _ _ compound)) fun _ _ _ _ =>
        .bind (.const _ _ _ _) fun _ _ _ _ => .const _ _ _ _

/-- `opAssign_hoists` where the expressions are `quiet`. -/
theorem opAssign_below (op : BinOp) (l r : RawExpr) (sc st memo)
    (compound : op.hasCompoundAssign = true)
    (own : ∀ l' r', Prepared C sc st.1 (.opAssign op l r) (.opAssign op l' r') →
      (quiet l' = true ∧ quiet r' = true) ∧
        ∀ e ∈ requests C l' ++ requests C r', ∀ st memo, B ⟨.hoist e, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.opAssign op l r))) sc st memo :=
  opAssign_hoists op l r sc st memo compound fun l' r' h =>
    have ⟨⟨ql, qr⟩, req⟩ := own l' r' h
    ⟨quiet_hoists ⟨ql, fun e he => req e (by simp [he])⟩, quiet_hoists ⟨qr, fun e he => req e (by simp [he])⟩⟩

end Solidity.ElabAgree.StmtDecreases
