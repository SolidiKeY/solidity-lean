import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Own

/-! Checked compound assignments: the value's requests, then the target's. -/

namespace Solidity.ElabAgree.StmtDecreases

open ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- As `own_stage`, for the rewriting passes of a statement of two expressions. -/
local macro "pair_stage" : tactic => `(tactic|
  first
  | refine Below.known rfl ?_
  | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
     obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
     obtain ⟨_, outer, eq⟩ := bind_ok fact
     obtain ⟨_, _, outer⟩ := bind_ok outer
     obtain ⟨_, _, outer⟩ := bind_ok outer; cases outer
     obtain ⟨_, _, eq⟩ := bind_ok eq; cases eq)
  | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
     obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
     obtain ⟨_, _, eq⟩ := bind_ok fact
     obtain ⟨_, _, eq⟩ := bind_ok eq; cases eq)
  | own_stage)

/-- The final arm of a checked compound assignment calls nothing. -/
theorem compound_arm (op : BinOp) (l r : RawExpr) (sc st memo)
    (compound : op.hasCompoundAssign = true) :
    Below C k B (fun K => elabStmt1With C (callBodyRec C K) (.opAssign op l r)) sc st memo := by
  cases op <;> first | cases compound; done | exact .const _ _ _ _

/-- The value is hoisted, captured where the target has effects, and then the target. -/
theorem pair_shape (op : BinOp) (l r : RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.opAssign op l r) = (callBodyRec C K).hoist r >>= fun v =>
      (if l.hasIncDec then captureExpr C v.2 else pure ([], v.2)) >>= fun w =>
        (callBodyRec C K).hoist l >>= fun u => pure (v.1 ++ w.1 ++ u.1, .opAssign op u.2 w.2) := by
  rw [StmtConditional.statementPrepare_eq]
  unfold hoistStmtWith
  dsimp only
  cases l.hasIncDec <;> rfl

theorem pair_hoist (op : BinOp) (l r : RawExpr) (ql : quiet l = true) (qr : quiet r = true)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (sc st memo)
    (req : ∀ e ∈ requests C l ++ requests C r, ∀ st memo, B ⟨.hoist e, sc, st, memo⟩)
    (tail : ∀ P l' r' st memo, Below C k B (fun K => G K (P, .opAssign op l' r')) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (.opAssign op l r) >>= G K) sc st memo := by
  simp only [pair_shape, bind_assoc, pure_bind]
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
  refine .transfer (fun K => elabStmtPClosedWith_fallback C _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' first
    | pair_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
    have facts := own _ _ own_recorded
    obtain ⟨⟨ql, qr⟩, req⟩ := facts
    refine pair_hoist op _ _ ql qr _ _ _ _ req fun _ _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    exact .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq])
      (compound_arm op _ _ _ _ _ compound)) fun _ _ _ _ =>
        .bind (.const _ _ _ _) fun _ _ _ _ => .const _ _ _ _

end Solidity.ElabAgree.StmtDecreases
