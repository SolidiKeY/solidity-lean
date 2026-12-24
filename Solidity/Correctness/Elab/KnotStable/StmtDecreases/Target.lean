import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Place

/-! Statements that write one place: `delete`, a local bound to `x++`, a target
bound to a push, and push arithmetic outside `unchecked`. Their hoists come
first, and the final arm calls nothing. -/

namespace Solidity.ElabAgree.StmtDecreases

open Semantics ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- What follows the statement's hoists: checks, the callback-free final arm, shapes. -/
local macro "target_finish" : tactic => `(tactic|
  (repeat' first
     | exact .const _ _ _ _
     | refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
     | refine .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_)
         fun _ _ _ _ => ?_))

/-- The target of `delete` is hoisted, checked to be a place, and kept. -/
theorem delete_hoist (e : RawExpr) (hq : quiet e = true)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (sc st memo)
    (h : ∀ r ∈ requests C e, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩)
    (tail : ∀ P e' st memo, Below C k B (fun K => G K (P, .delete e')) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (.delete e) >>= G K) sc st memo := by
  simp only [StmtConditional.statementPrepare_eq]
  unfold hoistStmtWith
  dsimp only
  simp only [bind_assoc]
  refine .bind (hoist_below e hq sc st memo h) fun _ _ _ _ => ?_
  split <;> simp only [if_true, Bool.false_eq_true, if_false, bind_assoc, pure_bind]
  · exact tail _ _ _ _
  · refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    split
    · exact .refused _ _ _ _ _
    · exact tail _ _ _ _

/-- The hoists of the two-expression targets, as production orders them. -/
theorem assignIncDec_shape (x : RawExpr) (op : IncDec) (e : RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.assignIncDec x op e) = (callBodyRec C K).hoist e >>= fun v =>
      pure (v.1, .assignIncDec x op v.2) := by
  rw [StmtConditional.statementPrepare_eq]; rfl

theorem pushIncDec_shape (op : IncDec) (e : RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.pushIncDec op e) = (callBodyRec C K).hoist e >>= fun v =>
      pure (v.1, .pushIncDec op v.2) := by
  rw [StmtConditional.statementPrepare_eq]; rfl

theorem assignPush_shape (l e : RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.assignPush l e) = (callBodyRec C K).hoist e >>= fun v =>
      (callBodyRec C K).hoist l >>= fun w => pure (v.1 ++ w.1, .assignPush w.2 v.2) := by
  rw [StmtConditional.statementPrepare_eq]; rfl

theorem pushOpAssign_shape (op : BinOp) (e r : RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.pushOpAssign op e r) = (callBodyRec C K).hoist r >>= fun v =>
      (if e.hasIncDec then captureExpr C v.2 else pure ([], v.2)) >>= fun w =>
        (callBodyRec C K).hoist e >>= fun u => pure (v.1 ++ w.1 ++ u.1, .pushOpAssign op u.2 w.2) := by
  rw [StmtConditional.statementPrepare_eq]
  unfold hoistStmtWith
  dsimp only
  cases e.hasIncDec <;> rfl

/-- `delete e;`: the place's requests only. -/
theorem delete_below (e : RawExpr) (sc st memo)
    (own : ∀ e', Prepared C sc st.1 (.delete e) (.delete e') → quiet e' = true ∧
      ∀ r ∈ requests C e', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.delete e))) sc st memo := by
  own_preprocess
  all_goals
    have facts := own _ own_recorded
    refine delete_hoist _ facts.1 _ _ _ _ facts.2 fun _ _ _ _ => ?_
    target_finish

/-- `x = e++;`: the place's requests only; the local stays. -/
theorem assignIncDec_below (x : RawExpr) (op : IncDec) (e : RawExpr) (sc st memo)
    (own : ∀ x' e', Prepared C sc st.1 (.assignIncDec x op e) (.assignIncDec x' op e') →
      quiet e' = true ∧ ∀ r ∈ requests C e', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.assignIncDec x op e))) sc st memo := by
  pair_preprocess
  all_goals
    have facts := own _ _ own_recorded
    simp only [assignIncDec_shape, bind_assoc, pure_bind]
    refine .bind (hoist_below _ facts.1 sc _ _ facts.2) fun _ _ _ _ => ?_
    target_finish

/-- `l = e.push();`: the array's requests, then the target's. -/
theorem assignPush_below (l e : RawExpr) (sc st memo)
    (own : ∀ l' e', Prepared C sc st.1 (.assignPush l e) (.assignPush l' e') →
      ∀ a, a = l' ∨ a = e' → quiet a = true ∧ ∀ r ∈ requests C a, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.assignPush l e))) sc st memo := by
  pair_preprocess
  all_goals
    have facts := own _ _ own_recorded
    simp only [assignPush_shape, bind_assoc, pure_bind]
    refine .bind (hoist_below _ (facts _ (.inr rfl)).1 sc _ _ (facts _ (.inr rfl)).2) fun _ _ _ _ => ?_
    refine .bind (hoist_below _ (facts _ (.inl rfl)).1 sc _ _ (facts _ (.inl rfl)).2) fun _ _ _ _ => ?_
    target_finish

/-- `e.push()++;` outside `unchecked`: the array's requests only. -/
theorem pushIncDec_below (op : IncDec) (e : RawExpr) (sc st memo) (checked : sc.unchecked = false)
    (own : ∀ e', Prepared C sc st.1 (.pushIncDec op e) (.pushIncDec op e') → quiet e' = true ∧
      ∀ r ∈ requests C e', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.pushIncDec op e))) sc st memo := by
  own_preprocess
  all_goals first
    | (rename_i test; rw [checked] at test; cases test; done)
    | skip
  all_goals
    have facts := own _ own_recorded
    simp only [pushIncDec_shape, bind_assoc, pure_bind]
    refine .bind (hoist_below _ facts.1 sc _ _ facts.2) fun _ _ _ _ => ?_
    target_finish

/-- `e.push() op= r;` outside `unchecked`: the value's requests, then the array's. -/
theorem pushOpAssign_below (op : BinOp) (e r : RawExpr) (sc st memo) (checked : sc.unchecked = false)
    (own : ∀ e' r', Prepared C sc st.1 (.pushOpAssign op e r) (.pushOpAssign op e' r') →
      ∀ a, a = e' ∨ a = r' → quiet a = true ∧ ∀ r ∈ requests C a, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.pushOpAssign op e r))) sc st memo := by
  pair_preprocess
  all_goals first
    | (rename_i test; rw [checked] at test; cases test; done)
    | skip
  all_goals
    have facts := own _ _ own_recorded
    simp only [pushOpAssign_shape, bind_assoc, pure_bind]
    refine .bind (hoist_below _ (facts _ (.inr rfl)).1 sc _ _ (facts _ (.inr rfl)).2) fun _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (hoist_below _ (facts _ (.inl rfl)).1 sc _ _ (facts _ (.inl rfl)).2) fun _ _ _ _ => ?_
    target_finish

end Solidity.ElabAgree.StmtDecreases
