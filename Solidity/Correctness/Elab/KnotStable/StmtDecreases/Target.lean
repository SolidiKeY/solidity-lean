import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Compound

/-! Statements that write one place: `delete`, a local bound to `x++`, a target
bound to a push, and push arithmetic outside `unchecked`. Their hoists come
first, and the final arm calls nothing. -/

namespace Solidity.ElabAgree.StmtDecreases

open Semantics ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- What follows the statement's hoists: checks, the callback-free final arm, shapes. -/
scoped macro "target_finish" : tactic => `(tactic|
  (repeat' first
     | exact .const _ _ _ _
     | refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
     | refine .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_)
         fun _ _ _ _ => ?_))

/-- `delete_hoist` for any hoist of the target. -/
theorem delete_hoist_any (e : RawExpr) {sc} (h : Hoists k B sc e)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P e' st memo, Below C k B (fun K => G K (P, .delete e')) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (.delete e) >>= G K) sc st memo := by
  simp only [StmtConditional.statementPrepare_eq]
  unfold hoistStmtWith
  dsimp only
  simp only [bind_assoc]
  refine .bind (h _ _) fun _ _ _ _ => ?_
  split <;> simp only [if_true, Bool.false_eq_true, if_false, bind_assoc, pure_bind]
  · exact tail _ _ _ _
  · refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    split
    · exact .refused _ _ _ _ _
    · exact tail _ _ _ _

/-- The target of `delete` is hoisted, checked to be a place, and kept. -/
theorem delete_hoist (e : RawExpr) (hq : quiet e = true)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (sc st memo)
    (h : ∀ r ∈ requests C e, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩)
    (tail : ∀ P e' st memo, Below C k B (fun K => G K (P, .delete e')) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (.delete e) >>= G K) sc st memo :=
  delete_hoist_any e (quiet_hoists ⟨hq, h⟩) G st memo tail

/-- `x = e++;` hoists the place alone. -/
theorem assignIncDec_shape (x : RawExpr) (op : IncDec) (e : RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.assignIncDec x op e) = (callBodyRec C K).hoist e >>= fun v =>
      pure (v.1, .assignIncDec x op v.2) := by
  rw [StmtConditional.statementPrepare_eq]; rfl

/-- Push increments hoist the array. -/
theorem pushIncDec_shape (op : IncDec) (e : RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.pushIncDec op e) = (callBodyRec C K).hoist e >>= fun v =>
      pure (v.1, .pushIncDec op v.2) := by
  rw [StmtConditional.statementPrepare_eq]; rfl

/-- A bound push hoists its array before the target. -/
theorem assignPush_shape (l e : RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.assignPush l e) = (callBodyRec C K).hoist e >>= fun v =>
      (callBodyRec C K).hoist l >>= fun w => pure (v.1 ++ w.1, .assignPush w.2 v.2) := by
  rw [StmtConditional.statementPrepare_eq]; rfl

/-- `delete_below` for any hoist of the expressions. -/
theorem delete_hoists (e : RawExpr) (sc st memo)
    (own : ∀ e', Prepared C sc st.1 (.delete e) (.delete e') → Hoists k B sc e') :
    Below C k B (fun K => knotF C K (.stmt (.delete e))) sc st memo := by
  own_preprocess
  all_goals
    have facts := own _ own_recorded
    refine delete_hoist_any _ facts _ _ _ fun _ _ _ _ => ?_
    target_finish

/-- `delete e;`: the place's requests only. -/
theorem delete_below (e : RawExpr) (sc st memo)
    (own : ∀ e', Prepared C sc st.1 (.delete e) (.delete e') → quiet e' = true ∧
      ∀ r ∈ requests C e', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.delete e))) sc st memo :=
  delete_hoists e sc st memo (fun _ h => quiet_hoists (own _ h))

/-- `assignIncDec_below` for any hoist of the expressions. -/
theorem assignIncDec_hoists (x : RawExpr) (op : IncDec) (e : RawExpr) (sc st memo)
    (own : ∀ x' e', Prepared C sc st.1 (.assignIncDec x op e) (.assignIncDec x' op e') →
      Hoists k B sc e') :
    Below C k B (fun K => knotF C K (.stmt (.assignIncDec x op e))) sc st memo := by
  pair_preprocess
  all_goals
    have facts := own _ _ own_recorded
    simp only [assignIncDec_shape, bind_assoc, pure_bind]
    refine .bind (facts _ _) fun _ _ _ _ => ?_
    target_finish

/-- `x = e++;`: the place's requests only; the local stays. -/
theorem assignIncDec_below (x : RawExpr) (op : IncDec) (e : RawExpr) (sc st memo)
    (own : ∀ x' e', Prepared C sc st.1 (.assignIncDec x op e) (.assignIncDec x' op e') →
      quiet e' = true ∧ ∀ r ∈ requests C e', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.assignIncDec x op e))) sc st memo :=
  assignIncDec_hoists x op e sc st memo (fun _ _ h => quiet_hoists (own _ _ h))

/-- `assignPush_below` for any hoist of the expressions. -/
theorem assignPush_hoists (l e : RawExpr) (sc st memo)
    (own : ∀ l' e', Prepared C sc st.1 (.assignPush l e) (.assignPush l' e') →
      ∀ a, a = l' ∨ a = e' → Hoists k B sc a) :
    Below C k B (fun K => knotF C K (.stmt (.assignPush l e))) sc st memo := by
  pair_preprocess
  all_goals
    have facts := own _ _ own_recorded
    simp only [assignPush_shape, bind_assoc, pure_bind]
    refine .bind (facts _ (.inr rfl) _ _) fun _ _ _ _ => ?_
    refine .bind (facts _ (.inl rfl) _ _) fun _ _ _ _ => ?_
    target_finish

/-- `l = e.push();`: the array's requests, then the target's. -/
theorem assignPush_below (l e : RawExpr) (sc st memo)
    (own : ∀ l' e', Prepared C sc st.1 (.assignPush l e) (.assignPush l' e') →
      ∀ a, a = l' ∨ a = e' → quiet a = true ∧ ∀ r ∈ requests C a, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.assignPush l e))) sc st memo :=
  assignPush_hoists l e sc st memo fun _ _ h a ha => quiet_hoists (own _ _ h a ha)

/-- `pushIncDec_below` for any hoist of the expressions. -/
theorem pushIncDec_hoists (op : IncDec) (e : RawExpr) (sc st memo) (checked : sc.unchecked = false)
    (own : ∀ e', Prepared C sc st.1 (.pushIncDec op e) (.pushIncDec op e') → Hoists k B sc e') :
    Below C k B (fun K => knotF C K (.stmt (.pushIncDec op e))) sc st memo := by
  own_preprocess
  all_goals first
    | (rename_i test; rw [checked] at test; cases test; done)
    | skip
  all_goals
    have facts := own _ own_recorded
    simp only [pushIncDec_shape, bind_assoc, pure_bind]
    refine .bind (facts _ _) fun _ _ _ _ => ?_
    target_finish

/-- `e.push()++;` outside `unchecked`: the array's requests only. -/
theorem pushIncDec_below (op : IncDec) (e : RawExpr) (sc st memo) (checked : sc.unchecked = false)
    (own : ∀ e', Prepared C sc st.1 (.pushIncDec op e) (.pushIncDec op e') → quiet e' = true ∧
      ∀ r ∈ requests C e', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.pushIncDec op e))) sc st memo :=
  pushIncDec_hoists op e sc st memo checked (fun _ h => quiet_hoists (own _ h))

/-- `pushOpAssign_below` for any hoist of the expressions. -/
theorem pushOpAssign_hoists (op : BinOp) (e r : RawExpr) (sc st memo) (checked : sc.unchecked = false)
    (own : ∀ e' r', Prepared C sc st.1 (.pushOpAssign op e r) (.pushOpAssign op e' r') →
      ∀ a, a = e' ∨ a = r' → Hoists k B sc a) :
    Below C k B (fun K => knotF C K (.stmt (.pushOpAssign op e r))) sc st memo := by
  pair_preprocess
  all_goals first
    | (rename_i test; rw [checked] at test; cases test; done)
    | skip
  all_goals
    have facts := own _ _ own_recorded
    refine pair_hoists op (.inr rfl) _ _ (facts _ (.inl rfl)) (facts _ (.inr rfl)) _ _ _ fun _ _ _ _ _ => ?_
    target_finish

/-- `e.push() op= r;` outside `unchecked`: the value's requests, then the array's. -/
theorem pushOpAssign_below (op : BinOp) (e r : RawExpr) (sc st memo) (checked : sc.unchecked = false)
    (own : ∀ e' r', Prepared C sc st.1 (.pushOpAssign op e r) (.pushOpAssign op e' r') →
      ∀ a, a = e' ∨ a = r' → quiet a = true ∧ ∀ r ∈ requests C a, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.pushOpAssign op e r))) sc st memo :=
  pushOpAssign_hoists op e r sc st memo checked fun _ _ h a ha => quiet_hoists (own _ _ h a ha)

end Solidity.ElabAgree.StmtDecreases
