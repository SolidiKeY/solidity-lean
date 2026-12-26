import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Target

/-! Discarded operands, sends that do not forward all the gas, `T memory x;` and `return e;`:
at most their operands' hoists, then an arm that calls nothing. -/

namespace Solidity.ElabAgree.StmtDecreases

open Semantics ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- `return e;` outside a function's body is refused before anything is reached. -/
theorem ret_below (e : RawExpr) (sc st memo) :
    Below C k B (fun K => knotF C K (.stmt (.ret (some e)))) sc st memo := by
  own_preprocess

/-- `T memory x;`: no callback. -/
theorem declMemory_below (T : RawTy) (x : String) (sc st memo) :
    Below C k B (fun K => knotF C K (.stmt (.declMemory T x none))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  dsimp only
  split
  · rename_i h; cases h
  repeat' first
    | check_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
     refine .bind (.transfer (fun K => by
       rw [StmtConditional.statementPrepare_eq]; unfold hoistStmtWith; rfl) (.const (pure ([], _)) _ _ _))
       fun _ _ _ run => ?_
     cases run
     target_finish

omit [FreshNames] in
/-- A loop over a list, from a certificate of each step. -/
theorem forIn_below {α β : Type} (f : DecodeKnot C → α → β → ElabM (ForInStep β)) (l : List α) (sc : ElabScope)
    (h : ∀ a ∈ l, ∀ b st memo, Below C k B (fun K => f K a b) sc st memo) (b : β) (st memo) :
    Below C k B (fun K => forIn l b (f K)) sc st memo := by
  induction l generalizing b st memo with
  | nil => exact .const _ _ _ _
  | cons a l ih =>
    simp only [List.forIn_cons]
    refine .bind (h a (by simp) b st memo) fun v st memo _ => ?_
    cases v with
    | done => exact .const _ _ _ _
    | yield b => exact ih (fun a ha => h a (by simp [ha])) b st memo

/-- The hoists of operands evaluated in order, each held before the next. -/
theorem eager_below (args : List RawExpr) (discard : Bool) (expected : List (Option PrimTy)) (sc : ElabScope)
    (h : ∀ a ∈ args, quiet a = true ∧ ∀ r ∈ requests C a, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) (st memo) :
    Below C k B (fun K => eagerArgsWith C (callBodyRec C K).hoist args discard expected) sc st memo := by
  unfold eagerArgsWith
  refine .bind (forIn_below _ _ sc (fun x hx b st memo => ?_) _ _ _) fun _ _ _ _ => .const _ _ _ _
  have facts := h x.1 (List.fst_mem_of_mem_zipIdx hx)
  exact .bind (hoist_below _ facts.1 sc st memo facts.2) fun _ _ _ _ => .const _ _ _ _

/-- Dropped operands are hoisted in order. -/
theorem eval_shape (args : List RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.eval args) = eagerArgsWith C (callBodyRec C K).hoist args true >>= fun v =>
      pure (v.1, .eval []) := by
  rw [StmtConditional.statementPrepare_eq]; rfl

/-- Operands evaluated and dropped: their requests only. -/
theorem eval_below (args : List RawExpr) (sc st memo)
    (own : ∀ args', Prepared C sc st.1 (.eval args) (.eval args') → ∀ a ∈ args',
      quiet a = true ∧ ∀ r ∈ requests C a, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.eval args))) sc st memo := by
  own_preprocess
  all_goals
    simp only [eval_shape, bind_assoc, pure_bind]
    refine .bind (eager_below _ _ _ sc (own _ own_recorded) _ _) fun _ _ _ _ => ?_
    target_finish

/-- A send hoists its receiver before its amount. -/
theorem send_shape (T : Option RawTy) (x r a : RawExpr) (g : Bool) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.send T x r a g) = (callBodyRec C K).hoist r >>= fun v =>
      captureBefore C v.2 [a] >>= fun c => (callBodyRec C K).hoist a >>= fun w =>
        pure (v.1 ++ c.1 ++ w.1, .send T x c.2 w.2 g) := by
  rw [StmtConditional.statementPrepare_eq]; rfl

/-- The arm of a send that does not forward all the gas calls nothing. -/
theorem send_final (T : Option RawTy) (x r a : RawExpr) (sc st memo) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.send T x r a false)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  unfold elabStmt1With
  dsimp only
  repeat' first
    | exact .const _ _ _ _
    | refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    | split

/-- `x = r.send(a);`: the receiver's requests, then the amount's. -/
theorem send_below (T : Option RawTy) (x r a : RawExpr) (sc st memo)
    (own : ∀ x' r' a', Prepared C sc st.1 (.send T x r a false) (.send T x' r' a' false) → ∀ e, e = r' ∨ e = a' →
      quiet e = true ∧ ∀ r ∈ requests C e, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.send T x r a false))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' first
    | refine Below.known rfl ?_
    | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
       obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
       first
       | (obtain ⟨_, outer, eq⟩ := bind_ok fact
          obtain ⟨_, _, outer⟩ := bind_ok outer
          obtain ⟨_, _, outer⟩ := bind_ok outer
          obtain ⟨_, _, outer⟩ := bind_ok outer; cases outer; cases eq)
       | (obtain ⟨_, _, eq⟩ := bind_ok fact
          obtain ⟨_, _, eq⟩ := bind_ok eq
          obtain ⟨_, _, eq⟩ := bind_ok eq; cases eq))
    | check_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
    have facts := own _ _ _ own_recorded
    simp only [send_shape, bind_assoc, pure_bind]
    refine .bind (hoist_below _ (facts _ (.inl rfl)).1 sc _ _ (facts _ (.inl rfl)).2) fun _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (hoist_below _ (facts _ (.inr rfl)).1 sc _ _ (facts _ (.inr rfl)).2) fun _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (send_final _ _ _ _ _ _ _) fun _ _ _ _ => ?_
    target_finish

end Solidity.ElabAgree.StmtDecreases
