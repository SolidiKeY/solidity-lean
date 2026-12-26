import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Callee
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Target

/-! `e.transfer(a);`: production tests the callee's shape between its passes, so
the shape is followed through them; then the receiver's hoists, the amount's, and
an arm that calls nothing. -/

namespace Solidity.ElabAgree.StmtDecreases

open Semantics ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The receiver first, then the amount. -/
theorem transfer_shape (e a : RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.call (.field e "transfer") [a]) = (callBodyRec C K).hoist e >>= fun v =>
      captureBefore C v.2 [a] >>= fun c => hoistArgsWith C (callBodyRec C K).hoist [a] >>= fun w =>
        pure (v.1 ++ c.1 ++ w.1, .call (.field c.2 "transfer") w.2) := by
  rw [StmtConditional.statementPrepare_eq]; cases e <;> rfl

/-- The arm of a transfer calls nothing. -/
theorem transfer_final (e : RawExpr) (as : List RawExpr) (sc st memo) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.call (.field e "transfer") as)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  unfold elabStmt1With
  dsimp only
  split <;> first
    | exact .const _ _ _ _
    | (rename_i eq; simp at eq; done)

/-- A computed callee is refused, with nothing hoisted. -/
theorem computed_below (w : RawExpr) (as : List RawExpr) (h : computed w = true)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (sc st memo)
    (tail : ∀ st memo, Below C k B (fun K => G K ([], .call w as)) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (.call w as) >>= G K) sc st memo := by
  have same (K : DecodeKnot C) : (callBodyRec C K).hoistStmt (.call w as) = pure ([], .call w as) := by
    rw [StmtConditional.statementPrepare_eq]; cases w <;> first | rfl | cases h
  simp only [same, pure_bind]
  exact tail st memo

theorem computed_final (w : RawExpr) (as : List RawExpr) (h : computed w = true) (sc st memo) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.call w as)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  unfold elabStmt1With
  split <;> first
    | exact .const _ _ _ _
    | (rename_i eq; cases eq <;> cases h)

/-- One recorded rewriting pass. -/
local macro "transfer_pass" fact:ident : tactic => `(tactic|
  (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
   obtain ⟨$fact, same⟩ := lift_ok run; cases same; clear run))

/-- The stages after the first pass, up to the empty tail. -/
local macro "transfer_rest" pass₁:ident own:ident : tactic => `(tactic|
  (repeat refine Below.known rfl ?_
   transfer_pass pass₂
   obtain ⟨_, one, outer⟩ := bind_ok pass₂
   obtain ⟨_, single, eq⟩ := bind_ok outer; cases eq
   obtain ⟨_, eq⟩ := mapM_one single; cases eq
   have shape₂ := fnPure_callee one
   repeat refine Below.known rfl ?_
   transfer_pass pass₃
   obtain ⟨_, _, eq, shape₃⟩ := bytes_callee shape₂ pass₃; cases eq
   clear outer one single shape₂
   rcases shape₃ with ⟨_, eq⟩ | ⟨_, _, _, eq⟩ <;> cases eq
   all_goals
     repeat refine Below.known rfl ?_
     refine Below.ite (fun _ => ?_) (fun _ => ?_)
   all_goals
     repeat refine Below.known rfl ?_
     check_stage
     repeat refine Below.known rfl ?_
     transfer_pass pass₄
     obtain ⟨_, narrow, outer⟩ := bind_ok pass₄
     obtain ⟨_, one, eq⟩ := bind_ok outer; cases eq
     first
     | (have refusal := narrow_computed narrow
        refine computed_below _ _ refusal _ _ _ _ fun _ _ => ?_
        refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
        refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
        refine .bind (computed_final _ _ refusal _ _ _) fun _ _ _ _ => ?_
        target_finish)
     | (rw [narrowPure_field] at narrow
        obtain ⟨_, _, eq⟩ := bind_ok narrow; cases eq
        obtain ⟨_, eq⟩ := mapM_one one; cases eq
        have facts := $own _ _ ⟨_, _, _, $pass₁, pass₂, pass₃, pass₄⟩
        simp only [transfer_shape, bind_assoc, pure_bind]
        refine .bind (hoist_below _ (facts _ (.inl rfl)).1 _ _ _ (facts _ (.inl rfl)).2) fun _ _ _ _ => ?_
        refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
        simp only [hoistArgsWith, bind_assoc, pure_bind]
        refine .bind (hoist_below _ (facts _ (.inr rfl)).1 _ _ _ (facts _ (.inr rfl)).2) fun _ _ _ _ => ?_
        refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
        refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
        refine .bind (transfer_final _ _ _ _ _) fun _ _ _ _ => ?_
        target_finish)))

/-- `e.transfer(a);`: the receiver's requests, then the amount's; nothing where the
passes pack the callee, as the statement is then refused. -/
theorem transfer_below (e a : RawExpr) (sc st memo)
    (own : ∀ e' a', Prepared C sc st.1 (.call (.field e "transfer") [a]) (.call (.field e' "transfer") [a']) →
      ∀ x, x = e' ∨ x = a' → quiet x = true ∧ ∀ r ∈ requests C x, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.call (.field e "transfer") [a]))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun s _ _ run => ?_
  obtain ⟨pass₁, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨f, hf, outer⟩ := bind_ok pass₁
  obtain ⟨as, has, eq⟩ := bind_ok outer; cases eq
  obtain ⟨e', rfl⟩ := orderNamed_field hf
  obtain ⟨_, rfl⟩ := mapM_one has
  clear hf has outer
  repeat refine Below.known rfl ?_
  split <;> rename_i eq
  · cases eq; rw [if_neg (by simp [builtinMember])]
    transfer_rest pass₁ own
  · cases eq
  · clear eq
    transfer_rest pass₁ own

end Solidity.ElabAgree.StmtDecreases
