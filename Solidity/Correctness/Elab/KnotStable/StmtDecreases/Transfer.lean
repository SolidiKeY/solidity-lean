import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Callee
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Target

/-! `e.transfer(a);`: production tests the callee's shape between its passes, so
the shape is followed through them; then the receiver's hoists, the amount's, and
an arm that calls nothing. -/

namespace Solidity.ElabAgree.StmtDecreases

open Semantics ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- Hoisting a list requests what its elements do. -/
theorem hoistArgs_below {sc} (as : List RawExpr) (h : ∀ a ∈ as, Hoists k B sc a) (st memo) :
    Below C k B (fun K => hoistArgsWith C (callBodyRec C K).hoist as) sc st memo := by
  induction as generalizing st memo with
  | nil => exact .const (pure ([], [])) _ _ _
  | cons a as ih =>
    simp only [hoistArgsWith]
    refine .bind (h a (by simp) _ _) fun v _ _ _ => ?_
    refine .ite (fun _ => ?_) fun _ => ?_ <;>
      exact .bind (.const _ _ _ _) fun _ _ _ _ =>
        .bind (ih (fun b hb => h b (by simp [hb])) _ _) fun _ _ _ _ => .const _ _ _ _

/-- The receiver first, then the arguments. -/
theorem transferArgs_shape (e : RawExpr) (as : List RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.call (.field e "transfer") as) = (callBodyRec C K).hoist e >>= fun v =>
      captureBefore C v.2 as >>= fun c => hoistArgsWith C (callBodyRec C K).hoist as >>= fun w =>
        pure (v.1 ++ c.1 ++ w.1, .call (.field c.2 "transfer") w.2) := by
  rw [StmtConditional.statementPrepare_eq]; cases e <;> rfl

/-- The receiver first, then the amount. -/
theorem transfer_shape (e a : RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.call (.field e "transfer") [a]) = (callBodyRec C K).hoist e >>= fun v =>
      captureBefore C v.2 [a] >>= fun c => hoistArgsWith C (callBodyRec C K).hoist [a] >>= fun w =>
        pure (v.1 ++ c.1 ++ w.1, .call (.field c.2 "transfer") w.2) :=
  transferArgs_shape e [a] K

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

/-- The stages after the first pass, up to the empty tail. -/
local macro "transfer_rest" pass₁:ident own:ident : tactic => `(tactic|
  (repeat refine Below.known rfl ?_
   recorded_pass pass₂
   obtain ⟨_, one, outer⟩ := bind_ok pass₂
   obtain ⟨_, _, eq⟩ := bind_ok outer; cases eq
   have shape₂ := fnPure_member (.inl rfl) one
   repeat refine Below.known rfl ?_
   recorded_pass pass₃
   obtain ⟨_, _, eq, shape₃, _⟩ := bytes_member (.inl rfl) shape₂ pass₃; cases eq
   clear outer one shape₂
   rcases shape₃ with ⟨_, eq⟩ | ⟨_, _, _, eq⟩ <;> cases eq
   all_goals
     repeat refine Below.known rfl ?_
     refine Below.ite (fun _ => ?_) (fun _ => ?_)
   all_goals
     repeat refine Below.known rfl ?_
     check_stage
     repeat refine Below.known rfl ?_
     recorded_pass pass₄
     obtain ⟨_, narrow, outer⟩ := bind_ok pass₄
     obtain ⟨_, _, eq⟩ := bind_ok outer; cases eq
     first
     | (have refusal := narrow_computed narrow
        refine computed_below _ _ refusal _ _ _ _ fun _ _ => ?_
        refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
        refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
        refine .bind (computed_final _ _ refusal _ _ _) fun _ _ _ _ => ?_
        target_finish)
     | (rw [narrowPure_field] at narrow
        obtain ⟨_, _, eq⟩ := bind_ok narrow; cases eq
        have facts := $own _ _ ⟨_, _, _, $pass₁, pass₂, pass₃, pass₄⟩
        simp only [transferArgs_shape, bind_assoc, pure_bind]
        refine .bind (facts.1 _ _) fun _ _ _ _ => ?_
        refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
        refine .bind (hoistArgs_below _ facts.2 _ _) fun _ _ _ _ => ?_
        refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
        refine .bind (transfer_final _ _ _ _ _) fun _ _ _ _ => ?_
        target_finish)))

/-- `e.transfer(as);`: the receiver's requests, then the arguments'; nothing where the
passes pack the callee, as the statement is then refused. -/
theorem transferArgs_below (e : RawExpr) (as : List RawExpr) (sc st memo)
    (own : ∀ e' as', Prepared C sc st.1 (.call (.field e "transfer") as) (.call (.field e' "transfer") as') →
      Hoists k B sc e' ∧ ∀ a ∈ as', Hoists k B sc a) :
    Below C k B (fun K => knotF C K (.stmt (.call (.field e "transfer") as))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun s _ _ run => ?_
  obtain ⟨pass₁, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨f, hf, outer⟩ := bind_ok pass₁
  obtain ⟨_, _, eq⟩ := bind_ok outer; cases eq
  obtain ⟨e', rfl⟩ := orderNamed_field hf
  clear hf outer
  repeat refine Below.known rfl ?_
  split <;> rename_i eq
  · cases eq; rw [if_neg (by simp [builtinMember])]
    transfer_rest pass₁ own
  · cases eq
  · clear eq
    transfer_rest pass₁ own

/-- The passes keep the number of arguments at one. -/
theorem prepared_one {sc : ElabScope} {Γ : ECtx} {e e' a : RawExpr} {as' : List RawExpr}
    (prep : Prepared C sc Γ (.call (.field e "transfer") [a]) (.call (.field e' "transfer") as')) : ∃ a', as' = [a'] := by
  obtain ⟨_, _, _, one, two, three, four⟩ := prep
  obtain ⟨_, hf, h⟩ := bind_ok one
  obtain ⟨_, args, eq⟩ := bind_ok h; cases eq
  obtain ⟨_, rfl⟩ := orderNamed_field hf
  obtain ⟨_, rfl⟩ := mapM_one args
  obtain ⟨_, hf, h⟩ := bind_ok two
  obtain ⟨_, args, eq⟩ := bind_ok h; cases eq
  obtain ⟨_, rfl⟩ := mapM_one args
  obtain ⟨_, _, rfl, _, keep⟩ := bytes_member (.inl rfl) (fnPure_member (.inl rfl) hf) three
  obtain ⟨_, rfl⟩ := keep _ rfl
  obtain ⟨_, _, h⟩ := bind_ok four
  obtain ⟨_, args, eq⟩ := bind_ok h; cases eq
  exact mapM_one args

/-- `e.transfer(a);`: the receiver's requests, then the amount's. -/
theorem transfer_hoists (e a : RawExpr) (sc st memo)
    (own : ∀ e' a', Prepared C sc st.1 (.call (.field e "transfer") [a]) (.call (.field e' "transfer") [a']) →
      ∀ x, x = e' ∨ x = a' → Hoists k B sc x) :
    Below C k B (fun K => knotF C K (.stmt (.call (.field e "transfer") [a]))) sc st memo :=
  transferArgs_below e [a] sc st memo fun e' as' prep => by
    obtain ⟨a', rfl⟩ := prepared_one prep
    exact ⟨own _ _ prep _ (.inl rfl), fun x m => own _ _ prep x (.inr (List.mem_singleton.mp m))⟩

/-- `transfer_hoists` where the expressions are `quiet`. -/
theorem transfer_below (e a : RawExpr) (sc st memo)
    (own : ∀ e' a', Prepared C sc st.1 (.call (.field e "transfer") [a]) (.call (.field e' "transfer") [a']) →
      ∀ x, x = e' ∨ x = a' → quiet x = true ∧ ∀ r ∈ requests C x, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.call (.field e "transfer") [a]))) sc st memo :=
  transfer_hoists e a sc st memo fun _ _ prep x hx => quiet_hoists (own _ _ prep x hx)

end Solidity.ElabAgree.StmtDecreases
