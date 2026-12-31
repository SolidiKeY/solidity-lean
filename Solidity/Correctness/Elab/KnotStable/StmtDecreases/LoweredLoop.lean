import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Place

/-! Lowered loops hoist the condition and clauses before elaborating the body.
Production refuses a nonempty hoisted program fragment. The `Hoists` premises
cover the callbacks reached during these checks, including generated statements. -/

namespace Solidity.ElabAgree.StmtDecreases

open Semantics ElabV2

/-- The specification production reads: `true` where only quantified clauses are given. -/
def loopNormal (a : RawLoopSpec) : RawLoopSpec :=
  if a.inv.isEmpty && !a.qinv.isEmpty then { a with inv := [.bool true] } else a

/-- A specification's hoisted expressions: the conjoined invariant, the
variant's components and the quantified clauses' parts. -/
def clauseHoists (a : RawLoopSpec) : List RawExpr :=
  (match a.inv with
    | [] => []
    | i :: is => [RawExpr.andAll (i :: is).dropLast ((i :: is).getLast?.getD i)]) ++
  ((match a.dec with
    | some (.tuple ds) => ds
    | d => d.toList) ++ a.qinv.flatMap RawInv.exprs)

/-- Every expression a lowered loop hoists. -/
def loopHoists (a : RawLoopSpec) (c : RawExpr) : List RawExpr :=
  c :: clauseHoists (loopNormal a)

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

omit [FreshNames] in
/-- A traversal issues what its elements issue. -/
theorem mapM_below {β γ : Type} {f : DecodeKnot C → β → ElabM γ} {sc : ElabScope} (xs : List β)
    (h : ∀ x ∈ xs, ∀ st memo, Below C k B (fun K => f K x) sc st memo) (st memo) :
    Below C k B (fun K => xs.mapM (f K)) sc st memo := by
  induction xs generalizing st memo with
  | nil => exact .transfer (fun _ => by rw [List.mapM_nil]) (.const (pure []) _ _ _)
  | cons x xs ih =>
    refine .transfer (fun _ => by rw [List.mapM_cons]) ?_
    exact .bind (h x (by simp) _ _) fun _ _ _ _ =>
      .bind (ih (fun y hy => h y (by simp [hy])) _ _) fun _ _ _ _ => .const _ _ _ _

private theorem loopExpr_below {sc : ElabScope} {e : RawExpr} (h : Hoists k B sc e) (Γ : NCtx)
    (p : PrimTy) (what : String) (st memo) :
    Below C k B (fun K => (callBodyRec C K).loopExpr Γ p e what) sc st memo := by
  change Below C k B (fun K => loopExprWith C (callBodyRec C K).hoist Γ p e what) sc st memo
  unfold loopExprWith
  refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
  exact .bind (h _ _) fun _ _ _ _ => .const _ _ _ _

private theorem loopQ_below {sc : ElabScope} (q : RawInv) (h : ∀ e ∈ q.exprs, Hoists k B sc e)
    (Γ : NCtx) (st memo) :
    Below C k B (fun K => (callBodyRec C K).loopQ Γ q) sc st memo := by
  change Below C k B (fun K => loopQWith C (callBodyRec C K).loopExpr Γ q) sc st memo
  induction q generalizing Γ st memo with
  | expr e =>
    exact .bind (loopExpr_below (h e (by simp [RawInv.exprs])) _ _ _ _ _) fun _ _ _ _ => .const _ _ _ _
  | imp a b =>
    refine .bind (loopExpr_below (h a (by simp [RawInv.exprs])) _ _ _ _ _) fun _ _ _ _ => ?_
    exact .bind (loopExpr_below (h b (by simp [RawInv.exprs])) _ _ _ _ _) fun _ _ _ _ => .const _ _ _ _
  | all p x b ih =>
    refine .bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    exact .bind (ih h _ _ _) fun _ _ _ _ => .const _ _ _ _

/-- The final arm: condition, invariant, quantified clauses, variant, body. -/
private theorem loop_arm (a : RawLoopSpec) (c : RawExpr) (b : List RawStmt) (sc st memo)
    (own : ∀ e ∈ loopHoists a c, Hoists k B sc e)
    (body : ∀ s ∈ b, ∀ st memo, B ⟨.stmt s, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => elabStmt1With C (callBodyRec C K) (.loop a c b)) sc st memo := by
  unfold elabStmt1With
  refine .bind (.const _ _ _ _) fun Γ _ _ _ => ?_
  refine .bind (loopExpr_below (own c (by simp [loopHoists])) _ _ _ _ _) fun _ _ _ _ => ?_
  rw [← loopNormal.eq_def a]
  replace own := fun e he => own e (List.mem_cons_of_mem c he)
  generalize loopNormal a = n at own ⊢
  obtain ⟨inv, dec, unwind, brk, qinv⟩ := n
  have quantified := mapM_below (k := k) (B := B) (f := fun K => (callBodyRec C K).loopQ Γ)
    (sc := sc) qinv fun q hq => loopQ_below q (fun e he => own e (by
      simp only [clauseHoists, List.mem_append, List.mem_flatMap]
      exact .inr (.inr ⟨q, hq, he⟩))) Γ
  have variant {d} (hd : d ∈ clauseHoists ⟨[], dec, none, false, []⟩) := loopExpr_below (own d (by
    simp only [clauseHoists, List.nil_append, List.flatMap_nil, List.append_nil, List.mem_append] at hd ⊢
    exact .inr (.inl hd)))
  cases inv <;> cases unwind <;> dsimp only
  case cons.none i is =>
    refine .bind (loopExpr_below (own _ (by simp [clauseHoists])) _ _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (quantified _ _) fun _ _ _ _ => ?_
    split
    · refine .bind (variant (by simp [clauseHoists]) _ _ _ _ _) fun _ _ _ _ => ?_
      refine .bind (variant (by simp [clauseHoists]) _ _ _ _ _) fun _ _ _ _ => ?_
      refine .bind (mapM_below _ (fun d hd => variant (by simp [clauseHoists, hd]) _ _ _) _ _)
        fun _ _ _ _ => ?_
      exact .bind (.const _ _ _ _) fun _ _ _ _ =>
        .bind (scope_below Γ b sc _ _ body) fun _ _ _ _ => .const _ _ _ _
    · exact .refused _ _ _ _ _
    · rename_i single
      refine .bind ?_ fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ =>
        .bind (scope_below Γ b sc _ _ body) fun _ _ _ _ => .const _ _ _ _
      cases dec with
      | none => exact .const (pure none) _ _ _
      | some d =>
        refine .transfer (fun _ => by rw [Option.mapM_some, ← bind_pure_comp]) ?_
        refine .bind (variant ?_ _ _ _ _ _) fun _ _ _ _ => .const _ _ _ _
        cases d <;> first | exact absurd rfl (single _) | simp [clauseHoists]
  case cons.some => exact .refused _ _ _ _ _
  all_goals
    split
    · exact .refused _ _ _ _ _
    · exact .bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ =>
        .bind (scope_below Γ b sc _ _ body) fun _ _ _ _ => .const _ _ _ _

/-- `loweredLoop_below` for any hoist of the condition and clauses. -/
theorem loweredLoop_hoists (a : RawLoopSpec) (c : RawExpr) (b : List RawStmt) (sc st memo)
    (own : ∀ a' c', Prepared C sc st.1 (.loop a c b) (.loop a' c' b) →
      ∀ e ∈ loopHoists a' c', Hoists k B sc e)
    (body : ∀ s ∈ b, ∀ st memo, B ⟨.stmt s, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.loop a c b))) sc st memo := by
  pair_preprocess
  all_goals
    refine .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq])
      (loop_arm _ _ b sc _ _ (own _ _ own_recorded) body))
      fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => .const _ _ _ _

/-- `while (c) b` after lowering, with its invariants and variant. -/
theorem loweredLoop_below (a : RawLoopSpec) (c : RawExpr) (b : List RawStmt) (sc st memo)
    (own : ∀ a' c', Prepared C sc st.1 (.loop a c b) (.loop a' c' b) →
      ∀ e ∈ loopHoists a' c', quiet e = true ∧ ∀ r ∈ requests C e, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩)
    (body : ∀ s ∈ b, ∀ st memo, B ⟨.stmt s, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.loop a c b))) sc st memo :=
  loweredLoop_hoists a c b sc st memo (fun a' c' h e he => quiet_hoists (own a' c' h e he)) body

end Solidity.ElabAgree.StmtDecreases
