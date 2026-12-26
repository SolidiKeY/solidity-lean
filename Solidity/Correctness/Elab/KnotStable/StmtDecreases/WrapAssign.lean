import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Assign
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Compound

/-! `l op= r;` for every operator. An operator without a compound form of its own is
elaborated as `l = l op r;`; at a signed type the wrapped value is a conversion, and that
assignment is requested. `anyOpAssign` assumes the hoists `Within` a chosen relation, as
in `Assign`. With `R` always true that assignment is charged at every pair of operands, which
no potential growing with nesting meets: the theorem is meant for a sharper relation. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence ElabControlProof
open HoistCallTailDecreases (Requests)

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The operators elaborated as an assignment of the operation. -/
def Rewrites (op : BinOp) : Bool := op.isArith && !op.hasCompoundAssign && op != .pow

/-- The final arm: the assignment is requested where the wrapped value is a conversion. -/
theorem op_final (op : BinOp) (l r : RawExpr) (sc st memo)
    (written : Rewrites op = true → ∀ Γ e, narrowWrapNode C sc.unchecked Γ (.binop op l r) = .ok e → isCall e = true →
      ∀ st memo, B ⟨.stmt (.assign l e), sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.opAssign op l r)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  unfold elabStmt1With
  refine .ite (fun rewrites => ?_) fun _ => .const _ _ _ _
  refine .bind (.const _ _ _ _) fun sc' _ _ here => ?_
  cases here
  refine .bind (.const _ _ _ _) fun Γ _ _ _ => .bind (.const _ _ _ _) fun e _ _ run => ?_
  obtain ⟨fact, same⟩ := lift_ok run
  cases same
  have called := written rewrites _ e fact
  cases value : isCall e with
  | true =>
    cases e <;> cases value
    exact .bind (.call (.stmt _) sc _ _ (called rfl _ _)) fun _ _ _ _ => .const _ _ _ _
  | false =>
    refine .ite (fun test => ?_) fun _ => .known rfl (.bind (assign_final _ _ value _ _ _)
      fun _ _ _ _ => .const _ _ _ _)
    cases e <;> first | (cases test; done) | cases value

/-- `v` is what some successful hoist of `e` returns. -/
def Returned (k : DecodeKnot C) (e v : RawExpr) : Prop :=
  ∃ sc st memo P st' memo', (callBodyRec C k).hoist e sc st memo = .ok (((P, v), st'), memo')

/-- `l op= r;` for every operator. The wrapped value reads the hoisted target, and the
hoisted value or its capture. -/
theorem opAssign_every (op : BinOp) (l r : RawExpr) (sc st memo)
    (own : ∀ l' r', Prepared C sc st.1 (.opAssign op l r) (.opAssign op l' r') →
      Hoists k B sc l' ∧ Hoists k B sc r' ∧ (Rewrites op = true → ∀ l₂ r₁ r₂ Γ e, Returned k l' l₂ →
        Returned k r' r₁ → (r₂ = r₁ ∨ ∃ x, r₂ = .name x) → narrowWrapNode C sc.unchecked Γ (.binop op l₂ r₂) = .ok e →
          isCall e = true → ∀ st memo, B ⟨.stmt (.assign l₂ e), sc, st, memo⟩)) :
    Below C k B (fun K => knotF C K (.stmt (.opAssign op l r))) sc st memo := by
  pair_preprocess
  all_goals
    obtain ⟨hl, hr, written⟩ := own _ _ own_recorded
    simp only [pair_shape op (.inl rfl), bind_assoc, pure_bind]
    refine .bind (hr _ _) fun v _ _ value => .bind (.const _ _ _ _) fun c _ _ held => .bind (hl _ _) fun u _ _ target => ?_
    have kept : c.2 = v.2 ∨ ∃ x, c.2 = .name x := by
      split at held
      · exact ElabCallArgsGood.captureExpr_shape C _ _ _ _ _ _ _ held
      · cases held; exact .inl rfl
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    exact .bind (op_final op _ _ _ _ _ fun rewrites Γ e => written rewrites _ _ _ Γ e
      ⟨_, _, _, _, _, _, target⟩ ⟨_, _, _, _, _, _, value⟩ kept) fun _ _ _ _ => .const _ _ _ _

section Potential
variable {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}

/-- **`l op= r;`**, for every operator and operands. The assignment requested reads the
place the target's hoist returns, and what the value's hoist returns or its capture. -/
theorem anyOpAssign (out : Within C R p) (op : BinOp) (l r : RawExpr) (sc st memo)
    (low : ∀ Γ l' r', Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') →
      ∀ i, Requests C R l' i ∨ Requests C R r' i → p i sc < p (.stmt (.opAssign op l r)) sc)
    (written : Rewrites op = true → ∀ Γ l' r', Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') →
      ∀ l₂ r₂ Γ' e, R l' l₂ → HoistCallTailDecreases.Output R r' r₂ →
        narrowWrapNode C sc.unchecked Γ' (.binop op l₂ r₂) = .ok e → isCall e = true →
          p (.stmt (.assign l₂ e)) sc < p (.stmt (.opAssign op l r)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.opAssign op l r) sc st memo :=
  opAssign_every op l r sc st memo fun l' r' prep =>
    ⟨low_hoists out fun i m => low _ l' r' prep i (.inl m), low_hoists out fun i m => low _ l' r' prep i (.inr m),
      fun rewrites l₂ r₁ r₂ Γ e ⟨_, _, _, _, _, _, target⟩ ⟨_, _, _, _, _, _, value⟩ kept fact call _ _ =>
        Prod.Lex.right _ (written rewrites _ l' r' prep l₂ r₂ Γ e (outputs_of out _ _ _ _ _ _ _ target)
          (by rcases kept with rfl | named
              · exact .inr (outputs_of out _ _ _ _ _ _ _ value)
              · exact .inl named) fact call)⟩
end Potential

end Solidity.ElabAgree.StmtDecreases
