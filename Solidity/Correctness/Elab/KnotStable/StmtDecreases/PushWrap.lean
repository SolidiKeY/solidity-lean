import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Target

/-! Callback bounds for push arithmetic inside `unchecked`, including
increment and decrement. Nonliteral impure add, subtract, and multiply
operands can be captured. Other operators can leave a `0 op r` expression.
`Appended` and `Pushes` provide sufficient shape bounds for generated callbacks. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence

/-- The passes before the wrapped push is written. -/
def Passed [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) (s s' : RawStmt) : Prop :=
  ∃ s₁ s₂, s.mapExprsM (RawExpr.orderNamed sc.funs) = .ok s₁ ∧ s₁.mapExprsM (fnPure C Γ) = .ok s₂ ∧
    bytesStmt C Γ s₂ = .ok s'

/-- Candidate operand shapes: `r` cast at a candidate element type or a captured name. -/
def Operand (r v : RawExpr) : Prop := (∃ q n, v = .call (tyName q n) [r]) ∨ ∃ y, v = .name y

/-- Candidate values for the generated push of `0 op r`. The folded-literal
cases describe the result shape without tracking its numeric value. -/
inductive Appended (op : BinOp) (r : RawExpr) : RawExpr → Prop
  | num (n : Nat) (lit : r.litVal?.isSome = true) : Appended op r (.num n)
  | neg (n : Nat) (lit : r.litVal?.isSome = true) : Appended op r (.unop .neg (.num n))
  | same {v} : Operand r v → Appended op r v
  | zero {v} : Operand r v → Appended op r (.binop .mul v (.num 0))
  | signed {v} (n : Nat) : Operand r v →
      Appended op r (.ternary (.binop .eqB v (.unop .neg (.num (2 ^ (n - 1))))) v (.binop .sub (.num 0) v))
  | unsigned {v} (n : Nat) : Operand r v →
      Appended op r (.ternary (.binop .eqB v (.num 0)) (.num 0) (.binop .add (.binop .sub (.num (2 ^ n - 1)) v) (.num 1)))
  | other (plain : op ≠ .add ∧ op ≠ .sub ∧ op ≠ .mul) : Appended op r (.binop op (.num 0) r)

/-- The fallback expression is admitted when both operand cases exclude add, subtract and multiply. -/
theorem other_of {op : BinOp} {r : RawExpr}
    (add : ∀ v, op = .add → r.litVal? = some v → False) (sub : ∀ v, op = .sub → r.litVal? = some v → False)
    (mul : ∀ v, op = .mul → r.litVal? = some v → False) (add' : op = .add → r.litVal? = none → False)
    (sub' : op = .sub → r.litVal? = none → False) (mul' : op = .mul → r.litVal? = none → False) :
    Appended op r (.binop op (.num 0) r) := by
  cases value : r.litVal? with
  | none => exact .other ⟨(add' · value), (sub' · value), (mul' · value)⟩
  | some v => exact .other ⟨(add v · value), (sub v · value), (mul v · value)⟩

/-- The arithmetic of a step. -/
abbrev stepOp (op : IncDec) : BinOp := if op.isIncrement then .add else .sub

/-- Statement candidates for a wrapped push: a capture or a singleton push. -/
inductive Pushes (op : BinOp) (b r : RawExpr) : RawStmt → Prop
  | capture (q : PrimTy) (n : Nat) (y : String) : Pushes op b r (.decl (.named (tyName q n)) y (some r))
  | push {v} : Appended op r v → Pushes op b r (.call (.field b "push") [v])

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- From the test of `unchecked` on: the array's type is read, then the pushes are elaborated. -/
local macro "wrapped_push " writes:ident wraps:ident : tactic => `(tactic|
  (refine .ite (fun _ => ?_) fun plain => absurd $wraps plain
   dsimp only
   refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
   split
   all_goals repeat' first
       | (refine .bind (stmts_below _ _ _ _ fun t ht st memo => $writes t ?_ st memo) fun _ _ _ _ => .const _ _ _ _
          simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          cases ht <;> (try subst_vars) <;> first
            | exact .capture _ _ _
            | exact .push (.num _ (Option.isSome_iff_exists.mpr ⟨_, by assumption⟩))
            | exact .push (.neg _ (Option.isSome_iff_exists.mpr ⟨_, by assumption⟩))
            | exact .push (other_of (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))
            | exact .push (.same (.inl ⟨_, _, rfl⟩))
            | exact .push (.same (.inr ⟨_, rfl⟩))
            | exact .push (.zero (.inl ⟨_, _, rfl⟩))
            | exact .push (.zero (.inr ⟨_, rfl⟩))
            | exact .push (.signed _ (.inl ⟨_, _, rfl⟩))
            | exact .push (.signed _ (.inr ⟨_, rfl⟩))
            | exact .push (.unsigned _ (.inl ⟨_, _, rfl⟩))
            | exact .push (.unsigned _ (.inr ⟨_, rfl⟩)))
       | exact .refused _ _ _ _ _
       | refine Below.known rfl ?_
       | refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
       | refine .ite (fun _ => ?_) fun _ => ?_
       | split))

/-- `b.push() op= r;` inside `unchecked`. -/
theorem pushWrap_below (op : BinOp) (b r : RawExpr) (sc st memo) (wraps : sc.unchecked = true)
    (own : ∀ b' r', Passed C sc st.1 (.pushOpAssign op b r) (.pushOpAssign op b' r') →
      ∀ t, Pushes op b' r' t → ∀ st memo, B ⟨.stmt t, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.pushOpAssign op b r))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' first
    | refine Below.known rfl ?_
    | (recorded_pass fact
       obtain ⟨_, one, eq⟩ := bind_ok fact
       first
       | (cases eq; done)
       | (obtain ⟨_, _, eq⟩ := bind_ok eq; cases eq)
       | (obtain ⟨_, _, one⟩ := bind_ok one
          obtain ⟨_, _, one⟩ := bind_ok one; cases one; cases eq))
  have writes := own _ _ ⟨_, _, by assumption, by assumption, by assumption⟩
  wrapped_push writes wraps

/-- `b.push()++;` and `b.push()--;` inside `unchecked`. -/
theorem pushStep_below (op : IncDec) (b : RawExpr) (sc st memo) (wraps : sc.unchecked = true)
    (own : ∀ b', Passed C sc st.1 (.pushIncDec op b) (.pushIncDec op b') →
      ∀ t, Pushes (stepOp op) b' (.num 1) t → ∀ st memo, B ⟨.stmt t, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.pushIncDec op b))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' own_stage
  have writes := own _ ⟨_, _, by assumption, by assumption, by assumption⟩
  wrapped_push writes wraps

/-- **Push arithmetic inside `unchecked`**, where each written statement is smaller. -/
theorem anyWrappedPush {p : Call → ElabScope → Nat} (s : RawStmt) (sc st memo) (wraps : sc.unchecked = true)
    (form : (∃ op b r, s = .pushOpAssign op b r) ∨ ∃ op b, s = .pushIncDec op b)
    (low : ∀ Γ s' op b r, Passed C sc Γ s s' → (s' = .pushOpAssign op b r) ∨ (∃ step, s' = .pushIncDec step b ∧ op = stepOp step ∧ r = .num 1) →
      ∀ t, Pushes op b r t → p (.stmt t) sc < p (.stmt s) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p s sc st memo := by
  rcases form with ⟨op, b, r, rfl⟩ | ⟨op, b, rfl⟩
  · exact pushWrap_below op b r sc st memo wraps fun b' r' prep t ht _ _ =>
      Prod.Lex.right _ (low _ _ op b' r' prep (.inl rfl) t ht)
  · exact pushStep_below op b sc st memo wraps fun b' prep t ht _ _ =>
      Prod.Lex.right _ (low _ _ _ b' _ prep (.inr ⟨op, rfl, rfl, rfl⟩) t ht)

end Solidity.ElabAgree.StmtDecreases
