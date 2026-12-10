import Solidity.Correctness.Elab.HoistArrayCongruence
import Solidity.Correctness.Elab.CallBodyCut

/-! Conditional cut agreement for the inline-array (`#array`) and byte-literal
materialization arms of `knotF`. The measure, level, knot, arguments, scope
and initial state are arbitrary; no stability or concrete rank is assumed, and
decreases are required only at the statement callbacks a run actually reaches. -/
namespace Solidity.ElabAgree
open Semantics
variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Statement callbacks reached by a generated block, with their exact input
state and memo: a statement is reached only after its predecessor succeeded. -/
def HoistArrayStmtReached
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) :
    List RawStmt → (ECtx × Nat) → CallMemo → RawStmt → (ECtx × Nat) → CallMemo → Prop
  | [], _, _, _, _, _ => False
  | s :: ss, st, memo, t, st', memo' =>
    (t = s ∧ st' = st ∧ memo' = memo) ∨
    ∃ P next nextMemo, k (.stmt s) sc st memo = .ok ((P, next), nextMemo) ∧
      HoistArrayStmtReached k sc ss next nextMemo t st' memo'

omit [FreshNames] in
/-- Every reached statement is one of the generated statements. -/
theorem hoistArrayStmtReached_mem
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (t : RawStmt) (st' : ECtx × Nat) (memo' : CallMemo)
    (h : HoistArrayStmtReached C k sc ss st memo t st' memo') : t ∈ ss := by
  induction ss generalizing st memo with
  | nil => exact h.elim
  | cons s ss ih =>
    rcases h with ⟨rfl, -, -⟩ | ⟨_, next, nextMemo, -, h⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih next nextMemo h)

omit [FreshNames] in
/-- A generated block keeps its complete run under the cut when every reached
statement callback decreases, including a failing one but not the tail after it. -/
theorem hoistArrayStmts_cut_run
    (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (statement_lt : ∀ s st' memo', HoistArrayStmtReached C k sc ss st memo s st' memo' →
      WellFoundedRelation.rel (μ (.stmt s) sc) level) :
    elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s)) ss sc st memo =
      elabStmtsPWith C (fun s => k (.stmt s)) ss sc st memo := by
  induction ss generalizing st memo with
  | nil => rfl
  | cons s ss ih =>
    have first_eq : ElabV2.cut μ level k (.stmt s) sc st memo = k (.stmt s) sc st memo := by
      simp only [ElabV2.cut, if_pos (statement_lt s st memo (Or.inl ⟨rfl, rfl, rfl⟩)),
        ReaderT.run]
    change (do let ((P, next), nextMemo) ← ElabV2.cut μ level k (.stmt s) sc st memo
               let ((Q, last), lastMemo) ←
                 elabStmtsPWith C (fun t => ElabV2.cut μ level k (.stmt t)) ss sc next nextMemo
               pure ((P ++ Q, last), lastMemo)) = (do
               let ((P, next), nextMemo) ← k (.stmt s) sc st memo
               let ((Q, last), lastMemo) ← elabStmtsPWith C (fun t => k (.stmt t)) ss sc next nextMemo
               pure ((P ++ Q, last), lastMemo))
    rw [first_eq]
    cases he : k (.stmt s) sc st memo with
    | error err => rfl
    | ok v =>
      rcases v with ⟨⟨P, next⟩, nextMemo⟩
      have tail := ih next nextMemo (fun t last lastMemo h =>
        statement_lt t last lastMemo (Or.inr ⟨P, next, nextMemo, he, h⟩))
      simp only [bind, Except.bind]
      rw [tail]

/-- The complete array run: the type check reads the incoming locals and its
refusal is returned unchanged; on success one `mv` capture is allocated and the
generated block runs at the advanced counter, its output state and memo kept. -/
theorem hoistWith_array_run (rc : ElabRec C) (args : List RawExpr) (sc : ElabScope)
    (Γ : ECtx) (q : Nat) (memo : CallMemo) :
    hoistWith C rc (.call "#array" args) sc (Γ, q) memo =
      match inlineArrayTy C Γ args with
      | .error err => .error err
      | .ok T => (rc.elabStmtsP (inlineArrayBody T args (toString (Var.fresh "mv" q)))
          sc (Γ, q + 1) memo).map fun ((Q, st'), memo') =>
            (((Q, RawExpr.name (toString (Var.fresh "mv" q))), st'), memo') := by
  rw [hoistWith_array_eq]
  show (ElabM.lift (inlineArrayTy C Γ args) >>= fun T => (do
    let x ← freshCapture "mv"
    let Q ← rc.elabStmtsP (inlineArrayBody T args (toString x))
    pure (Q, RawExpr.name (toString x)) : ElabM (SProg C × RawExpr))) sc (Γ, q) memo = _
  cases inlineArrayTy C Γ args with
  | error err => rfl
  | ok T =>
    show (rc.elabStmtsP (inlineArrayBody T args (toString (Var.fresh "mv" q))) sc (Γ, q + 1) memo
      >>= fun v => .ok (((v.1.1, RawExpr.name (toString (Var.fresh "mv" q))), v.1.2), v.2)) =
      Except.map (fun ((Q, st'), memo') =>
        (((Q, RawExpr.name (toString (Var.fresh "mv" q))), st'), memo'))
        (rc.elabStmtsP (inlineArrayBody T args (toString (Var.fresh "mv" q))) sc (Γ, q + 1) memo)
    cases rc.elabStmtsP _ sc (Γ, q + 1) memo <;> rfl

/-- The complete byte-literal run: one `mv` capture, then the generated block
at the advanced counter. No type check or refusal precedes the callback. -/
theorem hoistWith_bytesLiteral_run (rc : ElabRec C) (f : String) (args : List RawExpr)
    (bs : List Nat) (hb : (RawExpr.call f args).bytesLit? = some bs) (sc : ElabScope)
    (Γ : ECtx) (q : Nat) (memo : CallMemo) :
    hoistWith C rc (.call f args) sc (Γ, q) memo =
      (rc.elabStmtsP (bytesLiteralBody bs (toString (Var.fresh "mv" q)))
          sc (Γ, q + 1) memo).map fun ((Q, st'), memo') =>
            (((Q, RawExpr.name (toString (Var.fresh "mv" q))), st'), memo') := by
  rw [hoistWith_bytesLiteral_eq C rc f args bs hb]
  show (rc.elabStmtsP (bytesLiteralBody bs (toString (Var.fresh "mv" q))) sc (Γ, q + 1) memo
    >>= fun v => .ok (((v.1.1, RawExpr.name (toString (Var.fresh "mv" q))), v.1.2), v.2)) = _
  cases rc.elabStmtsP _ sc (Γ, q + 1) memo <;> rfl

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- The hoist entry of the knot body is `hoistWith` over the callback record. -/
theorem knotF_hoist_callBodyRec (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e : RawExpr) : knotF C k (.hoist e) = hoistWith C (callBodyRec C k) e := rfl

/-- Conditional helper for the `#array` arm of the knot body: agreement of the
complete result from strict decreases only at the statement callbacks of the
generated block that the full knot reaches, after a successful type check. -/
theorem hoistArray_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (args : List RawExpr)
    (sc : ElabScope) (Γ : ECtx) (q : Nat) (memo : CallMemo)
    (statement_lt : ∀ T, inlineArrayTy C Γ args = .ok T → ∀ s st' memo',
      HoistArrayStmtReached C k sc (inlineArrayBody T args (toString (Var.fresh "mv" q)))
        (Γ, q + 1) memo s st' memo' →
      WellFoundedRelation.rel (μ (.stmt s) sc) level) :
    knotF C (ElabV2.cut μ level k) (.hoist (.call "#array" args)) sc (Γ, q) memo =
      knotF C k (.hoist (.call "#array" args)) sc (Γ, q) memo := by
  rw [knotF_hoist_callBodyRec, knotF_hoist_callBodyRec]
  rw [hoistWith_array_run, hoistWith_array_run]
  cases hT : inlineArrayTy C Γ args with
  | error err => rfl
  | ok T =>
    dsimp only
    rw [show (callBodyRec C (ElabV2.cut μ level k)).elabStmtsP =
        elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s)) from rfl,
      hoistArrayStmts_cut_run C μ level k sc _ _ memo (statement_lt T hT)]
    rfl

/-- A refused inline type check is returned by every knot, with no callback. -/
theorem hoistArray_refusal (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (args : List RawExpr) (sc : ElabScope) (Γ : ECtx) (q : Nat) (memo : CallMemo)
    (err : String) (hT : inlineArrayTy C Γ args = .error err) :
    knotF C k (.hoist (.call "#array" args)) sc (Γ, q) memo = .error err := by
  rw [knotF_hoist_callBodyRec]
  rw [hoistWith_array_run, hT]

/-- Conditional helper for the byte-literal arm of the knot body, from strict
decreases only at the reached statement callbacks of its generated block. -/
theorem hoistBytesLiteral_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (f : String) (args : List RawExpr)
    (bs : List Nat) (hb : (RawExpr.call f args).bytesLit? = some bs)
    (sc : ElabScope) (Γ : ECtx) (q : Nat) (memo : CallMemo)
    (statement_lt : ∀ s st' memo',
      HoistArrayStmtReached C k sc (bytesLiteralBody bs (toString (Var.fresh "mv" q)))
        (Γ, q + 1) memo s st' memo' →
      WellFoundedRelation.rel (μ (.stmt s) sc) level) :
    knotF C (ElabV2.cut μ level k) (.hoist (.call f args)) sc (Γ, q) memo =
      knotF C k (.hoist (.call f args)) sc (Γ, q) memo := by
  rw [knotF_hoist_callBodyRec, knotF_hoist_callBodyRec]
  rw [hoistWith_bytesLiteral_run C _ f args bs hb, hoistWith_bytesLiteral_run C _ f args bs hb]
  rw [show (callBodyRec C (ElabV2.cut μ level k)).elabStmtsP =
      elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s)) from rfl,
    hoistArrayStmts_cut_run C μ level k sc _ _ memo statement_lt]
  rfl

end Solidity.ElabAgree
