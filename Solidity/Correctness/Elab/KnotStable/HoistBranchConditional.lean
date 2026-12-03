import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.HoistBranchCongruence

namespace Solidity.ElabAgree.HoistBranchConditional

open Solidity Semantics

/-- Agreement at the complete initial state; continuations are compared only
at the state and memo produced by this particular successful first stage. -/
theorem bind_at {α β : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (x y : ElabM α) (f g : α → ElabM β)
    (hx : x sc st memo = y sc st memo)
    (hnext : ∀ a st' memo', x sc st memo = .ok ((a, st'), memo') →
      f a sc st' memo' = g a sc st' memo') :
    (x >>= f) sc st memo = (y >>= g) sc st memo := by
  change (do let ((a, s), m) ← x sc st memo; f a sc s m) =
    (do let ((a, s), m) ← y sc st memo; g a sc s m)
  rw [← hx]
  cases hr : x sc st memo with
  | error err => rfl
  | ok v =>
    rcases v with ⟨⟨a, s⟩, m⟩
    exact hnext a s m hr

theorem read_bind_at {β : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f g : ElabScope → ElabM β)
    (h : f sc sc st memo = g sc sc st memo) :
    (read >>= f) sc st memo = (read >>= g) sc st memo := h

theorem ctx_bind_at {β : Type} (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f g : ECtx → ElabM β)
    (h : f st.1 sc st memo = g st.1 sc st memo) :
    (ctx >>= f) sc st memo = (ctx >>= g) sc st memo := h

variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Strict decreases for the statement callbacks actually reached in a list.
A refusal at a statement imposes no obligation on the remaining statements.
This describes the production list runner, not an alternative evaluator. -/
def StmtsBelow (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) : List RawStmt → ECtx × Nat → CallMemo → Prop
  | [], _, _ => True
  | s :: ss, st, memo =>
      WellFoundedRelation.rel (μ (.stmt s) sc) cutoff ∧
      ∀ P st' memo', k (.stmt s) sc st memo = .ok ((P, st'), memo') →
        StmtsBelow μ cutoff k sc ss st' memo'

omit [FreshNames] in
/-- Cut equality at one actual callback input and reader scope. No property
of the knot, its outputs, or the choice of well-founded measure is assumed. -/
theorem callback_at (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (i : ElabV2.Call)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h : WellFoundedRelation.rel (μ i sc) cutoff) :
    ElabV2.cut μ cutoff k i sc st memo = k i sc st memo := by
  simp only [ElabV2.cut, if_pos h]
  rfl

/-- Generated statements retain exact refusals and the complete final result,
context, fresh-name counter and memo. Later decreases are needed only after
an actual successful earlier statement, at its produced state. -/
theorem stmts_at (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (body : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (h : StmtsBelow C μ cutoff k sc body st memo) :
    (callBodyRec C (ElabV2.cut μ cutoff k)).elabStmtsP body sc st memo =
      (callBodyRec C k).elabStmtsP body sc st memo := by
  change elabStmtsPWith C (fun s => ElabV2.cut μ cutoff k (.stmt s)) body sc st memo =
    elabStmtsPWith C (fun s => k (.stmt s)) body sc st memo
  induction body generalizing st memo with
  | nil => rfl
  | cons s ss ih =>
    rcases h with ⟨hlt, hnext⟩
    simp only [elabStmtsPWith]
    apply bind_at
    · exact callback_at C μ cutoff k (.stmt s) sc st memo hlt
    · intro P st' memo' hr
      rw [callback_at C μ cutoff k (.stmt s) sc st memo hlt] at hr
      apply bind_at
      · exact ih st' memo' (hnext P st' memo' hr)
      · intros
        rfl

/-- The production statement list for a short-circuit capture. -/
def shortCircuitBody (op : BinOp) (captured b : RawExpr) (x : String) : List RawStmt :=
  [.decl (.named "bool") x (some captured),
    .ite (if op == .and then .name x else .unop .not (.name x))
      [.assign (.name x) b] []]

/-- Short-circuit agreement at an arbitrary complete entry state. The child
hypothesis is structural; every direct knot callback is justified by a strict
decrease, only after the actual left operand and fresh capture succeed. -/
theorem shortCircuit_at (μ : ElabV2.Call → ElabScope → α) (cutoff : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (op : BinOp) (a b : RawExpr) (hshort : op.shortCircuits = true)
    (ha : Agree sc ((callBodyRec C (ElabV2.cut μ cutoff k)).hoist a)
      ((callBodyRec C k).hoist a))
    (hbody : ∀ captured st₁ memo₁,
      (callBodyRec C k).hoist a sc st memo = .ok ((captured, st₁), memo₁) →
      (b.hasCall || b.hasIncDec || hasNarrow C st₁.1 b ||
        powerDataNeeded C sc st₁.1 b) = true →
      ∀ fresh st₂ memo₂,
      freshCapture "se" sc st₁ memo₁ = .ok ((fresh, st₂), memo₂) →
      StmtsBelow C μ cutoff k sc (shortCircuitBody op captured.2 b (toString fresh)) st₂ memo₂) :
    knotF C (ElabV2.cut μ cutoff k) (.hoist (.binop op a b)) sc st memo =
      knotF C k (.hoist (.binop op a b)) sc st memo := by
  have ops : op = .and ∨ op = .or := by cases op <;> simp_all [BinOp.shortCircuits]
  have npow : (op == .pow) = false := by rcases ops with rfl | rfl <;> rfl
  have fold : (RawExpr.binop op a b).foldConst = .ok (.binop op a b) := by
    rcases ops with rfl | rfl <;> simp only [RawExpr.foldConst, RawExpr.constRat?] <;>
      cases a.constRat? <;> cases b.constRat? <;> rfl
  have hlift : (liftM (RawExpr.binop op a b).foldConst : ElabM RawExpr) =
      pure (.binop op a b) := by rw [fold]; rfl
  change hoistWith C (callBodyRec C (ElabV2.cut μ cutoff k)) (.binop op a b) sc st memo =
    hoistWith C (callBodyRec C k) (.binop op a b) sc st memo
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind, npow, Bool.false_and, Bool.false_eq_true, if_false, hshort, if_true]
  apply read_bind_at
  dsimp only
  apply bind_at
  · exact ha st memo
  · intro captured st₁ memo₁ hr
    rw [ha st memo] at hr
    rcases captured with ⟨P, captured⟩
    let needed := b.hasCall || b.hasIncDec || hasNarrow C st₁.1 b ||
      powerDataNeeded C sc st₁.1 b
    apply ctx_bind_at
    apply read_bind_at
    apply ctx_bind_at
    by_cases hn : needed = true
    · dsimp only [needed] at hn
      simp only [hn, if_true]
      apply bind_at
      · rfl
      · intro fresh st₂ memo₂ hf
        apply bind_at
        · exact stmts_at C μ cutoff k sc _ st₂ memo₂ (hbody _ _ _ hr hn _ _ _ hf)
        · intros
          rfl
    · dsimp only [needed] at hn
      simp only [hn, Bool.false_eq_true, if_false]

end Solidity.ElabAgree.HoistBranchConditional
