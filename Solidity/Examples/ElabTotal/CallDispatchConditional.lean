import Solidity.Correctness.Elab.KnotStable.CallDispatchConditional

namespace Solidity.ElabAgree.CallDispatchConditional.Examples
open Semantics ElabV2
variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

-- Consumer of the exact memory premise with every parent flag retained.
example (μ : Call → ElabScope → α) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor resNew selfFrame : Bool)
    (decreases : DispatchDecreases C μ
      (μ (.callRet f args res w targets ctor resNew selfFrame) sc)
      k sc f args res w resNew) :
    ∀ h ty as, (args = h :: as ∨ (h = .name f ∧ as = args)) →
      Agree sc ((rec C k).fnMemoryDispatch h ty as)
        ((rec C (cut μ (μ (.callRet f args res w targets ctor resNew selfFrame) sc) k)).fnMemoryDispatch h ty as) :=
  (dispatch_premises_cut C μ k sc f args res w targets ctor resNew selfFrame decreases).1

-- A refused first statement requires no bound at all for the later statement.
omit [FreshNames] in
example (μ : Call → ElabScope → α) (a : α) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (s later : RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (firstDecrease : WellFoundedRelation.rel (μ (.stmt s) sc) a)
    (refused : ∀ P st' memo', ¬ Returned (k (.stmt s)) sc st memo P st' memo') :
    elabStmtsPWith C (fun s => k (.stmt s)) [s, later] sc st memo =
      elabStmtsPWith C (fun s => cut μ a k (.stmt s)) [s, later] sc st memo :=
  statements_cut C μ a k sc [s, later] st memo
    ⟨firstDecrease, fun P st' memo' success => (refused P st' memo' success).elim⟩

-- Both remaining premises retain the complete parent and all state layers.
example (μ : Call → ElabScope → α) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor resNew selfFrame : Bool)
    (decreases : DispatchDecreases C μ
      (μ (.callRet f args res w targets ctor resNew selfFrame) sc)
      k sc f args res w resNew) :
    let truncated := rec C (cut μ (μ (.callRet f args res w targets ctor resNew selfFrame) sc) k)
    (∀ h as, args = h :: as →
      Agree sc ((rec C k).callValue h as res w resNew)
        (truncated.callValue h as res w resNew)) ∧
    (∀ ty, Agree sc ((rec C k).fnDispatch f ty args res w resNew)
      (truncated.fnDispatch f ty args res w resNew)) :=
  (dispatch_premises_cut C μ k sc f args res w targets ctor resNew selfFrame decreases).2

-- A failed candidate condition reaches no recursive statement callback.
example (μ : Call → ElabScope → α) (a : α) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (Γ : NCtx) (tag : RawExpr) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (cand : String × Nat)
    (arms : List (DispatchArm C Γ.ctx)) (st : ECtx × Nat) (memo : CallMemo)
    (refused : ∀ c st' memo', ¬ Returned
      (checkIn C Γ .bool (.binop .eqB tag (.num cand.2))) sc st memo c st' memo') :
    candidateStep C k Γ tag args res cand arms sc st memo =
      candidateStep C (cut μ a k) Γ tag args res cand arms sc st memo :=
  candidate_cut C μ a k sc Γ tag args res cand arms st memo
    (fun c st' memo' success => (refused c st' memo' success).elim)

end Solidity.ElabAgree.CallDispatchConditional.Examples

#print axioms Solidity.ElabAgree.CallDispatchConditional.dispatch_premises_cut
