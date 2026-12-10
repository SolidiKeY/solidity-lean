import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ExternalCallStatement

/-! Local composition of Source payment evaluation with intrinsic `send`.
The parent supplies operand, address-call and state agreements. No decoder,
canonical relation, accepted domain or gas interpretation is chosen here.
In particular, an address callback halt is retained, although intrinsic
`sendT` always returns. `full` has no modelled gas effect. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ExternalSendCompose

open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Roadmap
open ExternalCallStatement

abbrev SrcState (E : Env) (Γ : RCtx) := AssumptionV2.State E Γ
abbrev SrcResult (E : Env) (Γ : RCtx) := AssumptionV2.Result E Γ (RVal E.layout .bool)

/-- Receiver evaluation followed by its actual value read; failures retain state. -/
def receiver {E : Env} {Γ : RCtx} (ops : ExpressionCalls E) (path : List Nat)
    (a : RExpr E Γ (.address true)) (st : SrcState E Γ) :
    AssumptionV2.Result E Γ Address :=
  match (ops.arguments (path ++ [0]) (.expr a)).run st with
  | (.error why, after) => (.error why, after)
  | (.ok rv, after) => match rv.get with
    | .error why => (.error (.source why), after)
    | .ok (.address x) => (.ok x, after)

/-- Amount evaluation and the exact payment conversion, including `toNat`. -/
def amount {E : Env} {Γ : RCtx} (ops : ExpressionCalls E) (path : List Nat)
    (v : RExpr E Γ (.int IntTy.u256)) (st : SrcState E Γ) :
    AssumptionV2.Result E Γ Word :=
  match (ops.arguments (path ++ [1]) (.expr v)).run st with
  | (.error why, after) => (.error why, after)
  | (.ok rv, after) => match rv.get with
    | .error why => (.error (.source why), after)
    | .ok (.int i _) => (.ok ⟨i.toNat % 2 ^ 256, Nat.mod_lt _ (by decide)⟩, after)

/-- The payment outcome's Boolean; data is irrelevant to `send`'s Boolean. -/
def accepted : Outcome → Bool
  | .success _ => true
  | .revert _ => false

/-- Address callbacks run with empty locals; the amount evaluator's locals
are restored on both normal and failing returns, with the entire global state. -/
def restore {E : Env} {Γ : RCtx} (locals : Locals E.layout Γ)
    (result : AssumptionV2.Result E [] Outcome) : AssumptionV2.Result E Γ Outcome :=
  (result.1, (locals, result.2.2))

/-- Convert a payment result to the expression's literal Boolean or unchanged halt. -/
def finish {E : Env} {Γ : RCtx} : AssumptionV2.Result E Γ Outcome → SrcResult E Γ
  | (.error why, after) => (.error why, after)
  | (.ok out, after) => (.ok (.val (.bool (accepted out))), after)

section Source
variable {E : Env} {Γ : RCtx} (ops : ExpressionCalls E) (path : List Nat)
  (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256)) (st : SrcState E Γ)

/-- A payment decomposed into its individual operand and address transitions. -/
theorem payment_run : (PaymentStep.run ops path a v).run st =
    match receiver ops path a st with
    | (.error why, after) => (.error why, after)
    | (.ok x, middle) => match amount ops path v middle with
      | (.error why, after) => (.error why, after)
      | (.ok w, after) => restore after.1
          ((ops.address (path ++ [2]) x w [] false).run (L0 E, after.2)) := by
  rw [source_pay_run]
  unfold receiver amount restore
  rcases (ops.arguments (path ++ [0]) (.expr a)).run st with ⟨res, mid⟩
  cases res with
  | error why => rfl
  | ok rv =>
    cases hr : rv.get with
    | error why => simp only [hr]
    | ok value =>
      cases value <;> try contradiction
      simp only [hr]
      rcases (ops.arguments (path ++ [1]) (.expr v)).run mid with ⟨res, after⟩
      cases res with
      | error why => rfl
      | ok rv =>
        cases hw : rv.get with
        | error why => simp only [hw]
        | ok value =>
          cases value <;> try contradiction
          simp only [hw]
          rcases (ops.address _ _ _ _ _).run (L0 E, after.2) with ⟨_ | _, next, global⟩ <;> rfl

/-- Only the individual pay callback is delegated to the payment successor.
This equation is not a whole-send correspondence premise. -/
theorem send_staged (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
    (hpay : (ops.pay path a v).run st = (PaymentStep.run ops path a v).run st) :
    (ExpressionStep.run G F n known ops path (.send a v)).run st =
      finish (match receiver ops path a st with
        | (.error why, after) => (.error why, after)
        | (.ok x, middle) => match amount ops path v middle with
          | (.error why, after) => (.error why, after)
          | (.ok w, after) => restore after.1
              ((ops.address (path ++ [2]) x w [] false).run (L0 E, after.2))) := by
  rw [source_send_run, hpay]
  have hf : (match (PaymentStep.run ops path a v).run st with
      | (.error why, after) => (.error why, after)
      | (.ok (.success _), after) => (.ok (.val (.bool true)), after)
      | (.ok (.revert _), after) => (.ok (.val (.bool false)), after)) =
      finish ((PaymentStep.run ops path a v).run st) := by
    rcases (PaymentStep.run ops path a v).run st with ⟨_ | (_ | _), after⟩ <;> rfl
  exact hf.trans (congrArg finish (payment_run ops path a v st))
end Source

/-- Agreement of one operand transition, with independent value and halt relations.
The parent must discharge it for its actual operands, including their failures. -/
def OperandAgree {E : Env} {Γ : RCtx} {α β : Type}
    (values : α → SrcState E Γ → β → Prop)
    (halts : AssumptionV2.Halt E → SrcState E Γ → THalt → Prop)
    (source : AssumptionV2.Result E Γ α) (target : TRes β) : Prop :=
  match source, target with
  | (.error why, after), .error e => halts why after e
  | (.ok x, after), .ok y => values x after y
  | _, _ => False

/-- The precise local payment bridge: address-call success/revert must agree
with `canPay`, and its complete restored Source state must correspond to the
intrinsic payment state before binding the Boolean. A callback halt has its
own bridge; it cannot silently be treated as an intrinsic payment refusal. -/
def PaymentAgree {E : Env} {Γ : RCtx} {C : Contract} {Γi : Ctx}
    (states : SrcState E Γ → Solidity.State C Γi → Prop)
    (failed : AssumptionV2.Halt E → SrcState E Γ → Solidity.State C Γi → Prop)
    (locals : Locals E.layout Γ) (source : AssumptionV2.Result E [] Outcome)
    (σ : Solidity.State C Γi) (addr amt : PrimTy.uint.Denote) : Prop :=
  let b := σ.canPay addr amt
  let paid := if b then σ.pay addr amt.1 else σ
  match source with
  | (.error why, (_, after)) => failed why (locals, after) paid
  | (.ok out, (_, after)) => accepted out = b ∧ states (locals, after) paid

section Compose
variable {E : Env} {Γ : RCtx} {C : Contract} {Γi : Ctx}
  (ops : ExpressionCalls E) (path : List Nat) (a : RExpr E Γ (.address true))
  (v : RExpr E Γ (.int IntTy.u256)) (st : SrcState E Γ)
  (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
  (pv : Idx Γi (.val .bool)) (r value : Solidity.Val C Γi .uint) (full : Bool) (σ : Solidity.State C Γi)
  (Rel : SrcResult E Γ → TRes (Solidity.Out C σ.H Γi) → Prop)
  (Recv : Address → SrcState E Γ → PrimTy.uint.Denote → Prop)
  (Amt : Address → PrimTy.uint.Denote → Word → SrcState E Γ → PrimTy.uint.Denote → Prop)
  (Halts : AssumptionV2.Halt E → SrcState E Γ → THalt → Prop)
  (States : SrcState E Γ → Solidity.State C Γi → Prop)
  (Failed : AssumptionV2.Halt E → SrcState E Γ → Solidity.State C Γi → Prop)

/-- Reusable send composition from individual operand/payment transitions.
The final two bridges choose the parent's decoder/result relation only after
actual payment-state correspondence and the actual Boolean binding. No
`Request.Succeeds` or whole-send correspondence is assumed. -/
theorem compose
    (hpay : (ops.pay path a v).run st = (PaymentStep.run ops path a v).run st)
    (hr : OperandAgree Recv Halts (receiver ops path a st) (r.evalT σ))
    (ha : ∀ x middle addr, Recv x middle addr →
      OperandAgree (Amt x addr) Halts (amount ops path v middle) (value.evalT σ))
    (hp : ∀ x middle addr w after amt, Recv x middle addr → Amt x addr w after amt →
      PaymentAgree States Failed after.1
        ((ops.address (path ++ [2]) x w [] false).run (L0 E, after.2)) σ addr amt)
    (hh : ∀ why after e, Halts why after e → Rel (.error why, after) (.error e))
    (hb : ∀ b after paid (o : Solidity.Out C σ.H Γi), States after paid →
      o.st = paid.setLocal pv b → Rel (.ok (.val (.bool b)), after) (.ok o))
    (he : ∀ why after paid b (o : Solidity.Out C σ.H Γi), Failed why after paid →
      o.st = paid.setLocal pv b → Rel (.error why, after) (.ok o)) :
    Rel ((ExpressionStep.run G F n known ops path (.send a v)).run st)
      ((Solidity.Stmt.send pv r value full).runR σ) := by
  rw [send_staged ops path a v st G F n known hpay, send_runR, send_eq]
  cases hs : receiver ops path a st with
  | mk res middle =>
    cases res with
    | error why =>
      cases hi : r.evalT σ with
      | error e => exact hh why middle e (by simpa only [OperandAgree, hs, hi] using hr)
      | ok addr => exact (show False from by simpa only [OperandAgree, hs, hi] using hr).elim
    | ok x =>
      cases hi : r.evalT σ with
      | error e => exact (show False from by simpa only [OperandAgree, hs, hi] using hr).elim
      | ok addr =>
        simp only [ok_bind]
        have recv : Recv x middle addr := by simpa only [OperandAgree, hs, hi] using hr
        have amountAgree := ha x middle addr recv
        cases hw : amount ops path v middle with
        | mk res after =>
          cases res with
          | error why =>
            cases hj : value.evalT σ with
            | error e =>
              simpa only [hw, finish, error_bind] using
                hh why after e (by simpa only [OperandAgree, hw, hj] using amountAgree)
            | ok amt => exact (show False from by simpa only [OperandAgree, hw, hj] using amountAgree).elim
          | ok w =>
            cases hj : value.evalT σ with
            | error e => exact (show False from by simpa only [OperandAgree, hw, hj] using amountAgree).elim
            | ok amt =>
              have av : Amt x addr w after amt := by simpa only [OperandAgree, hw, hj] using amountAgree
              have payment := hp x middle addr w after amt recv av
              cases hc : (ops.address (path ++ [2]) x w [] false).run (L0 E, after.2) with
              | mk res next =>
                cases res with
                | error why =>
                  simpa only [hw, hc, finish, restore, ok_bind] using he why (after.1, next.2) _ (σ.canPay addr amt) (sendT σ pv addr amt)
                    (by simpa only [PaymentAgree, hc] using payment) (sendT_st σ pv addr amt)
                | ok out =>
                  have agreed : accepted out = σ.canPay addr amt ∧
                      States (after.1, next.2) (if σ.canPay addr amt then σ.pay addr amt.1 else σ) :=
                    by simpa only [PaymentAgree, hc] using payment
                  simpa only [hw, hc, finish, restore, ok_bind, agreed.1] using
                    hb (σ.canPay addr amt) (after.1, next.2) _ (sendT σ pv addr amt)
                      agreed.2 (sendT_st σ pv addr amt)

/-- A raw payment-callback failure, without delegation to `PaymentStep`.
Each target operand outcome has a local halt/payment-state bridge. The parent
retains any horizon transport needed to relate canonical payment successors. -/
theorem compose_pay_failure (why : AssumptionV2.Halt E) (after : SrcState E Γ)
    (hpay : (ops.pay path a v).run st = (.error why, after))
    (hr : ∀ e, r.evalT σ = .error e → Halts why after e)
    (ha : ∀ addr e, r.evalT σ = .ok addr → value.evalT σ = .error e → Halts why after e)
    (hp : ∀ addr amt, r.evalT σ = .ok addr → value.evalT σ = .ok amt →
      Failed why after (if σ.canPay addr amt then σ.pay addr amt.1 else σ))
    (hh : ∀ why after e, Halts why after e → Rel (.error why, after) (.error e))
    (he : ∀ why after paid b (o : Solidity.Out C σ.H Γi), Failed why after paid →
      o.st = paid.setLocal pv b → Rel (.error why, after) (.ok o)) :
    Rel ((ExpressionStep.run G F n known ops path (.send a v)).run st)
      ((Solidity.Stmt.send pv r value full).runR σ) := by
  rw [source_send_run, hpay, send_runR, send_eq]
  cases hi : r.evalT σ with
  | error e => simpa only [error_bind] using hh why after e (hr e hi)
  | ok addr =>
    simp only [ok_bind]
    cases hj : value.evalT σ with
    | error e => simpa only [error_bind] using hh why after e (ha addr e hi hj)
    | ok amt =>
      simpa only [ok_bind] using he why after _ (σ.canPay addr amt) (sendT σ pv addr amt)
        (hp addr amt hi hj) (sendT_st σ pv addr amt)

end Compose
end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ExternalSendCompose
