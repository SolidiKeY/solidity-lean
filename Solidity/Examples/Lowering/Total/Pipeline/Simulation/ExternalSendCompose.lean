import Solidity.Source.AssumptionV2.Recursive
import Solidity.Correctness.Lowering.Total.Contract
import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.AllocBytes

/-! Controls use actual individual operand/address transitions. They neither
assume the desired whole-send correspondence nor restrict `Request.Succeeds`.
The separating controls explain why the local payment bridge is necessary. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.ExternalSendCompose

open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Roadmap
open Correctness.Lowering.Total.Pipeline.Simulation.ExternalSendCompose
open Correctness.Lowering.Total.Pipeline.Simulation.ExternalCallStatement

section Source
variable {E : Env} {Γ : RCtx} (ops : ExpressionCalls E) (path : List Nat)
  (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256)) (st : SrcState E Γ)
  (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
  (hpay : (ops.pay path a v).run st = (PaymentStep.run ops path a v).run st)
include hpay

/-- `a.send(v)`: a receiver halt precedes any amount evaluation or callback. -/
theorem receiver_failure (why : AssumptionV2.Halt E) (after : SrcState E Γ)
    (hr : receiver ops path a st = (.error why, after)) :
    (ExpressionStep.run G F n known ops path (.send a v)).run st = (.error why, after) := by
  rw [send_staged ops path a v st G F n known hpay, hr]; rfl

/-- `a.send(v)`: an amount halt follows the receiver and precedes the callback. -/
theorem amount_failure (x : Address) (middle after : SrcState E Γ) (why : AssumptionV2.Halt E)
    (hr : receiver ops path a st = (.ok x, middle))
    (ha : amount ops path v middle = (.error why, after)) :
    (ExpressionStep.run G F n known ops path (.send a v)).run st = (.error why, after) := by
  simp only [send_staged ops path a v st G F n known hpay, hr, ha, finish]

/-- `a.send(v)`: callback success/revert gives true/false, restores amount locals,
and retains the entire returned global state, discarding the callback's locals. -/
theorem callback_result (x : Address) (w : Word) (middle after : SrcState E Γ)
    (out : Outcome) (next : Locals E.layout []) (global : St E)
    (hr : receiver ops path a st = (.ok x, middle))
    (ha : amount ops path v middle = (.ok w, after))
    (hc : (ops.address (path ++ [2]) x w [] false).run (L0 E, after.2) =
      (.ok out, (next, global))) :
    (ExpressionStep.run G F n known ops path (.send a v)).run st =
      (.ok (.val (.bool (accepted out))), (after.1, global)) := by
  simp only [send_staged ops path a v st G F n known hpay, hr, ha, hc, finish, restore]

/-- `a.send(v)`: callback failure remains a halt and restores the amount locals. -/
theorem callback_failure (x : Address) (w : Word) (middle after : SrcState E Γ)
    (why : AssumptionV2.Halt E) (next : Locals E.layout []) (global : St E)
    (hr : receiver ops path a st = (.ok x, middle))
    (ha : amount ops path v middle = (.ok w, after))
    (hc : (ops.address (path ++ [2]) x w [] false).run (L0 E, after.2) =
      (.error why, (next, global))) :
    (ExpressionStep.run G F n known ops path (.send a v)).run st =
      (.error why, (after.1, global)) := by
  simp only [send_staged ops path a v st G F n known hpay, hr, ha, hc, finish, restore]

/-- The success and revert tags select exactly true and false, independent of data. -/
example (data : Bytes) : accepted (.success data) = true ∧ accepted (.revert data) = false :=
  ⟨rfl, rfl⟩
end Source

section Compose
variable {E : Env} {Γ : RCtx} {C : Contract} {Γi : Ctx}
  (ops : ExpressionCalls E) (path : List Nat) (a : RExpr E Γ (.address true))
  (v : RExpr E Γ (.int IntTy.u256)) (st : SrcState E Γ)
  (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
  (pv : Idx Γi (.val .bool)) (r value : Solidity.Val C Γi .uint) (full : Bool)
  (σ : Solidity.State C Γi)

/-- A useful result relation retaining both returned states and actual Boolean binding. -/
def Bound (states : SrcState E Γ → Solidity.State C Γi → Prop)
    (source : SrcResult E Γ) (target : TRes (Solidity.Out C σ.H Γi)) : Prop :=
  ∃ b after paid o, source = (.ok (.val (.bool b)), after) ∧ target = .ok o ∧
    states after paid ∧ o.st = paid.setLocal pv b

/-- Positive `send` composition derives both normal results and their complete
state correspondence from local agreements, with no possible halt bridge. -/
theorem compose_normal
    (Recv : Address → SrcState E Γ → PrimTy.uint.Denote → Prop)
    (Amt : Address → PrimTy.uint.Denote → Word → SrcState E Γ → PrimTy.uint.Denote → Prop)
    (states : SrcState E Γ → Solidity.State C Γi → Prop)
    (hpay : (ops.pay path a v).run st = (PaymentStep.run ops path a v).run st)
    (hr : OperandAgree Recv (fun _ _ _ => False) (receiver ops path a st) (r.evalT σ))
    (ha : ∀ x middle addr, Recv x middle addr →
      OperandAgree (Amt x addr) (fun _ _ _ => False) (amount ops path v middle) (value.evalT σ))
    (hp : ∀ x middle addr w after amt, Recv x middle addr → Amt x addr w after amt →
      PaymentAgree states (fun _ _ _ => False) after.1
        ((ops.address (path ++ [2]) x w [] false).run (L0 E, after.2)) σ addr amt) :
    Bound pv σ states ((ExpressionStep.run G F n known ops path (.send a v)).run st)
      ((Solidity.Stmt.send pv r value full).runR σ) := by
  apply compose ops path a v st G F n known pv r value full σ (Bound pv σ states)
    Recv Amt (fun _ _ _ => False) states (fun _ _ _ => False) hpay hr ha hp
  · intro _ _ _ h; exact h.elim
  · intro b after paid o hs hb; exact ⟨b, after, paid, o, rfl, rfl, hs, hb⟩
  · intro _ _ _ _ _ h; exact h.elim

/-- Failure composition: an actual receiver failure and intrinsic receiver halt
suffice; no hypothesis about the amount or address-call transition is needed. -/
theorem compose_receiver_failure (why : AssumptionV2.Halt E) (after : SrcState E Γ) (e : THalt)
    (hpay : (ops.pay path a v).run st = (PaymentStep.run ops path a v).run st)
    (hr : receiver ops path a st = (.error why, after)) (hi : r.evalT σ = .error e) :
    (ExpressionStep.run G F n known ops path (.send a v)).run st = (.error why, after) ∧
      (Solidity.Stmt.send pv r value full).runR σ = .error e := by
  apply compose ops path a v st G F n known pv r value full σ
    (fun s t => s = (.error why, after) ∧ t = .error e)
    (fun _ _ _ => False) (fun _ _ _ _ _ => False)
    (fun why' after' e' => why' = why ∧ after' = after ∧ e' = e)
    (fun _ _ => False) (fun _ _ _ => False) hpay
  · simp only [OperandAgree, hr, hi, and_self]
  · intro _ _ _ h; exact h.elim
  · intro _ _ _ _ _ _ h; exact h.elim
  · intro why' after' e' h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · intro _ _ _ _ h; exact h.elim
  · intro _ _ _ _ _ h; exact h.elim

/-- A successful Source address callback yields true while an unfunded or
refused intrinsic payment binds false. Both complete executions are retained. -/
theorem separating_success (x : Address) (w : Word) (middle after : SrcState E Γ)
    (next : Locals E.layout []) (global : St E) (addr amt : PrimTy.uint.Denote)
    (hpay : (ops.pay path a v).run st = (PaymentStep.run ops path a v).run st)
    (hr : receiver ops path a st = (.ok x, middle))
    (ha : amount ops path v middle = (.ok w, after))
    (hc : (ops.address (path ++ [2]) x w [] false).run (L0 E, after.2) =
      (.ok (.success []), (next, global)))
    (ir : r.evalT σ = .ok addr) (ia : value.evalT σ = .ok amt)
    (no : σ.canPay addr amt = false) :
    (ExpressionStep.run G F n known ops path (.send a v)).run st =
      (.ok (.val (.bool true)), (after.1, global)) ∧
    (Solidity.Stmt.send pv r value full).runR σ = .ok (sendT σ pv addr amt) ∧
    (sendT σ pv addr amt).st = σ.setLocal pv false := by
  refine ⟨callback_result ops path a v st G F n known hpay x w middle after
    (.success []) next global hr ha hc, ?_, ?_⟩
  · rw [send_runR, send_eq, ir, ia]; rfl
  · rw [sendT_st, no]; rfl

/-- A Source callback halt and an intrinsic completed payment are distinct
outcomes even with successful operands; the mixed-result bridge is necessary. -/
theorem separating_halt (x : Address) (w : Word) (middle after : SrcState E Γ)
    (why : AssumptionV2.Halt E) (next : Locals E.layout []) (global : St E)
    (addr amt : PrimTy.uint.Denote) (e : THalt)
    (hpay : (ops.pay path a v).run st = (PaymentStep.run ops path a v).run st)
    (hr : receiver ops path a st = (.ok x, middle))
    (ha : amount ops path v middle = (.ok w, after))
    (hc : (ops.address (path ++ [2]) x w [] false).run (L0 E, after.2) =
      (.error why, (next, global)))
    (ir : r.evalT σ = .ok addr) (ia : value.evalT σ = .ok amt) :
    (ExpressionStep.run G F n known ops path (.send a v)).run st =
      (.error why, (after.1, global)) ∧
    (Solidity.Stmt.send pv r value full).runR σ = .ok (sendT σ pv addr amt) ∧
    (Solidity.Stmt.send pv r value full).runR σ ≠ .error e := by
  refine ⟨callback_failure ops path a v st G F n known hpay x w middle after
    why next global hr ha hc, ?_, ?_⟩
  · rw [send_runR, send_eq, ir, ia]; rfl
  · rw [send_runR, send_eq, ir, ia]; intro h; cases h

/-- Raw `pay` failure composes without a delegation equation, preserving its
entire Source error state and the target's actual output/payment binding. -/
theorem compose_raw_pay_failure (why : AssumptionV2.Halt E) (after : SrcState E Γ)
    (addr amt : PrimTy.uint.Denote)
    (hpay : (ops.pay path a v).run st = (.error why, after))
    (ir : r.evalT σ = .ok addr) (ia : value.evalT σ = .ok amt) :
    (ExpressionStep.run G F n known ops path (.send a v)).run st = (.error why, after) ∧
    (Solidity.Stmt.send pv r value full).runR σ = .ok (sendT σ pv addr amt) ∧
    (sendT σ pv addr amt).st =
      (if σ.canPay addr amt then σ.pay addr amt.1 else σ).setLocal pv (σ.canPay addr amt) := by
  have result := compose_pay_failure ops path a v st G F n known pv r value full σ
    (fun s t => s = (.error why, after) ∧ ∃ o, t = .ok o)
    (fun _ _ _ => False) (fun why' after' _ => why' = why ∧ after' = after)
    why after hpay
    (fun e h => by rw [ir] at h; cases h)
    (fun addr' e _ h => by rw [ia] at h; cases h)
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ h => h.elim)
    (fun why' after' _ _ o h _ => by
      rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, o, rfl⟩)
  refine ⟨result.1, ?_, sendT_st σ pv addr amt⟩
  rw [send_runR, send_eq, ir, ia]; rfl

/-- A raw failing pay callback and normally returning payment successor are distinct.
The successor's normal return follows from individual receiver/amount/address steps;
a same-record delegation equation cannot be assumed without transport. -/
theorem separating_raw_pay (why : AssumptionV2.Halt E) (failed : SrcState E Γ)
    (x : Address) (w : Word) (middle after : SrcState E Γ)
    (out : Outcome) (next : Locals E.layout []) (global : St E)
    (raw : (ops.pay path a v).run st = (.error why, failed))
    (hr : receiver ops path a st = (.ok x, middle))
    (ha : amount ops path v middle = (.ok w, after))
    (hc : (ops.address (path ++ [2]) x w [] false).run (L0 E, after.2) =
      (.ok out, (next, global))) :
    (ops.pay path a v).run st ≠ (PaymentStep.run ops path a v).run st := by
  have neq : (Except.error why, failed) ≠ (Except.ok out, (after.1, global)) := by
    intro h
    cases (congrArg Prod.fst h)
  simpa only [raw, payment_run, hr, ha, hc, restore] using neq

/-- Converse separation: a reverting Source callback yields false while a
funded intrinsic payment binds true and books `pay`. -/
theorem separating_revert (x : Address) (w : Word) (middle after : SrcState E Γ)
    (next : Locals E.layout []) (global : St E) (addr amt : PrimTy.uint.Denote)
    (hpay : (ops.pay path a v).run st = (PaymentStep.run ops path a v).run st)
    (hr : receiver ops path a st = (.ok x, middle))
    (ha : amount ops path v middle = (.ok w, after))
    (hc : (ops.address (path ++ [2]) x w [] false).run (L0 E, after.2) =
      (.ok (.revert []), (next, global)))
    (ir : r.evalT σ = .ok addr) (ia : value.evalT σ = .ok amt)
    (yes : σ.canPay addr amt = true) :
    (ExpressionStep.run G F n known ops path (.send a v)).run st =
      (.ok (.val (.bool false)), (after.1, global)) ∧
    (Solidity.Stmt.send pv r value full).runR σ = .ok (sendT σ pv addr amt) ∧
    (sendT σ pv addr amt).st = (σ.pay addr amt.1).setLocal pv true := by
  refine ⟨callback_result ops path a v st G F n known hpay x w middle after
    (.revert []) next global hr ha hc, ?_, ?_⟩
  · rw [send_runR, send_eq, ir, ia]; rfl
  · rw [sendT_st, yes]; rfl

/-- `full` has no modelled effect on intrinsic `send`; this is no gas-fidelity evidence. -/
example : (Solidity.Stmt.send pv r value true).runR σ =
    (Solidity.Stmt.send pv r value false).runR σ := by
  rw [send_runR, send_runR]
end Compose

section Operands
variable {E : Env} {Γ : RCtx} (ops : ExpressionCalls E) (path : List Nat)
  (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256)) (st after : SrcState E Γ)

/-- The amount is the evaluated integer's actual `toNat % 2^256`, with the
complete post-evaluation state. -/
theorem amount_conversion (rv : RVal E.layout (.int IntTy.u256)) (i : Int)
    (h : IntTy.u256.lo ≤ i ∧ i ≤ IntTy.u256.hi)
    (hv : (ops.arguments (path ++ [1]) (.expr v)).run st = (.ok rv, after))
    (hg : rv.get = .ok (.int i h)) :
    amount ops path v st = (.ok ⟨i.toNat % 2 ^ 256, Nat.mod_lt _ (by decide)⟩, after) := by
  simp only [amount, hv, hg]

/-- An amount value-read failure is a Source halt retaining the evaluator's state. -/
theorem amount_read_failure (rv : RVal E.layout (.int IntTy.u256)) (why : Solidity.Source.Halt)
    (hv : (ops.arguments (path ++ [1]) (.expr v)).run st = (.ok rv, after))
    (hg : rv.get = .error why) :
    amount ops path v st = (.error (.source why), after) := by
  simp only [amount, hv, hg]

/-- A receiver value-read failure is a Source halt retaining the evaluator's state. -/
theorem receiver_read_failure (rv : RVal E.layout (.address true)) (why : Solidity.Source.Halt)
    (hv : (ops.arguments (path ++ [0]) (.expr a)).run st = (.ok rv, after))
    (hg : rv.get = .error why) :
    receiver ops path a st = (.error (.source why), after) := by
  simp only [receiver, hv, hg]
end Operands

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.ExternalSendCompose
