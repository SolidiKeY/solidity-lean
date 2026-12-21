import Solidity.Source.AssumptionV2.Recursive
import Solidity.Correctness.Lowering.Total.Contract
import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.AllocBytes

/-! Controls for the exact `try` and `send` equations: the intrinsic probe has one
distinguishable clause per outcome; the Source controls take outcomes as hypotheses. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.ExternalCallStatement

open Solidity.Semantics (lookupBy)
open Correctness.Lowering.Total.Pipeline.Simulation.ExternalCallStatement

section Intrinsic
variable {C : Contract} {Γ : Ctx} (call : ExtCall C Γ) (x : Var) (σ : State C Γ)

/-- Success returns, `Error` panics, `Panic` reverts with the code's low byte, fallback diverges. -/
def probe : TStep C Γ Γ :=
  TRun.tryCall (ρ := []) (ps := []) call .nil .refl (fun τ => .ok ⟨τ, List.prefix_refl _⟩)
    .refl (fun _ => .error .panic) (.some x) .refl
    (fun τ => .error (.revertWith [UInt8.ofNat τ.env.1.1.toNat]))
    .refl (fun _ => .error .diverge) .nil .refl (fun τ => .ok ⟨τ, List.prefix_refl _⟩) false

variable (hz : (call.addr.evalT σ).1 ≠ 0)
include hz

/-- A successful try: the success clause runs and its scope closes. -/
example {vs} (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.ok vs)) :
    probe call x σ = .ok ⟨σ, List.prefix_refl _⟩ :=
  try_world_ok (ρ := []) call .nil _ _ _ _ _ _ _ _ _ _ _ _ false σ hz rfl hx rfl rfl

/-- Catch of `Error` data: the `Error` clause's own halt. -/
example {m} (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.error m)) :
    probe call x σ = .error .panic :=
  try_world_error (ρ := []) call .nil _ _ _ _ _ _ _ _ _ _ _ _ false σ hz rfl hx rfl

/-- Catch of a `Panic` code: the clause reads the code the entry carries. -/
example {c} (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.panic c)) :
    probe call x σ = .error (.revertWith [UInt8.ofNat c.1.toNat]) :=
  try_world_panic (ρ := []) call .nil _ _ _ _ _ _ _ _ _ _ _ _ false σ hz rfl hx rfl

/-- A fallback catch: the clause's own halt (here divergence) passes the close unchanged. -/
example {d} (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.other d)) :
    probe call x σ = .error .diverge :=
  try_world_other (ρ := []) call .nil _ _ _ _ _ _ _ _ _ _ _ _ false σ hz rfl hx rfl

omit hz
/-- A halting operand prefix (a failing receiver capture): the call is never made. -/
example (τ : State C Γ) : TRun.seq (fun _ => .error .panic) (probe call x) τ = .error .panic :=
  prefix_halt _ _ τ rfl

/-- `send` succeeding and failing: never a halt; only an accepted payment is booked. -/
example (pv : Idx Γ (.val .bool)) (r a : Val C Γ .uint) {addr amt : PrimTy.uint.Denote}
    (hr : r.evalT σ = .ok addr) (ha : a.evalT σ = .ok amt) (full b : Bool)
    (h : σ.canPay addr amt = b) : ∃ o, (Stmt.send pv r a full).runR σ = .ok o ∧
      o.st = (if b then σ.pay addr amt.1 else σ).setLocal pv b :=
  ⟨_, by rw [send_runR, send_eq, hr, ha]; rfl, by subst h; exact sendT_st σ pv addr amt⟩
end Intrinsic

section Source
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Roadmap

variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx}
  (G : Glob E) (ops : StatementCalls E) (F : Fr) (n nps : Nat)
  (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
  {dn : DeclName} {ps rs : List STy} (target : RExpr E Γ (.contract dn)) (decl : Decl)
  (args : RConvArgs E Γ ps) (ok : Items E R M k (rs.reverseAux Γ) Δ)

/-- A failing receiver operand: its halt and state are the statement's. -/
example (cbind : Bool) (cat : Items E R M k (catchCtx cbind Γ) Θ) (locals : Locals E.layout Γ)
    (outer : Locals E.layout []) (s : St E) {why} {st1 : AssumptionV2.State E Γ}
    (hrecv : (ops.expression F (path ++ [0]) calls target).run (locals, s) = (.error why, st1)) :
    (StatementStep.tryCall G ops F n nps ph path calls target decl args ok cbind cat locals).run
      (outer, s) = (.error why, (outer, st1.2)) := by
  rw [source_try_run, sourceCallee_run, hrecv]

/-- A fallback catch whose body breaks: the jump passes the scope close. -/
example (cat : Items E R M k (catchCtx false Γ) Θ) (data : Bytes) (l1 l2 : Locals E.layout Γ)
    (st st1 : AssumptionV2.State E [])
    (hbody : (ops.items F (path ++ [4]) calls nps ph cat l1).run st = (.ok (.brk l2), st1)) :
    (sourceClause ops F nps ph path calls ok false cat (.revert data) l1).run st =
      (.ok (.brk l2), st1) := by
  rw [sourceClause_plain_run, hbody]; rfl

/-- `send` succeeding and failing: `true` and `false`, with the payment's state. -/
example (xcalls : ExpressionCalls E) (known : Bool) (a : RExpr E Γ (.address true))
    (v : RExpr E Γ (.int IntTy.u256)) (st st1 st2 : AssumptionV2.State E Γ) {d}
    (hpay : (xcalls.pay path a v).run st = (.ok (.success d), st1))
    (hrev : (xcalls.pay path a v).run st2 = (.ok (.revert d), st1)) :
    (ExpressionStep.run G F n known xcalls path (.send a v)).run st = (.ok (.val (.bool true)), st1) ∧
    (ExpressionStep.run G F n known xcalls path (.send a v)).run st2 = (.ok (.val (.bool false)), st1) := by
  rw [source_send_run, source_send_run, hpay, hrev]; exact ⟨rfl, rfl⟩
end Source

#print axioms try_zero #print axioms try_world_none #print axioms try_world_undecoded
#print axioms try_self_ok #print axioms try_self_caught #print axioms try_self_halt
#print axioms source_try_run #print axioms sourceEnter_run #print axioms sourceClause_success_run
#print axioms sourceClause_bound_run #print axioms source_pay_run

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.ExternalCallStatement
