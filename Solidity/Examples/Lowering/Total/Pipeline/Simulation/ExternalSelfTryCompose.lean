import Solidity.Correctness.Lowering.Total.Contract
import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.AllocBytes
import Solidity.Source.AssumptionV2.StatementTraversal

/-! Composition controls, including the non-interchangeability of Source
callee errors and returned reverts. These use local execution equations, not
an assumed whole-try simulation or an actual producer correctness claim. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.ExternalSelfTryCompose
open Correctness.Lowering.Total.Pipeline.Simulation
open ExternalCallStatement ExternalSelfTryCompose
open Solidity.Source (Env RCtx STy SCtx Locals St Fr Decl Glob DeclName RExpr RConvArgs
  Vals catchCtx decodeVals)
open Solidity.Source.AssumptionV2 (StatementCalls Continuation Items)
open Solidity.Roadmap (Bytes Outcome)

/-- `try this.f()` success keeps both heap extensions and the entire dropped state. -/
example {C : Contract} {H : HTy} {Γ ρ Δ : Ctx} (h : Ext (ρ ++ Γ) Δ)
    (o : Out C H (ρ ++ Γ)) (q : Out C o.st.H Δ) :
    finishSuccess h o (.ok q) =
      .ok ⟨q.st.drop ((Ext.append Γ ρ).trans h), o.ext.trans q.ext⟩ := rfl

/-- Catch payload controls retain Error priority and both undecodable conditions. -/
example (pc : Semantics.Word) : exactPayload pc [] .bare := rfl
example (pc : Semantics.Word) {d m} (h : Semantics.decodeError d = some m) :
    exactPayload pc d (.error h) := rfl
example (pc : Semantics.Word) {d c} (h : Semantics.decodeError d = none)
    (hp : Semantics.decodePanic d = some c) : exactPayload pc d (.panicData h hp) := rfl
example (pc : Semantics.Word) {d} (h : Semantics.decodeError d = none)
    (hp : Semantics.decodePanic d = none) : exactPayload pc d (.otherData h hp) := rfl
example (pc : Semantics.Word) {d} (h : Semantics.decodeError d = none)
    (hp : Semantics.decodePanic d = some pc) : exactPayload pc d .panic := ⟨h, hp⟩

section Dispatch
variable {C : Contract} {Γ : Ctx} (call : ExtCall C Γ) (x : Var) (σ : State C Γ)

/-- Distinguishing handlers: Error returns the caller state, Panic exposes its
bound code byte, fallback diverges. -/
def catchProbe {e : THalt} (w : SelfCatch e) : TRes (Out C σ.H Γ) :=
  selfCatchResult call .refl (fun τ => .ok ⟨τ, List.prefix_refl _⟩) (.some x) .refl
    (fun τ => .error (.revertWith [UInt8.ofNat τ.env.1.1.toNat]))
    .refl (fun _ => .error .diverge) σ w

example : catchProbe call x σ .bare = .error .diverge := rfl
example {d m} (h : Semantics.decodeError d = some m) :
    catchProbe call x σ (.error h) = .ok ⟨σ, List.prefix_refl _⟩ := rfl
example {d c} (h : Semantics.decodeError d = none) (hp : Semantics.decodePanic d = some c) :
    catchProbe call x σ (.panicData h hp) = .error (.revertWith [UInt8.ofNat c.1.toNat]) := rfl
example {d} (h : Semantics.decodeError d = none) (hp : Semantics.decodePanic d = none) :
    catchProbe call x σ (.otherData h hp) = .error .diverge := rfl
example : catchProbe call x σ .panic =
    .error (.revertWith [UInt8.ofNat (TRun.selfPanicCode call σ).1.toNat]) := rfl
end Dispatch

section Composition
variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx}
  (G : Glob E) (ops : StatementCalls E) (F : Fr) (n nps : Nat)
  (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
  {dn : DeclName} {ps : List STy} (target : RExpr E Γ (.contract dn)) (decl : Decl)
  (args : RConvArgs E Γ ps) (sok : Items E R M k Γ Δ)
  (cat : Items E R M k (catchCtx false Γ) Θ) (locals : Locals E.layout Γ)
  (outer : Locals E.layout []) (before : St E)
variable {C : Contract} {Γi ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ips Γf : Ctx}
  (call : ExtCall C Γi) (rets : Binders ρ)
  (h₁ : Ext (ρ ++ Γi) Γ₁) (ok : TStep C (ρ ++ Γi) Γ₁)
  (h₂ : Ext Γi Γ₂) (err : TStep C Γi Γ₂) (code : CodeBinder κ)
  (h₃ : Ext (κ ++ Γi) Γ₃) (pnc : TStep C (κ ++ Γi) Γ₃)
  (h₄ : Ext Γi Γ₄) (other : TStep C Γi Γ₄) (sargs : Args C Γi ips)
  (hs : Ext (ρ ++ ips) Γf) (sbody : TStep C (ρ ++ ips) Γf) (self : Bool) (σ : State C Γi)
  (hz : (call.addr.evalT σ).1 ≠ 0)
  (hf : (self && decide ((call.addr.evalT σ).1 = σ.tx.selfAddress.1)) = true)
local notation "CALLEE" => ExceptT.run (sourceCallee G ops F n path calls target decl args) (locals, before)
local notation "FRAME" => TRun.call sargs (CallRet.rets (Binders.toRet rets)) hs sbody σ
local notation "SOURCE" => ExceptT.run (Source.AssumptionV2.StatementStep.tryCall G ops F n nps ph path calls target decl args
  (rs := []) sok false cat locals) (outer, before)
local notation "TARGET" => TRun.tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ

/-- Successful no-return callee: actual success body results and complete states
are related after both scope restorations, using the generic composition theorem. -/
example (l : Locals E.layout Γ) (s : St E) (o : Out C σ.H (ρ ++ Γi))
    (body : ExternalSelfTryCompose.SrcResult E Γ Δ)
    (hc : CALLEE = (.ok (.success []), (l, s))) (hi : FRAME = .ok o)
    (hb : (ops.items F (path ++ [3]) calls nps ph sok l).run (outer, s) = body) :
    SOURCE = closeSuccess body ∧ TARGET = finishSuccess h₁ o (ok o.st) := by
  apply compose (rs := []) G ops F n nps ph path calls target decl args sok cat locals outer before
    call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ
    (fun a b => a = closeSuccess body ∧ b = finishSuccess h₁ o (ok o.st))
    (fun _ _ _ _ => True) (exactPayload (TRun.selfPanicCode call σ)) hz hf
  · rw [hc, hi]; exact .success [] l s o
  · intro data l' s' o' hc' hi' hlen
    exact (Nat.not_lt_zero _ hlen).elim
  · intro data l' s' o' why hc' hi' hlen hd
    cases hd
  · intro data l' s' o' vs hc' hi' hlen hd
    trivial
  · intro data l' s' o' vs hc' hi' hlen hd hv
    rw [hc] at hc'
    rcases hc' with ⟨rfl, rfl, rfl⟩
    simp only [hi, Except.ok.injEq] at hi'
    cases hi'
    simp only [decodeVals] at hd
    cases hd
    exact ⟨congrArg closeSuccess hb, rfl⟩
  · intro data l' s' e w hc' hi' hp
    rw [hc] at hc'; cases hc'
  · intro why l' s' e hc' hi' he
    rw [hc] at hc'; cases hc'

/-- Caught self failure: all five classifications use the actual Source catch
and caller-side intrinsic handler; handler failure is not caught again. -/
example (data : Bytes) (l : Locals E.layout Γ) (s after : St E) {e : THalt}
    (w : SelfCatch e) (hp : exactPayload (TRun.selfPanicCode call σ) data w)
    (why : Source.AssumptionV2.Halt E) (bodyHalt : THalt)
    (hc : CALLEE = (.ok (.revert data), (l, s))) (hi : FRAME = .error e)
    (hb : (ops.items F (path ++ [4]) calls nps ph cat l).run (outer, s) =
      (.error why, (outer, after))) :
    SOURCE = (.error why, (outer, after)) ∧
      TRun.tryCall call rets h₁ ok h₂ (fun _ => .error bodyHalt) code h₃
        (fun _ => .error bodyHalt) h₄ (fun _ => .error bodyHalt) sargs hs sbody self σ =
          .error bodyHalt := by
  apply compose (rs := []) G ops F n nps ph path calls target decl args sok cat locals outer before
    call rets h₁ ok h₂ (fun _ => .error bodyHalt) code h₃ (fun _ => .error bodyHalt)
    h₄ (fun _ => .error bodyHalt) sargs hs sbody self σ
    (fun a b => a = (.error why, (outer, after)) ∧ b = .error bodyHalt)
    (fun _ _ _ _ => True) (exactPayload (TRun.selfPanicCode call σ)) hz hf
  · rw [hc, hi]; exact .caught data l s w hp
  · intro d l' s' o hc' hi' hlen
    rw [hc] at hc'; cases hc'
  · intro d l' s' o reason hc' hi' hlen hd
    rw [hc] at hc'; cases hc'
  · intro d l' s' o vs hc' hi' hlen hd; trivial
  · intro d l' s' o vs hc' hi' hlen hd hv
    rw [hc] at hc'; cases hc'
  · intro d l' s' e' w' hc' hi' hp'
    rw [hc] at hc'
    rcases hc' with ⟨rfl, rfl, rfl⟩
    constructor
    · rw [hb]; rfl
    · cases w' <;> rfl
  · intro reason l' s' e' hc' hi' he
    rw [hc] at hc'; cases hc'

/-- Uncaught exhaustion and divergence both compose, without identifying them. -/
example (why : Source.AssumptionV2.Halt E) (l : Locals E.layout Γ) (after : St E)
    (e : THalt) (he : e = .exhausted ∨ e = .diverge)
    (hc : CALLEE = (.error why, (l, after))) (hi : FRAME = .error e) :
    SOURCE = (.error why, (outer, after)) ∧ TARGET = .error e := by
  apply compose (rs := []) G ops F n nps ph path calls target decl args sok cat locals outer before
    call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ
    (fun a b => a = (.error why, (outer, after)) ∧ b = .error e)
    (fun _ _ _ _ => True) (exactPayload (TRun.selfPanicCode call σ)) hz hf
  · rw [hc, hi]; exact .halt why l after e he
  · intro d l' s' o hc' hi' hlen
    rw [hc] at hc'; cases hc'
  · intro d l' s' o reason hc' hi' hlen hd
    rw [hc] at hc'; cases hc'
  · intro d l' s' o vs hc' hi' hlen hd; trivial
  · intro d l' s' o vs hc' hi' hlen hd hv
    rw [hc] at hc'; cases hc'
  · intro d l' s' e' w hc' hi' hp
    rw [hc] at hc'; cases hc'
  · intro reason l' s' e' hc' hi' he'
    rw [hc] at hc'
    rcases hc' with ⟨rfl, rfl, rfl⟩
    simp only [hi, Except.error.injEq] at hi'
    cases hi'
    exact ⟨rfl, rfl⟩

/-- Separating control: a Source callee error bypasses catch, whereas an
intrinsic bare frame revert enters fallback. Equal revert bytes are insufficient. -/
example (l : Locals E.layout Γ) (after : St E)
    (hc : CALLEE = (.error (.source (.revert [])), (l, after)))
    (hi : FRAME = .error .revert) :
    SOURCE = (.error (.source (.revert [])), (outer, after)) ∧
      TRun.tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ (fun _ => .error .panic)
        sargs hs sbody self σ = .error .panic := by
  constructor
  · rw [source_try_run, hc]
  · exact try_self_caught call rets h₁ ok h₂ err code h₃ pnc h₄ (fun _ => .error .panic)
      sargs hs sbody self σ hz hf .bare hi

/-- A reverting operand prefix is propagated rather than caught, with the
Source failure state and original outer locals intact. -/
example (l : Locals E.layout Γ) (after : St E) (next : TStep C Γi Γi)
    (hc : CALLEE = (.error (.source (.revert [])), (l, after))) :
    SOURCE = (.error (.source (.revert [])), (outer, after)) ∧
      TRun.seq (fun _ => .error .revert) next σ = .error .revert := by
  exact compose_prefix (rs := []) G ops F n nps ph path calls target decl args sok cat locals outer before
    (fun _ => .error .revert) next σ
    (fun a b => a = (.error (.source (.revert [])), (outer, after)) ∧ b = .error .revert)
    hc rfl ⟨rfl, rfl⟩

end Composition
end Solidity.Examples.Lowering.Total.Pipeline.Simulation.ExternalSelfTryCompose
