import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ExternalCallStatement
import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlBranch

/-! Phase-local self-call `try` composition for `Solidity.Goals.lowerLoopsCorrect`.
The parent supplies the outcome, payload/decoder and selected-body agreements.
In particular, a Source callee error is not a returned revert outcome. No
producer association, canonical decoder, induction or data-binding catch is
supplied here. Short return data and failed decoding remain observable. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ExternalSelfTryCompose

open ExternalCallStatement
open Solidity.Source (Env RCtx STy SCtx Locals St Fr Decl Glob DeclName RExpr RConvArgs
  Vals catchCtx decodeVals)
open Solidity.Source.AssumptionV2 (Result StatementCalls Continuation AM Items)
open Solidity.Roadmap (Bytes Outcome)

abbrev SrcResult (E : Env) (Γ Δ : RCtx) := Result E [] (Source.Out E.layout Γ Δ)

/-- The success clause restores the outer scope before closing it. Failures
retain their entire state, including refusals. -/
def closeSuccess {E : Env} {Γ Δ Θ : RCtx} : SrcResult E Δ Θ → SrcResult E Γ Γ
  | (.error why, st) => (.error why, st)
  | (.ok o, st) => AM.inject (o.up Γ >>= Source.Out.close, st)

/-- Successful self return: pop return locals and compose both heap extensions. -/
def finishSuccess {C : Contract} {H : HTy} {Γ ρ Δ : Ctx}
    (h : Ext (ρ ++ Γ) Δ) (o : Out C H (ρ ++ Γ))
    (r : TRes (Out C o.st.H Δ)) : TRes (Out C H Γ) :=
  r.map fun q => ⟨q.st.drop ((Ext.append Γ ρ).trans h), o.ext.trans q.ext⟩

/-- An optional exact byte bridge, not an asserted Source/intrinsic theorem.
The indexed witness retains the intrinsic decoder tests (including both `none`
conditions). Direct panic requires a separate code/payload correspondence. -/
def exactPayload (panicCode : Semantics.Word) (data : Bytes) {e : THalt} : SelfCatch e → Prop
  | .bare => data = []
  | .error (d := d) _ => data = d
  | .panicData (d := d) _ _ => data = d
  | .otherData (d := d) _ _ => data = d
  | .panic => Semantics.decodeError data = none ∧ Semantics.decodePanic data = some panicCode

/-- Local callee agreement only. Success does not assert that its bytes decode;
catching requires a returned Source revert and an explicit payload bridge.
A Source error cannot silently be treated as a caught revert. -/
inductive CallAgree {E : Env} {Γ : RCtx} {C : Contract} {H : HTy} {Γr : Ctx}
    (Payload : Bytes → {e : THalt} → SelfCatch e → Prop) :
    Result E Γ Outcome → TRes (Out C H Γr) → Prop where
  | success (data : Bytes) (l : Locals E.layout Γ) (s : St E) (o : Out C H Γr) :
      CallAgree Payload (.ok (.success data), (l, s)) (.ok o)
  | caught (data : Bytes) (l : Locals E.layout Γ) (s : St E) {e : THalt}
      (k : SelfCatch e) (bridge : Payload data k) :
      CallAgree Payload (.ok (.revert data), (l, s)) (.error e)
  | halt (why : Source.AssumptionV2.Halt E) (l : Locals E.layout Γ) (s : St E)
      (e : THalt) (uncaught : e = .exhausted ∨ e = .diverge) :
      CallAgree Payload (.error why, (l, s)) (.error e)

section Compose
variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx}
  (G : Glob E) (ops : StatementCalls E) (F : Fr) (n nps : Nat)
  (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
  {dn : DeclName} {ps rs : List STy} (target : RExpr E Γ (.contract dn)) (decl : Decl)
  (args : RConvArgs E Γ ps) (sok : Items E R M k (rs.reverseAux Γ) Δ)
  (cat : Items E R M k (catchCtx false Γ) Θ) (locals : Locals E.layout Γ)
  (outer : Locals E.layout []) (before : St E)
variable {C : Contract} {Γi ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ips Γf : Ctx}
  (call : ExtCall C Γi) (rets : Binders ρ)
  (h₁ : Ext (ρ ++ Γi) Γ₁) (ok : TStep C (ρ ++ Γi) Γ₁)
  (h₂ : Ext Γi Γ₂) (err : TStep C Γi Γ₂) (code : CodeBinder κ)
  (h₃ : Ext (κ ++ Γi) Γ₃) (pnc : TStep C (κ ++ Γi) Γ₃)
  (h₄ : Ext Γi Γ₄) (other : TStep C Γi Γ₄) (sargs : Args C Γi ips)
  (hs : Ext (ρ ++ ips) Γf) (sbody : TStep C (ρ ++ ips) Γf) (self : Bool) (σ : State C Γi)

local notation "CALLEE" => ExceptT.run (sourceCallee G ops F n path calls target decl args) (locals, before)
local notation "FRAME" => TRun.call sargs (CallRet.rets (Binders.toRet rets)) hs sbody σ
local notation "SOURCE" => ExceptT.run (Source.AssumptionV2.StatementStep.tryCall G ops F n nps ph path calls target decl args
  sok false cat locals) (outer, before)
local notation "TARGET" => TRun.tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ

/-- Composition from local call outcomes, return decoding/value agreement and
selected-body agreement. The relation and payload bridge are application supplied.
All complete states, scope restoration, panic-code binding and heap extensions
are retained. No premise is the relation of the two whole `try` computations. -/
theorem compose
    (Rel : SrcResult E Γ Γ → TRes (Out C σ.H Γi) → Prop)
    (ValuesAgree : Vals E.layout rs → Locals E.layout Γ → St E → State C (ρ ++ Γi) → Prop)
    (Payload : Bytes → {e : THalt} → SelfCatch e → Prop)
    (hz : (call.addr.evalT σ).1 ≠ 0)
    (hf : (self && decide ((call.addr.evalT σ).1 = σ.tx.selfAddress.1)) = true)
    (hcalls : CallAgree Payload CALLEE FRAME)
    (hshort : ∀ data l s o, CALLEE = (.ok (.success data), (l, s)) → FRAME = .ok o →
      data.length < 32 * rs.length →
      Rel (.error (.source (.revert [])), (outer, s)) (finishSuccess h₁ o (ok o.st)))
    (hdecode : ∀ data l s o why, CALLEE = (.ok (.success data), (l, s)) → FRAME = .ok o →
      ¬ data.length < 32 * rs.length → decodeVals E.layout data rs 0 = .error why →
      Rel (.error (.source why), (outer, s)) (finishSuccess h₁ o (ok o.st)))
    (hvalues : ∀ data l s o vs, CALLEE = (.ok (.success data), (l, s)) → FRAME = .ok o →
      ¬ data.length < 32 * rs.length → decodeVals E.layout data rs 0 = .ok vs →
      ValuesAgree vs l s o.st)
    (hbody : ∀ data l s o vs, CALLEE = (.ok (.success data), (l, s)) → FRAME = .ok o →
      ¬ data.length < 32 * rs.length → decodeVals E.layout data rs 0 = .ok vs →
      ValuesAgree vs l s o.st →
      Rel (closeSuccess ((ops.items F (path ++ [3]) calls nps ph sok (vs.onto l)).run (outer, s)))
        (finishSuccess h₁ o (ok o.st)))
    (hcatch : ∀ data l s e (w : SelfCatch e), CALLEE = (.ok (.revert data), (l, s)) →
      FRAME = .error e → Payload data w →
      Rel (ControlBranch.closeArm ((ops.items F (path ++ [4]) calls nps ph cat l).run (outer, s)))
        (selfCatchResult call h₂ err code h₃ pnc h₄ other σ w))
    (hhalt : ∀ why l s e, CALLEE = (.error why, (l, s)) → FRAME = .error e →
      (e = .exhausted ∨ e = .diverge) → Rel (.error why, (outer, s)) (.error e)) :
    Rel SOURCE TARGET := by
  generalize hsrc : CALLEE = sr at hcalls
  generalize hint : FRAME = ir at hcalls
  cases hcalls with
  | success data l s o =>
    simp only [source_try_run, hsrc]
    rw [try_self_ok call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ hz hf hint rfl]
    rw [sourceClause_success_run]
    change Rel _ (finishSuccess h₁ o (ok o.st))
    by_cases hlen : data.length < 32 * rs.length
    · simp only [hlen, if_true]
      exact hshort data l s o hsrc hint hlen
    · simp only [hlen, if_false]
      cases hd : decodeVals E.layout data rs 0 with
      | error why => exact hdecode data l s o why hsrc hint hlen hd
      | ok vs =>
        have hb := hbody data l s o vs hsrc hint hlen hd (hvalues data l s o vs hsrc hint hlen hd)
        rcases hr : (ops.items F (path ++ [3]) calls nps ph sok (vs.onto l)).run (outer, s) with ⟨r, st⟩
        cases r <;> simpa only [closeSuccess, hr] using hb
  | caught data l s w bridge =>
    simp only [source_try_run, hsrc]
    rw [try_self_caught call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ hz hf w hint]
    rw [sourceClause_plain_run]
    have hb := hcatch data l s _ w hsrc hint bridge
    rcases hr : (ops.items F (path ++ [4]) calls nps ph cat l).run (outer, s) with ⟨r, st⟩
    cases r with
    | error why => simpa only [ControlBranch.closeArm, hr] using hb
    | ok o => cases hd : o.close <;> simpa only [ControlBranch.closeArm, AM.inject, hr, hd] using hb
  | halt why l s e he =>
    simp only [source_try_run, hsrc]
    rw [try_self_halt call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ hz hf he hint]
    exact hhalt why l s e hsrc hint he

/-- Operand/prelude failures bypass the catch. Every intrinsic halt is allowed;
Source outer locals and the failure's complete global state are restored. -/
theorem compose_prefix {Γ₀ Γp : Ctx} (pre : TStep C Γ₀ Γp) (next : TStep C Γp Γp)
    (τ : State C Γ₀) (Rel : SrcResult E Γ Γ → TRes (Out C τ.H Γp) → Prop)
    {why : Source.AssumptionV2.Halt E} {l : Locals E.layout Γ} {after : St E} {e : THalt}
    (hsrc : CALLEE = (.error why, (l, after))) (hp : pre τ = .error e)
    (hag : Rel (.error why, (outer, after)) (.error e)) :
    Rel SOURCE (TRun.seq pre next τ) := by
  rw [source_try_run, hsrc, prefix_halt pre next τ hp]
  exact hag

end Compose
end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ExternalSelfTryCompose
