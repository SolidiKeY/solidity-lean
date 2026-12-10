import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ExternalWorldTryCompose
import Solidity.Examples.Lowering.Total.Pipeline.Simulation.ExternalCallStatement

namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.ExternalWorldTryCompose
open Correctness.Lowering.Total.Pipeline.Simulation.ExternalWorldTryCompose
open Correctness.Lowering.Total.Pipeline.Simulation.ExternalCallStatement
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Roadmap

/-- Empty raw reverts are fallback data, not an encoded Error(string). -/
example : PayloadAgree [] (.other []) ∧ ¬ PayloadAgree [] (.error []) := by unfold PayloadAgree; decide

/-- A source success is never a classified target failure, regardless of the
return decoder relation. -/
example (returns : Bytes → List Semantics.Word → Prop) (data raw : Bytes) :
    ¬ OutcomeAgree returns (.success data) (.other raw) := by
  intro h; exact h

/-- Intrinsic exhaustion and divergence remain distinct; canonical relation
specialization is a parent obligation. -/
example : THalt.exhausted ≠ THalt.diverge := by intro h; cases h

/-- Error classification retains embedded zero bytes in the decoded reason. -/
example : PayloadAgree (Semantics.encodeError [65, 0, 66]) (.error [65, 0, 66]) := by unfold PayloadAgree; decide

/-- Canonical panic data binds the exact code; labeling it Other is a mismatch. -/
example : PayloadAgree (Semantics.encodePanic 17) (.panic ⟨17, by decide⟩) ∧
    ¬ PayloadAgree (Semantics.encodePanic 17) (.other (Semantics.encodePanic 17)) := by unfold PayloadAgree; decide

section Operands
variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx}
  (G : Glob E) (ops : StatementCalls E) (F : Fr) (n nps : Nat)
  (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
  {dn : DeclName} {ps rs : List STy} (target : RExpr E Γ (.contract dn)) (decl : Decl)
  (args : RConvArgs E Γ ps) (okS : Items E R M k (rs.reverseAux Γ) Δ)
  (cbind : Bool) (cat : Items E R M k (catchCtx cbind Γ) Θ)
  (locals : Locals E.layout Γ) (outer : Locals E.layout []) (before : St E)

/-- A failing receiver and a zero-address world target compose to their exact
failures. Neither side executes a catch; the source failure state is retained. -/
example {C : Contract} {Γi : Solidity.Ctx} (call : ExtCall C Γi) (x : Var)
    (σ : Solidity.State C Γi) (why : AssumptionV2.Halt E) (st1 : AssumptionV2.State E Γ)
    (hr : (ops.expression F (path ++ [0]) calls target).run (locals, before) = (.error why, st1))
    (hz : (call.addr.evalT σ).1 = 0) :
    (StatementStep.tryCall G ops F n nps ph path calls target decl args okS cbind cat locals).run
      (outer, before) = (.error why, (outer, st1.2)) ∧
      ExternalCallStatement.probe call x σ = .error .revert := by
  have hc : (sourceCallee G ops F n path calls target decl args).run (locals, before) =
      (.error why, st1) := by
    apply callee_compose G ops F n path calls target decl args (locals, before)
      (fun result => result = (.error why, st1))
    · intro why' next h; rw [hr] at h; cases h; rfl
    · intro rv next why' h _; rw [hr] at h; cases h
    · intro rv next a why' after h _ _; rw [hr] at h; cases h
    · intro rv next a vs after h _ _; rw [hr] at h; cases h
  unfold ExternalCallStatement.probe
  apply compose_total (Rel := fun s t => s = (.error why, (outer, st1.2)) ∧ t = .error .revert)
    (returns := fun _ _ => True) (hf := rfl)
  · intro why' next after h
    rw [hc] at h
    cases h
    exact ⟨rfl, by simp only [worldResult, hz, if_true]⟩
  · intro out next after h; rw [hc] at h; cases h
  · intro out next after h; rw [hc] at h; cases h
  · intro out next after entry h; rw [hc] at h; cases h
  · intro out next after entry h; rw [hc] at h; cases h

/-- Encoding failure is propagated before instance lookup or address execution,
with the encoding phase's actual state rather than the entry state. -/
example (a : Address) (vs : Vals E.layout ps) (st st1 : AssumptionV2.State E Γ)
    (why : Source.Halt) (he : (Source.encodeVals F n false vs.toR).run st = (.error why, st1)) :
    (sourceEnter G ops F n path calls decl a vs).run st = (.error (.source why), st1) := by
  apply enter_compose G ops F n path calls decl a vs st (fun result => result = (.error (.source why), st1))
  · intro why' next h; rw [he] at h; cases h; rfl
  · intro data next why' after h _; rw [he] at h; cases h
  · intro data next inst after h _ _; rw [he] at h; cases h
  · intro data next inst after result next' after' h _ _ _; rw [he] at h; cases h

/-- A raw fallback revert selects the source plain catch and intrinsic Other
clause. The body failure and its complete state survive composition. -/
example {C : Contract} {Γi : Solidity.Ctx} (call : ExtCall C Γi) (x : Var)
    (σ : Solidity.State C Γi) (raw : Bytes) (next : Locals E.layout Γ) (after : St E)
    (catPlain : Items E R M k (catchCtx false Γ) Θ)
    (why : AssumptionV2.Halt E) (finished : AssumptionV2.State E [])
    (hc : (sourceCallee G ops F n path calls target decl args).run (locals, before) =
      (.ok (.revert raw), (next, after)))
    (hp : PayloadAgree raw (.other raw))
    (hz : (call.addr.evalT σ).1 ≠ 0)
    (hx : Semantics.lookupBy (call.keyT σ) σ.tx.ext = some (.other raw))
    (hb : (ops.items F (path ++ [4]) calls nps ph catPlain next).run (outer, after) =
      (.error why, finished)) :
    (StatementStep.tryCall G ops F n nps ph path calls target decl args okS false catPlain locals).run
      (outer, before) = (.error why, finished) ∧
      ExternalCallStatement.probe call x σ = .error .diverge := by
  unfold ExternalCallStatement.probe
  apply compose_total (Rel := fun s t => s = (.error why, finished) ∧ t = .error .diverge)
    (returns := fun _ _ => True) (hf := rfl)
  · intro why' next' after' h; rw [hc] at h; cases h
  · intro out next' after' h zero; exact (hz zero).elim
  · intro out next' after' h _ missing; rw [hx] at missing; cases missing
  · intro out next' after' entry h _ entryEq _
    rw [hc] at h
    cases h
    rw [hx] at entryEq
    cases entryEq
    simp only [ClauseAgree, hb, worldResult, hz, if_false, hx]
    exact ⟨True.intro, rfl⟩
  · intro out next' after' entry h _ entryEq mismatch
    rw [hc] at h
    cases h
    rw [hx] at entryEq
    cases entryEq
    exact (mismatch hp).elim

end Operands
end Solidity.Examples.Lowering.Total.Pipeline.Simulation.ExternalWorldTryCompose
