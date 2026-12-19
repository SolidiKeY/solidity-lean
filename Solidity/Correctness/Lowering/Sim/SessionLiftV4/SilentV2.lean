import Solidity.Correctness.Lowering.Sim.SessionLiftV4.HashFree
import Solidity.Goals.LoweringSessionV2

/-! # `LiftV2` still refuses the silent compilation

`SessionLiftV2` (`Goals/LoweringSessionV2.lean`) fixes the target parameters
to the Source program's and restricts environments to those addressing the
deployed instance. It still has content: the silent compilation, ready at every
bound, is refused once the Source deployment succeeds in such an environment
(`liftV2_refused_silent`). And the address refusal of v1 has no instance at
`F = P.fixed` (`address_agrees`). -/
namespace Solidity.Correctness.Lowering.Sim.SessionLiftV4

open Solidity.Roadmap (Event SessionEnv Address)
open Solidity.Goals.Shrink.Lowering

/-- At the Source program's own parameters the deployment addresses agree. -/
theorem address_agrees {E : Source.Env} (P : Source.SrcProg E) (e : SessionEnv) :
    ¬ P.fixed.createAddress e.deployer e.deployNonce ≠ P.fixed.createAddress e.deployer e.deployNonce :=
  fun h => h rfl

/-- **The silent compilation is refused by `LiftV2`** for every diagram, in an
environment addressing the deployed instance, once the Source deployment
succeeds. -/
theorem liftV2_refused_silent (D : Diagram) {E : Source.Env} (P : Source.SrcProg E)
    (C : Contract) (e : SessionEnv) (n : Nat) (allowed : e.Allowed)
    (deployed : SessionEnv.ToDeployed P.fixed e)
    {o : Roadmap.Bytes} {a : Address} {rest : List Event}
    (deploys : ((Source.sourceLangEvents E).sem P e n).events =
      deployEvent e (.success o) (some a) :: rest) :
    ¬ LiftV2 D P (silent C) := by
  rintro ⟨⟨pc, abs, need⟩, -⟩
  have sourceReady : (sourceBehaviourV2 D P.fixed P (loweredWorld (silent C))).Ready (pc.envAbs e) n := by
    rw [abs]
    exact ⟨trivial, silent_ready P.fixed C e _ (transport_noFail D n), trivial⟩
  have le := (pc.need_ok e n ⟨allowed, deployed⟩ sourceReady).2
  rw [abs, need] at le
  obtain ⟨rest', head⟩ := silent_events_head P.fixed C e (transport D n)
  have pre := le.1
  change ((Source.sourceLangEvents E).sem P e n).events <+:
    ((Semantics.IntrinsicSession.spec P.fixed).lang.sem (loweredWorld (silent C)) e
      (transport D n)).events at pre
  rw [deploys, head] at pre
  have hd := (List.cons_prefix_cons.1 pre).1
  simp only [deployEvent, Event.deploy.injEq] at hd
  obtain ⟨-, -, -, -, h⟩ := hd
  cases h

end Solidity.Correctness.Lowering.Sim.SessionLiftV4
