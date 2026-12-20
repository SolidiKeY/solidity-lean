import Solidity.Goals.LoweringSession
import Solidity.Correctness.Lowering.Sim.Match.DiagramV4

/-! # `Lift` refuses a ready compilation deploying at another address

`Shrink.Lowering.SessionLift D` quantifies the target parameters `F`
independently of the Source program `P`. The Source session deploys at
`P.fixed.createAddress` (`Source.sessionAtEvents`); the lowered session deploys
at `F.createAddress` (`IntrinsicSession.deploy`), and its first event is that
deployment, with address `none` or `some (F.createAddress …)`
(`run_events_head`). So once the two addresses differ, a forward clause at a
horizon where the Source deployment succeeds and the lowered session is
`Ready` fails (`lift_refused_address`), whatever the diagram and whatever the
compilation.

* `lift_refused_head`: the forward clause of `Lift` fails at any ready horizon
  whose lowered session starts with another event than the Source session.
* `lift_refused_address`: the address instance, for every `D` and `c`.
* `ready_of_hashed_nil`: a lowered session that hashes nothing is `Ready` at
  every bound without resource failure (no instance of the refusal is built here).
* `sessionLift_unready`: under `SessionLift diagramV4` (production names), the
  compilation it gives for a fragment program is never `Ready` at a horizon
  where the Source deployment succeeds at an address `F` does not produce. The
  only witnesses left are compilations whose every such run violates the hash
  premise or the `hashBound` count (`sessionLift_hashes`). At those horizons the
  forward clause of `Lift` and `Agrees` hold vacuously; the backward clause
  (`PassCorrect.back`) does not read readiness and is not addressed here.

Nothing here reads the diagram beyond `D.fuel`; no `SimulatesV2` or elaborator
fact is used. `SessionLift diagramV4` itself is neither proved nor refuted:
refuting it through the forward clause needs that no accepted compilation makes
every deployment frame collide, which reads the `partial` elaborator behind
`Compilation.ctorProg`. -/
namespace Solidity.Correctness.Lowering.Sim.SessionLiftV4

open Solidity.Roadmap (Event Outcome SessionEnv Fixed Address)
open Solidity.Roadmap.G49Final (Behaviour)
open Solidity.Semantics.IntrinsicSession (spec runOf Bound)
open Solidity.Goals.Shrink.Lowering

/-- The deployment event of a session environment. -/
def deployEvent (e : SessionEnv) (o : Outcome) (a : Option Address) : Event :=
  .deploy e.deployer e.deployValue e.deployArgs o a

/-- What the lowered session may show as the deployment's address. -/
def TargetAddress (F : Fixed) (e : SessionEnv) (a : Option Address) : Prop :=
  a = none ∨ a = some (F.createAddress e.deployer e.deployNonce)

section Run

open Solidity.Semantics.IntrinsicSession (deploy run go go_extends)
open Solidity.ContractWorld (Entry Role)

variable {contracts : List Contract} {main : Nat} {roles : Fin contracts.length → Role}
  {ctor : (k : Fin contracts.length) → Roadmap.Bytes → Option (Prog contracts[k] [] [])}
  {entry : (k : Fin contracts.length) → Roadmap.Bytes → Option (Entry contracts[k] Roadmap.Bytes)}
  {F : Fixed} {wire : Solidity.Semantics.IntrinsicSession.Wire} {r : Bound} {e : SessionEnv}

/-- A completed deployment shows exactly its event, at `F`'s address or none. -/
theorem deploy_events (completes : (deploy main roles ctor F wire r e).stops = false) :
    ∃ o a, TargetAddress F e a ∧ (deploy main roles ctor F wire r e).events = [deployEvent e o a] := by
  revert completes
  unfold deploy
  dsimp only
  repeat' split
  all_goals first
    | (intro; exact ⟨_, _, .inl rfl, rfl⟩)
    | (intro; exact ⟨_, _, .inr rfl, rfl⟩)
    | (intro h; cases h)

/-- **The lowered session starts with its deployment**: from a fresh world its
events are empty or lead with the deployment event at `F`'s address or none. -/
theorem run_events_head :
    (run main roles ctor entry F wire .fresh e r).pfx.events = [] ∨
      ∃ o a rest, TargetAddress F e a ∧
        (run main roles ctor entry F wire .fresh e r).pfx.events = deployEvent e o a :: rest := by
  cases stops : (deploy main roles ctor F wire r e).stops with
  | true => exact .inl (by simp only [run, stops, if_true])
  | false =>
    obtain ⟨o, a, addr, events⟩ := deploy_events stops
    obtain ⟨rest, extends_⟩ := go_extends (entry := entry) (F := F) (wire := wire) (r := r) (e := e) r.horizon
      (deploy main roles ctor F wire r e).events 0 (deploy main roles ctor F wire r e).world
    refine .inr ⟨o, a, rest, addr, ?_⟩
    simp only [run, stops, Bool.false_eq_true, if_false, Solidity.Semantics.IntrinsicSession.Run.after]
    rw [← extends_, events]
    rfl

end Run

/-- The lowered world's events at a bound start with its deployment. -/
theorem lowered_events_head (F : Fixed) (c : Compilation) (e : SessionEnv) (r : Bound) :
    ((spec F).lang.sem (loweredWorld c) e r).events = [] ∨
      ∃ o a rest, TargetAddress F e a ∧
        ((spec F).lang.sem (loweredWorld c) e r).events = deployEvent e o a :: rest :=
  run_events_head

/-- **The forward clause fails at a head mismatch**: at a horizon where the
lowered session is ready, a Source session leading with `ev` is not below a
lowered session that leads with anything else. -/
theorem lift_refused_head (D : Diagram) (F : Fixed) {E : Source.Env} (P : Source.SrcProg E)
    (c : Compilation) (e : SessionEnv) (n : Nat) (allowed : e.Allowed)
    (ready : (Behaviour.ofLang (spec F).lang ((spec F).ofWorld (loweredWorld c))).Ready e
      (transport D n))
    {ev : Event} {rest : List Event}
    (source : ((Source.sourceLangEvents E).sem P e n).events = ev :: rest)
    (other : ∀ rest', ((spec F).lang.sem (loweredWorld c) e (transport D n)).events ≠ ev :: rest') :
    ¬ Lift D F P c := by
  rintro ⟨⟨pc, abs, need⟩, -⟩
  have sourceReady : (sourceBehaviour D F P (loweredWorld c)).Ready (pc.envAbs e) n := by
    rw [abs]
    exact ⟨trivial, ready, trivial⟩
  have le := (pc.need_ok e n allowed sourceReady).2
  rw [abs, need] at le
  have pre : ev :: rest <+: ((spec F).lang.sem (loweredWorld c) e (transport D n)).events := by
    have h := le.1
    exact source ▸ h
  obtain ⟨tail, eq⟩ := pre
  exact other (rest ++ tail) (by rw [← eq]; rfl)

/-- **Refusal at a deployment address `F` does not produce**: for every diagram
and compilation, a Source deployment that succeeds at `P.fixed`'s address, at
a horizon where the lowered session is ready, refutes `Lift`. -/
theorem lift_refused_address (D : Diagram) (F : Fixed) {E : Source.Env} (P : Source.SrcProg E)
    (c : Compilation) (e : SessionEnv) (n : Nat) (allowed : e.Allowed)
    (ready : (Behaviour.ofLang (spec F).lang ((spec F).ofWorld (loweredWorld c))).Ready e
      (transport D n))
    (differ : F.createAddress e.deployer e.deployNonce ≠ P.fixed.createAddress e.deployer e.deployNonce)
    {o : Outcome} {rest : List Event}
    (deploys : ((Source.sourceLangEvents E).sem P e n).events =
      deployEvent e o (some (P.fixed.createAddress e.deployer e.deployNonce)) :: rest) :
    ¬ Lift D F P c := by
  refine lift_refused_head D F P c e n allowed ready deploys fun rest' same => ?_
  rcases lowered_events_head F c e (transport D n) with empty | ⟨o', a, rest'', addr, head⟩
  · rw [empty] at same
    cases same
  · rw [head] at same
    have hd := (List.cons.inj same).1
    simp only [deployEvent, Event.deploy.injEq] at hd
    obtain ⟨-, -, -, -, haddr⟩ := hd
    rcases addr with rfl | rfl
    · cases haddr
    · exact differ (Option.some.inj haddr)

/-- A lowered session that hashes nothing is ready at every bound without
resource failure. -/
theorem ready_of_hashed_nil (F : Fixed) (x : Solidity.Semantics.IntrinsicSession.Start)
    (e : SessionEnv) (r : Bound) (noFail : r.NoFail)
    (none_ : Solidity.Semantics.IntrinsicSession.hashed F x e r = []) :
    (Behaviour.ofLang (spec F).lang ((spec F).ofWorld x)).Ready e r := by
  have slots : Solidity.Semantics.IntrinsicSession.slotHashed F x e r = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun b mem => by
      have := Solidity.Semantics.IntrinsicSession.slotHashed_sub mem
      rw [none_] at this
      cases this
  refine ⟨trivial, ⟨noFail, ?_⟩, ?_⟩
  · show Roadmap.distinctCount (Solidity.Semantics.IntrinsicSession.hashed F x e r) < Roadmap.hashBound
    rw [none_]
    decide
  · show Roadmap.HashPremise F (Solidity.Semantics.IntrinsicSession.hashed F x e r)
      (Solidity.Semantics.IntrinsicSession.slotHashed F x e r)
    rw [none_, slots]
    exact Roadmap.HashPremise.nil F

/-- **`SessionLift diagramV4` leaves only unready compilations**: the
compilation it gives for a fragment program is not ready at any horizon where
the Source deployment succeeds at an address `F` does not produce. -/
theorem sessionLift_unready
    (lift : letI : FreshNames := productionNames; SessionLift diagramV4)
    (F : Fixed) (E : Source.Env) (P : Source.SrcProg E)
    (fragment : letI : FreshNames := productionNames; InFragment P) :
    letI : FreshNames := productionNames
    ∃ c : Compilation, c.Names P ∧ c.Accepted ∧ BodiesBound diagramV4 P c ∧ Lift diagramV4 F P c ∧
      ∀ (e : SessionEnv) (n : Nat) (o : Outcome) (rest : List Event), e.Allowed →
        F.createAddress e.deployer e.deployNonce ≠ P.fixed.createAddress e.deployer e.deployNonce →
        ((Source.sourceLangEvents E).sem P e n).events =
          deployEvent e o (some (P.fixed.createAddress e.deployer e.deployNonce)) :: rest →
        ¬ (Behaviour.ofLang (spec F).lang ((spec F).ofWorld (loweredWorld c))).Ready e
          (transport diagramV4 n) := by
  obtain ⟨c, names, accepted, bound, lifted⟩ := lift F E P fragment
  exact ⟨c, names, accepted, bound, lifted, fun e n _ _ allowed differ deploys ready =>
    lift_refused_address diagramV4 F P c e n allowed ready differ deploys lifted⟩

/-- **What is left of the witness**: at such a horizon the lowered session of
the compilation `SessionLift diagramV4` gives hashes at least `hashBound`
distinct preimages or violates the hash premise on them. -/
theorem sessionLift_hashes
    (lift : letI : FreshNames := productionNames; SessionLift diagramV4)
    (F : Fixed) (E : Source.Env) (P : Source.SrcProg E)
    (fragment : letI : FreshNames := productionNames; InFragment P) :
    letI : FreshNames := productionNames
    ∃ c : Compilation, c.Names P ∧ c.Accepted ∧ BodiesBound diagramV4 P c ∧ Lift diagramV4 F P c ∧
      ∀ (e : SessionEnv) (n : Nat) (o : Outcome) (rest : List Event), e.Allowed →
        F.createAddress e.deployer e.deployNonce ≠ P.fixed.createAddress e.deployer e.deployNonce →
        ((Source.sourceLangEvents E).sem P e n).events =
          deployEvent e o (some (P.fixed.createAddress e.deployer e.deployNonce)) :: rest →
        ¬ (Roadmap.distinctCount
              (Solidity.Semantics.IntrinsicSession.hashed F (loweredWorld c) e (transport diagramV4 n)) <
            Roadmap.hashBound ∧
          Roadmap.HashPremise F
            (Solidity.Semantics.IntrinsicSession.hashed F (loweredWorld c) e (transport diagramV4 n))
            (Solidity.Semantics.IntrinsicSession.slotHashed F (loweredWorld c) e
              (transport diagramV4 n))) := by
  obtain ⟨c, names, accepted, bound, lifted, unready⟩ := sessionLift_unready lift F E P fragment
  exact ⟨c, names, accepted, bound, lifted, fun e n o rest allowed differ deploys ⟨count, premise⟩ =>
    unready e n o rest allowed differ deploys
      ⟨trivial, ⟨⟨rfl, fun _ => rfl⟩, count⟩, premise⟩⟩

end Solidity.Correctness.Lowering.Sim.SessionLiftV4
