import Solidity.Correctness.Lowering.Sim.SessionLiftV4.AddressRefusal

/-! # `Lift` holds vacuously for a compilation that never meets the hash premise

Every clause of `Lift` reads the lowered session's `Guard`, the hash premise
`HashPremise F (hashed …) (slotHashed …)`: `need_ok` through the source's
`Forward` (the target's readiness at the transported bound), `back` through
the target's `Guard`, and `Agrees` through readiness again. So a compilation
whose lowered session breaks the hash premise at every bound is lifted by every
diagram (`lift_of_unguarded`), whatever its code does after the hash.

With `AddressRefusal` this says what `SessionLift D` asks of its witness, for
every `D`, at a program whose Source deployment succeeds at an address `F` does
not produce:

* a witness ready at such a horizon is refused (`lift_refused_address`);
* a witness unguarded at every bound is lifted (`lift_of_unguarded`), and
  `sessionLift_of_unguarded` builds `SessionLift D` from such witnesses plus
  `BodiesBound D`, with no simulation fact about `D`.

Since `F` ranges over all fixed parameters independently of `P.fixed`, the
statement cannot be met by a compilation that simulates `P` and runs within the
hash premise; it is met (if at all) by compilations whose lowered session hashes
an `F.hash` collision. This is a fidelity defect of `SessionLift`, not a
property of `diagramV4`. -/
namespace Solidity.Correctness.Lowering.Sim.SessionLiftV4

open Solidity.Roadmap (SessionEnv Fixed)
open Solidity.Roadmap.G49Final (Behaviour PassCorrect)
open Solidity.Semantics.IntrinsicSession (spec hashed slotHashed)
open Solidity.Goals.Shrink.Lowering

/-- The lowered session of `c` breaks the hash premise at every bound. -/
def Unguarded (F : Fixed) (c : Compilation) : Prop :=
  ∀ e r, ¬ Roadmap.HashPremise F (hashed F (loweredWorld c) e r) (slotHashed F (loweredWorld c) e r)

/-- An unguarded lowered session is never ready. -/
theorem not_ready_of_unguarded {F : Fixed} {c : Compilation} (u : Unguarded F c) (e : SessionEnv)
    (r : Solidity.Semantics.IntrinsicSession.Bound) :
    ¬ (Behaviour.ofLang (spec F).lang ((spec F).ofWorld (loweredWorld c))).Ready e r :=
  fun ready => u e r ready.2.2

/-- **The vacuous refinement**: the session refinement of `Lift` for an
unguarded compilation, with `envAbs` and transport `D.fuel`. -/
noncomputable def passCorrect_of_unguarded (D : Diagram) (F : Fixed) {E : Source.Env}
    (P : Source.SrcProg E) {c : Compilation} (u : Unguarded F c) :
    PassCorrect (sourceBehaviour D F P (loweredWorld c)) (targetBehaviour F (loweredWorld c)) where
  envAbs := envAbs
  envSound := envAbs_sound (E := E) F
  envOnto := envAbs_onto (E := E) F
  need := fun _ n => transport D n
  need_ok := fun e n _ ready => absurd ready.2.1 (not_ready_of_unguarded u e (transport D n))
  back := fun e r _ _ guard => absurd guard (u e r)

/-- **An unguarded compilation is lifted by every diagram.** -/
theorem lift_of_unguarded (D : Diagram) (F : Fixed) {E : Source.Env} (P : Source.SrcProg E)
    {c : Compilation} (u : Unguarded F c) : Lift D F P c :=
  ⟨⟨passCorrect_of_unguarded D F P u, rfl, fun _ _ => rfl⟩,
    fun e n _ _ _ _ _ ready => absurd ready (not_ready_of_unguarded u e (transport D n))⟩

/-- **`SessionLift` from unguarded witnesses**: for every diagram, compilations
that name the program, are accepted, are bound by `D` and break the hash premise
at every bound give `SessionLift D`. No simulation fact about `D` is read. -/
theorem sessionLift_of_unguarded (D : Diagram)
    (witness : ∀ (F : Fixed) (E : Source.Env) (P : Source.SrcProg E), InFragment P →
      ∃ c : Compilation, c.Names P ∧ c.Accepted ∧ BodiesBound D P c ∧ Unguarded F c) :
    SessionLift D := fun F E P fragment => by
  obtain ⟨c, names, accepted, bound, u⟩ := witness F E P fragment
  exact ⟨c, names, accepted, bound, lift_of_unguarded D F P u⟩

/-- The two halves at `diagramV4` under production names: a witness of
`SessionLift diagramV4` ready at a horizon where the Source deployment succeeds
at an address `F` does not produce cannot exist, while unguarded witnesses
suffice. -/
theorem sessionLift_diagramV4_of_unguarded
    (witness : letI : FreshNames := productionNames
      ∀ (F : Fixed) (E : Source.Env) (P : Source.SrcProg E), InFragment P →
        ∃ c : Compilation, c.Names P ∧ c.Accepted ∧ BodiesBound diagramV4 P c ∧ Unguarded F c) :
    letI : FreshNames := productionNames
    SessionLift diagramV4 :=
  letI : FreshNames := productionNames
  sessionLift_of_unguarded diagramV4 witness

end Solidity.Correctness.Lowering.Sim.SessionLiftV4
