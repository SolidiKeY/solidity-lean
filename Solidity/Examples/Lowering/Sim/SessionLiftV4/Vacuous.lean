import Solidity.Correctness.Lowering.Sim.SessionLiftV4.Vacuous
import Solidity.Source.SessionExamples

/-! `lift_of_unguarded` on the `spin` contract of
`Solidity.Source.SessionExamples`: next to `Refusal.lean`, where every ready
compilation is refused once `F`'s deployment address differs, any compilation
whose session breaks the hash premise at every bound is lifted by `diagramV4`. -/
namespace Solidity.Examples.Lowering.Sim.SessionLiftV4

open Solidity.Source Solidity.Source.SessionExamples
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.SessionLiftV4
open Solidity.Goals.Shrink.Lowering

/-- An unguarded compilation is lifted by `diagramV4` on `spin`, at every `F`. -/
example (el : Elaborated) (F : Roadmap.Fixed) (c : Compilation) (u : Unguarded F c) :
    Lift diagramV4 F (progSpin el) c :=
  lift_of_unguarded diagramV4 F (progSpin el) u

/-- Unguarded witnesses give `SessionLift diagramV4` under production names. -/
example (witness : letI : FreshNames := productionNames
      ∀ (F : Roadmap.Fixed) (E : Source.Env) (P : Source.SrcProg E), InFragment P →
        ∃ c : Compilation, c.Names P ∧ c.Accepted ∧ BodiesBound diagramV4 P c ∧ Unguarded F c) :
    letI : FreshNames := productionNames; SessionLift diagramV4 :=
  sessionLift_of_unguarded _ witness

end Solidity.Examples.Lowering.Sim.SessionLiftV4
