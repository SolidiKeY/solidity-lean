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

/-- The same compilation is never ready, so the address refusal does not apply. -/
example (F : Roadmap.Fixed) (c : Compilation) (u : Unguarded F c) (e : Roadmap.SessionEnv) (n : Nat) :
    ¬ (Roadmap.G49Final.Behaviour.ofLang (Semantics.IntrinsicSession.spec F).lang
      ((Semantics.IntrinsicSession.spec F).ofWorld (loweredWorld c))).Ready e (transport diagramV4 n) :=
  not_ready_of_unguarded u e _

end Solidity.Examples.Lowering.Sim.SessionLiftV4
