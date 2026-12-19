import Solidity.Correctness.Lowering.Sim.SessionLiftV4.HashFree
import Solidity.Source.SessionExamples

/-! `SessionLiftV4` on `spin` (`Source.SessionExamples`): its Source deployment
succeeds at its own address (`#guard`, compiled code), the refusals' premise. -/
namespace Solidity.Examples.Lowering.Sim.SessionLiftV4

open Solidity.Source Solidity.Source.SessionExamples
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.SessionLiftV4
open Solidity.Goals.Shrink.Lowering
open Solidity.Roadmap (SessionEnv Event)

/-- `envSpin` without requests: the session ends after the deployment. -/
def envIdle : SessionEnv := { envSpin with requests := fun _ _ => none }

/-- Whether the Source session at horizon `n` leads with a successful
deployment at the program's own address. -/
def deploysAtOwn (env : SessionEnv) (n : Nat) : Option Bool :=
  elabSpin.map fun el =>
    match (sessionAtEvents (progSpin el) env n).events with
    | .deploy d v a (.success _) (some at_) :: _ =>
      d == env.deployer && v == env.deployValue && a == env.deployArgs &&
        at_ == (progSpin el).fixed.createAddress env.deployer env.deployNonce
    | _ => false

#guard deploysAtOwn envIdle 30 == some true
#guard deploysAtOwn envSpin 30 == some true

/-- Any name-matching compilation puts `spin` in the fragment through its
silent compilation, so `SessionLift` reaches `spin`. -/
example [FreshNames] (el : Elaborated) (c : Compilation) (names : c.Names (progSpin el)) :
    InFragment (progSpin el) :=
  ⟨silent c.C, silent_names names, silent_accepted c.C⟩

/-- `sessionLift_unready` applies to `spin`. -/
example (lift : letI : FreshNames := productionNames; SessionLift diagramV4)
    (el : Elaborated) (F : Roadmap.Fixed)
    (fragment : letI : FreshNames := productionNames; InFragment (progSpin el)) :
    letI : FreshNames := productionNames
    ∃ c : Compilation, Lift diagramV4 F (progSpin el) c := by
  obtain ⟨c, -, -, -, lifted, -⟩ := sessionLift_unready lift F _ (progSpin el) fragment
  exact ⟨c, lifted⟩

end Solidity.Examples.Lowering.Sim.SessionLiftV4
