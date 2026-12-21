import Solidity.Lowering.P8.FailureProjection
import Solidity.Lowering.P8.ResourceContractLaw1
import Solidity.Source.Session

/-! The actual published Source execution used as the reference anchor.
No alternate evaluator, claimed SourceSpec, independent reference relation,
source origins or realization inhabitant is introduced. The current machine
has a bare horizon: attaching unused FailurePoints would not implement them. -/
namespace Solidity.Lowering.P8.SpecExecution
open Solidity.Roadmap

/-- Execute the actual environment-indexed Source program/session machine. -/
def run (program : P8a.SourceProgram) (environment : SessionEnv) (horizon : Nat) :
    Prefix Event Outcome :=
  Source.sessionAtEvents program.2 environment horizon

/-- SourceLangEvents uses exactly this actual program/environment/horizon.
It holds definitionally (`sourceLangEvents.sem` is `sessionAtEvents`). -/
def MachineAgreement : Prop :=
  ∀ (program : P8a.SourceProgram) (environment : SessionEnv) (horizon : Nat),
    run program environment horizon =
      (Source.sourceLangEvents program.1).sem program.2 environment horizon


/-- Definitional agreement with the actual published Source session. -/
theorem machineAgreement : MachineAgreement := by
  intro program environment horizon
  rfl

/-- info: 'Solidity.Lowering.P8.SpecExecution.machineAgreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms machineAgreement


end Solidity.Lowering.P8.SpecExecution
