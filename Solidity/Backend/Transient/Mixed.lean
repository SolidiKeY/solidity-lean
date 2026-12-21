import Solidity.Backend.Transient.WordControls

/-! Actual ordinary target writes between transient writes. This is an existing
Evm.exec regression; Source memory/layout and G42 call composition remain open. -/
namespace Solidity.Backend.Transient.Mixed
open Solidity.Backend.Transient

def code : List Evm.Instr :=
  [.push (.val ⟨0x5566,by decide⟩),.push (.slot (.root 7)),.sstore,
   .push (.val ⟨0xa1ff,by decide⟩),.mstore 3]
def afterMachine (m : Evm.Machine) : Evm.Machine :=
  { m with
    store := Evm.WordStore.write m.store (.root 7) 0x5566
    mem := Evm.upd m.mem 3 (.val ⟨0xa1ff,by decide⟩) }


def execute (s : State) : Option State :=
  resumeOrdinary s (ordinary code s)

theorem execute_exact (s : State) :
    execute s=some ⟨afterMachine s.machine,s.bank,s.journal⟩ := rfl



end Solidity.Backend.Transient.Mixed
