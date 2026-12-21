import Solidity.Backend.Passes.LoopScopeApplication

/-! Complete loop/source observations and exact finite target witnesses below
use only existing intrinsic states and EVM loop iteration semantics. -/
namespace Solidity.Backend.Passes.LoopScopeObservations
open Evm Evm.Memory Evm.Compiler
open MemoryCallControls (C A initial base machine)
open LoopScopeControls







def fullCursor (m : Machine) : Machine := {m with mem := upd m.mem 0 (.val wMax)}


end Solidity.Backend.Passes.LoopScopeObservations
