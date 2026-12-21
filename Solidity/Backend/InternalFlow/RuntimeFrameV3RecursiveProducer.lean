import Solidity.Backend.InternalFlow.RuntimeFrameSaved

/-! Runtime descent prefixes on the existing target loop and frame-word code.
This is a partial foundation for the recursive producer, not an inhabitant of
InterfaceV3.PendingRecursiveReturns. The horizon is not an admission cutoff:
every natural horizon has the theorem under its actual finite frame/no-wrap
bounds. Source recursive return, unwind and divergence agreement remain open. -/
namespace Solidity.Backend.InternalFlow.RuntimeFrame.RecursiveProducer
open Evm Evm.Memory

/-- The same condition and body instructions are used at every horizon. -/
def condition : List Instr := [.push (.val (wmod 1))]
def descentCode (source pointer : Nat) : List Instr :=
 [.loop condition (saveCode source pointer)]

theorem condition_run (m : Machine) :
 run condition m = .ok (m.push (.val (wmod 1))) 0 := rfl


end Solidity.Backend.InternalFlow.RuntimeFrame.RecursiveProducer
