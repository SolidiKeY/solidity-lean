import Solidity.Backend.Passes.MemoryCallScopeControls
import Solidity.Backend.Passes.MemoryCallObservations

namespace Solidity.Backend.Passes.MemoryCallScopeBoundary.Observations
open Evm Evm.Memory MemoryCallControls
open MemoryCallScopeBoundary.Controls





private def targetWords (out : Evm.Out) (addresses : List Nat) : Option (List Nat) := do
  match out with
  | .ok m _ => (m.stack ++ addresses.map m.mem).mapM fun w => match w with
    | .val v => some v.val
    | .slot _ => none
  | _ => none

abbrev addresses := MemoryCallObservations.addresses
def code : List Instr := allocation.code ++ (scopeProducer.code ++ Controls.right.code)


theorem final_target_vector : targetWords (run code {machine with stack := [w[77],w[88]]}) addresses =
    some [77,88,264,99,256,42,256,259,259,259,1,8,0,2,33,34,1,44] := by
  decide +kernel




theorem corrupted_tail_refused : targetWords (run code {machine with stack := [w[77],w[88]]}) addresses ≠
    some [78,88,264,99,256,42,256,259,259,259,1,8,0,2,33,34,1,44] := by
  rw [final_target_vector]
  decide


end Solidity.Backend.Passes.MemoryCallScopeBoundary.Observations
