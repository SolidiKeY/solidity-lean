import Solidity.Backend.Passes.MappedSequence

/-! Equality transport of an existing memory certificate's input fragment.
All predicates and code are retained; this introduces no new compiler/IR. -/
namespace Solidity.Backend.Passes
open Evm Evm.Compiler
variable {C : Contract} {b L frame : Nat} {Γ Δ : Ctx}
  {F G : Frag Γ} {P : Prog C Γ Δ}

def memory_reindex (h : F = G) (out : Memory.CompiledProg b G P) :
    Memory.CompiledProg b F P := h.symm ▸ out








end Solidity.Backend.Passes
