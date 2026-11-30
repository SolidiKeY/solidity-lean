import Solidity.Backend.Assembler
import Solidity.Evm.Compiler

/-! Static producer interface approved by H3034/H3035. The artifact is total;
no source state, runtime outcome or correctness certificate is an emission input.
A concrete producer and its assembly/correctness proofs remain separate obligations. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- Static typed provenance is retained without changing the compiler domain.
This function type alone does not establish an assembly equation or agreement. -/
abbrev Producer :=
  ∀ {C : Contract} {Γ Δ : Ctx} (b L frame height : Nat)
    (F : Evm.Frag Γ) (P : Solidity.Prog C Γ Δ),
    Evm.Compiler.Compilation b F P → Assembled Empty

/-- The produced bytes are exactly the encoding of the returned artifact. -/
def producedBytes (emit : Producer) {C : Contract} {Γ Δ : Ctx}
    (b L frame height : Nat) (F : Evm.Frag Γ) (P : Solidity.Prog C Γ Δ)
    (r : Evm.Compiler.Compilation b F P) : List UInt8 :=
  encode (emit b L frame height F P r).code

theorem producedBytes_eq (emit : Producer) {C : Contract} {Γ Δ : Ctx}
    (b L frame height : Nat) (F : Evm.Frag Γ) (P : Solidity.Prog C Γ Δ)
    (r : Evm.Compiler.Compilation b F P) :
    producedBytes emit b L frame height F P r =
      encode (emit b L frame height F P r).code := rfl

#print axioms producedBytes_eq

end Solidity.Backend.Passes.Bytes.FullMachine.V2
