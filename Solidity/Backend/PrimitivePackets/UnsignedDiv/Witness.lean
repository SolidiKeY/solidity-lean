import Solidity.Backend.PrimitivePackets.UnsignedDiv.Composition

/-! An inhabited initial representation for arbitrary unsigned operand locals
and arbitrary saved physical stack. This is an auxiliary machine constructor,
not a deployment, source-layout or native fixture claim. -/
namespace Solidity.Backend.PrimitivePackets.UnsignedDiv

open Evm Evm.Memory


def localWord (v : Uint) : Fin W := ⟨v.val.toNat, by
  have h : 0 ≤ v.val ∧ v.val < ((2 ^ 256 : Nat) : Int) := Scalar.uint_range v
  change v.val.toNat < 2 ^ 256
  omega⟩






end Solidity.Backend.PrimitivePackets.UnsignedDiv
