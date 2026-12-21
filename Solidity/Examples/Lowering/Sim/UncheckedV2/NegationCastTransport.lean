import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Lowering.V07.SignedNegation
import Solidity.Lowering.V07.UnsignedAddition
import Solidity.Correctness.Lowering.Total.Decode.Casts
import Solidity.Semantics.RunFuel

/-! Kernel controls for the helper's explicit two-capture sequence. These are
not public elaboration receipts or a producer/Source simulation certificate. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.NegationCastTransport
open Solidity.Lowering.V07
open Solidity.Correctness.Lowering.Sim.UncheckedV2.NegationCastTransport
private def C : Contract := { vars := [] }
private def Γ : Ctx := [.val .int, .val .bool, .val .int]
private def start (x : Int) (hx : PrimTy.int.inRange x = true) : State C Γ :=
  (((State.init C).push (t := .val .int) ⟨7, by decide⟩).push
    (t := .val .bool) true).push (t := .val .int) ⟨x, hx⟩

/-- `z = int8(0 -% uint(a))` preserves a distinct operand and the boolean local. -/
theorem ordinary (fuel : Nat) :
    (program 8 (.there (.there .here)) (.simple (.local .here))).runF fuel
      (start 42 (by decide)) =
    .ok (⟨(start 42 (by decide)).setLocal (.there (.there .here)) ⟨-42, by decide⟩,
      List.prefix_refl _⟩ : Out C [] Γ) := by
  have result := wrapped_run (start 42 (by decide)) 8 (by decide)
    (.there (.there .here)) (.simple (.local .here)) 42 (by decide) rfl fuel
  have value : (SignedWidthCasts.ty 8 (by decide)).wrap (-42) = -42 := by decide +kernel
  simpa only [value] using result

/-- `z = -a` at int8's minimum wraps back to the minimum. -/
theorem minimum (fuel : Nat) :
    (program 8 (.there (.there .here)) (.simple (.local .here))).runF fuel
      (start (-128) (by decide)) =
    .ok (⟨(start (-128) (by decide)).setLocal (.there (.there .here)) ⟨-128, by decide⟩,
      List.prefix_refl _⟩ : Out C [] Γ) := by
  have result := wrapped_run (start (-128) (by decide)) 8 (by decide)
    (.there (.there .here)) (.simple (.local .here)) (-128) (by decide) rfl fuel
  have value : (SignedWidthCasts.ty 8 (by decide)).wrap (-(-128)) = -128 := by decide +kernel
  simpa only [value] using result

/-- `a = -a` reads the operand before the aliased destination write. -/
theorem alias_ordinary (fuel : Nat) :
    (program 8 .here (.simple (.local .here))).runF fuel (start 42 (by decide)) =
    .ok (⟨(start 42 (by decide)).setLocal .here ⟨-42, by decide⟩,
      List.prefix_refl _⟩ : Out C [] Γ) := by
  have result := wrapped_run (start 42 (by decide)) 8 (by decide)
    .here (.simple (.local .here)) 42 (by decide) rfl fuel
  have value : (SignedWidthCasts.ty 8 (by decide)).wrap (-42) = -42 := by decide +kernel
  simpa only [value] using result

/-- `a = -a` at int8's minimum combines wraparound and the same-slot alias. -/
theorem alias_minimum (fuel : Nat) :
    (program 8 .here (.simple (.local .here))).runF fuel (start (-128) (by decide)) =
    .ok (⟨(start (-128) (by decide)).setLocal .here ⟨-128, by decide⟩,
      List.prefix_refl _⟩ : Out C [] Γ) := by
  have result := wrapped_run (start (-128) (by decide)) 8 (by decide)
    .here (.simple (.local .here)) (-128) (by decide) rfl fuel
  have value : (SignedWidthCasts.ty 8 (by decide)).wrap (-(-128)) = -128 := by decide +kernel
  simpa only [value] using result

/-- `a = -a` also wraps at int256's minimum, where signedAt uses a direct cast. -/
theorem word_minimum (fuel : Nat) :
    (program 256 .here (.simple (.local .here))).runF fuel
      (start (-57896044618658097711785492504343953926634992332820282019728792003956564819968) (by decide)) =
    .ok (⟨(start (-57896044618658097711785492504343953926634992332820282019728792003956564819968) (by decide)).setLocal .here ⟨-57896044618658097711785492504343953926634992332820282019728792003956564819968, by decide⟩,
      List.prefix_refl _⟩ : Out C [] Γ) := by
  have result := wrapped_run (start (-57896044618658097711785492504343953926634992332820282019728792003956564819968) (by decide)) 256 (by decide)
    .here (.simple (.local .here)) (-57896044618658097711785492504343953926634992332820282019728792003956564819968) (by decide) rfl fuel
  have value : (SignedWidthCasts.ty 256 (by decide)).wrap (-(-57896044618658097711785492504343953926634992332820282019728792003956564819968)) = -57896044618658097711785492504343953926634992332820282019728792003956564819968 := by decide +kernel
  simpa only [value] using result

#print axioms ordinary
#print axioms minimum
#print axioms alias_ordinary
#print axioms alias_minimum
#print axioms word_minimum
end Solidity.Examples.Lowering.Sim.UncheckedV2.NegationCastTransport
