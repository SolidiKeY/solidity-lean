import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.V07.P12ContextExtension
import Solidity.Lowering.V07.SignedNegation

/-! Kernel execution controls for the explicit signed256 cast prefix.
These are not public elaborator receipts. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport.Signed256
open Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport

private def C : Contract := { vars := [] }
private def initial (x : Int) (hx : PrimTy.int.inRange x = true) :
    State C [.val .int, .val .uint] :=
  ((State.init C).push (t := .val .uint) ⟨37, by decide⟩).push (t := .val .int) ⟨x, hx⟩

/-- Zero to zero; destination aliases base and both captures survive. -/
example : (signedPrefix 256 (.user "base") (.user "result") .here
    (.simple (.local .here)) (.simple (.lit 0 (by decide)))).run
      (initial (0) (by decide)) =
    .ok ⟨(((initial (0) (by decide)).setLocal .here ⟨1, by decide⟩).push
      (t := .val .uint) ⟨0, by decide⟩).push (t := .val .int) ⟨1, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- Minimum signed value to one; destination aliases base and both captures survive. -/
example : (signedPrefix 256 (.user "base") (.user "result") .here
    (.simple (.local .here)) (.simple (.lit 1 (by decide)))).run
      (initial (-57896044618658097711785492504343953926634992332820282019728792003956564819968) (by decide)) =
    .ok ⟨(((initial (-57896044618658097711785492504343953926634992332820282019728792003956564819968) (by decide)).setLocal .here ⟨-57896044618658097711785492504343953926634992332820282019728792003956564819968, by decide⟩).push
      (t := .val .uint) ⟨57896044618658097711785492504343953926634992332820282019728792003956564819968, by decide⟩).push (t := .val .int) ⟨-57896044618658097711785492504343953926634992332820282019728792003956564819968, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- Maximum signed value to one; destination aliases base and both captures survive. -/
example : (signedPrefix 256 (.user "base") (.user "result") .here
    (.simple (.local .here)) (.simple (.lit 1 (by decide)))).run
      (initial (57896044618658097711785492504343953926634992332820282019728792003956564819967) (by decide)) =
    .ok ⟨(((initial (57896044618658097711785492504343953926634992332820282019728792003956564819967) (by decide)).setLocal .here ⟨57896044618658097711785492504343953926634992332820282019728792003956564819967, by decide⟩).push
      (t := .val .uint) ⟨57896044618658097711785492504343953926634992332820282019728792003956564819967, by decide⟩).push (t := .val .int) ⟨57896044618658097711785492504343953926634992332820282019728792003956564819967, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- Power crosses the signed boundary; destination aliases base and both captures survive. -/
example : (signedPrefix 256 (.user "base") (.user "result") .here
    (.simple (.local .here)) (.simple (.lit 3 (by decide)))).run
      (initial (38685626227668133590597632) (by decide)) =
    .ok ⟨(((initial (38685626227668133590597632) (by decide)).setLocal .here ⟨-57896044618658097711785492504343953926634992332820282019728792003956564819968, by decide⟩).push
      (t := .val .uint) ⟨38685626227668133590597632, by decide⟩).push (t := .val .int) ⟨-57896044618658097711785492504343953926634992332820282019728792003956564819968, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- Negative base with odd exponent; destination aliases base and both captures survive. -/
example : (signedPrefix 256 (.user "base") (.user "result") .here
    (.simple (.local .here)) (.simple (.lit 3 (by decide)))).run
      (initial (-2) (by decide)) =
    .ok ⟨(((initial (-2) (by decide)).setLocal .here ⟨-8, by decide⟩).push
      (t := .val .uint) ⟨115792089237316195423570985008687907853269984665640564039457584007913129639934, by decide⟩).push (t := .val .int) ⟨-8, by decide⟩,
      List.prefix_refl _⟩ := by rfl

private def distinct : State C [.val .int, .val .int, .val .uint] :=
  (initial 2 (by decide)).push (t := .val .int) ⟨99, by decide⟩

/-- Distinct destination/base; the exponent remains the caller's 37,
not the newly captured base word 2. -/
example : (signedPrefix 256 (.user "base") (.user "result") .here
    (.simple (.local (.there .here)))
    (.simple (.local (.there (.there (.there .here)))))).run distinct =
    .ok ⟨((distinct.setLocal .here ⟨137438953472, by decide⟩).push
      (t := .val .uint) ⟨2, by decide⟩).push
      (t := .val .int) ⟨137438953472, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- Failed base evaluation prevents exponent evaluation and writeback. -/
example : (signedPrefix 256 (.user "base") (.user "result") .here
    (.binop .div rfl rfl (.simple (.lit 1 (by decide))) (.simple (.lit 0 (by decide))))
    (.simple (.lit 3 (by decide)))).run (initial 12 (by decide)) = .error .revert := by
  apply signedPrefix_base_error
  rfl

/-- The selected exponent's failure propagates through the full-word cast. -/
example : (signedPrefix 256 (.user "base") (.user "result") .here (.simple (.local .here))
    (.binop .div rfl rfl (.simple (.lit 1 (by decide))) (.simple (.lit 0 (by decide))))).run
      (initial 12 (by decide)) = .error .revert := by
  apply Signed256.exponent_error (word := ⟨12, by decide⟩)
  · rfl
  · rfl

#print axioms Signed256.simulates
#print axioms Signed256.exponent_error
#print axioms Signed256.selected_slots
end Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport.Signed256
