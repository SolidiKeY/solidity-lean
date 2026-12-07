import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.PowerCaptureTransport

/-! Kernel controls for the concrete cast prefix. These are execution controls,
not receipts for the public producer or closure of the parent simulation goal. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport
open Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport

private def C : Contract := { vars := [] }
private def initial (x : Int) (hx : PrimTy.int.inRange x = true) : State C [.val .int] :=
  (State.init C).push (t := .val .int) ⟨x, hx⟩

/-- `unchecked { a = a ** 3; }`: both captures survive a destination/base alias. -/
example : (signedPrefix 8 (.user "base") (.user "result") .here
    (.simple (.local .here)) (.simple (.lit 3 (by decide)))).run
      (initial (-2) (by decide)) =
    .ok ⟨(((initial (-2) (by decide)).setLocal .here ⟨-8, by decide⟩).push
      (t := .val .uint) ⟨115792089237316195423570985008687907853269984665640564039457584007913129639934, by decide⟩).push (t := .val .int) ⟨-8, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- `unchecked { a = a ** 2; }`: narrow signed overflow reads back negatively. -/
example : (signedPrefix 8 (.user "base") (.user "result") .here
    (.simple (.local .here)) (.simple (.lit 2 (by decide)))).run
      (initial 12 (by decide)) =
    .ok ⟨(((initial 12 (by decide)).setLocal .here ⟨-112, by decide⟩).push
      (t := .val .uint) ⟨12, by decide⟩).push (t := .val .int) ⟨-112, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- `unchecked { a = a ** 3; }` at signed256 bypasses narrow readback. -/
example : (signedPrefix 256 (.user "base") (.user "result") .here
    (.simple (.local .here)) (.simple (.lit 3 (by decide)))).run
      (initial (-2) (by decide)) =
    .ok ⟨(((initial (-2) (by decide)).setLocal .here ⟨-8, by decide⟩).push
      (t := .val .uint) ⟨115792089237316195423570985008687907853269984665640564039457584007913129639934, by decide⟩).push (t := .val .int) ⟨-8, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- `unchecked { a = a ** 0; }` captures the original zero before writing one. -/
example : (signedPrefix 8 (.user "base") (.user "result") .here
    (.simple (.local .here)) (.simple (.lit 0 (by decide)))).run
      (initial 0 (by decide)) =
    .ok ⟨(((initial 0 (by decide)).setLocal .here ⟨1, by decide⟩).push
      (t := .val .uint) ⟨0, by decide⟩).push (t := .val .int) ⟨1, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- A failing signed base stops the prefix before capture or assignment. -/
example : (signedPrefix 8 (.user "base") (.user "result") .here
    (.binop .div rfl rfl (.simple (.lit 1 (by decide))) (.simple (.lit 0 (by decide))))
    (.simple (.lit 3 (by decide)))).run (initial 12 (by decide)) = .error .revert := by
  apply signedPrefix_base_error
  rfl

/-- A failing exponent propagates exactly after the successful base capture. -/
example : (signedPrefix 8 (.user "base") (.user "result") .here (.simple (.local .here))
    (.binop .div rfl rfl (.simple (.lit 1 (by decide))) (.simple (.lit 0 (by decide))))).run
      (initial 12 (by decide)) = .error .revert := by
  apply signedPrefix_result_error (word := ⟨12, by decide⟩)
  · rfl
  · rfl

/-- The common unsigned route wraps uint8 power and retains a base/destination alias. -/
example : (captureProgram (C := C) ⟨false, 8, by decide⟩ (.user "base") (.user "result")
    .here .here (.there .here)).run
      (((State.init C).push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint) ⟨20, by decide⟩) =
    .ok ⟨(((State.init C).push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint) ⟨144, by decide⟩),
      List.prefix_refl _⟩ := by rfl

#print axioms simulates
#print axioms captures_fresh
#print axioms shifted_wrap
#print axioms signedReadback_run
#print axioms signedPrefix_run
end Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport
