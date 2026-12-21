import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.V07.P12ContextExtension
import Solidity.Lowering.V07.SignedNegation

/-! Kernel execution controls, not public elaborator receipts. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport.Unsigned
open Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport.Unsigned
open Solidity.Correctness.Lowering.Sim.UncheckedV2
open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic

private def C : Contract := { vars := [] }
private def initial (x : Int) (hx : PrimTy.uint.inRange x = true) : State C [.val .uint] :=
  (State.init C).push (t := .val .uint) ⟨x, hx⟩

/-- `unchecked { a = a ** 2; }` at uint8, retaining the destination/base alias. -/
theorem wrap8 : (program 8 .here (.simple (.local .here))
    (.simple (.lit 2 (by decide)))).run (initial 20 (by decide)) =
    .ok ⟨(initial 20 (by decide)).setLocal .here ⟨144, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- `unchecked { a = a ** 0; }` at uint8, retaining the destination/base alias. -/
theorem zero8 : (program 8 .here (.simple (.local .here))
    (.simple (.lit 0 (by decide)))).run (initial 0 (by decide)) =
    .ok ⟨(initial 0 (by decide)).setLocal .here ⟨1, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- `unchecked { a = a ** 2; }` at uint248, retaining the destination/base alias. -/
theorem wrap248 : (program 248 .here (.simple (.local .here))
    (.simple (.lit 2 (by decide)))).run (initial 452312848583266388373324160190187140051835877600158453279131187530910662655 (by decide)) =
    .ok ⟨(initial 452312848583266388373324160190187140051835877600158453279131187530910662655 (by decide)).setLocal .here ⟨1, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- `unchecked { a = a ** 2; }` at uint256, retaining the destination/base alias. -/
theorem wrap256 : (program 256 .here (.simple (.local .here))
    (.simple (.lit 2 (by decide)))).run (initial 115792089237316195423570985008687907853269984665640564039457584007913129639935 (by decide)) =
    .ok ⟨(initial 115792089237316195423570985008687907853269984665640564039457584007913129639935 (by decide)).setLocal .here ⟨1, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- All three names may alias: the exponent is read before the destination write. -/
example : (program 8 .here (.simple (.local .here)) (.simple (.local .here))).run
    (initial 3 (by decide)) =
    .ok ⟨(initial 3 (by decide)).setLocal .here ⟨27, by decide⟩, List.prefix_refl _⟩ := by rfl

private def fail : Val C [.val .uint] .uint :=
  .binop .div rfl rfl (.simple (.lit 1 (by decide))) (.simple (.lit 0 (by decide)))

/-- A failing base stops even when the exponent would also fail. -/
example : (program 8 .here fail fail).run (initial 20 (by decide)) = .error .revert := by
  apply base_error
  rfl

/-- Exponent failure survives full-width readback without a write. -/
example : (program 256 .here (.simple (.local .here)) fail).run
    (initial 20 (by decide)) = .error .revert := by
  apply exponent_error (v := ⟨20, by decide⟩)
  · rfl
  · rfl

/-- Narrow readback propagates exponent failure too. -/
example : (program 8 .here (.simple (.local .here)) fail).run
    (initial 20 (by decide)) = .error .revert := by
  apply exponent_error (v := ⟨20, by decide⟩)
  · rfl
  · rfl

/-- `a = (i = a) ** i`: write/exponent alias distinguishes the two orders. -/
theorem ordered_alias (pipeline : Roadmap.Pipeline) :
    let s := ((State.init C).push (t := .val .uint) ⟨2, by decide⟩).push
      (t := .val .uint) ⟨3, by decide⟩
    let code : Prog C [.val .uint, .val .uint] [.val .uint, .val .uint] :=
      .cons (Solidity.Lowering.G17.storePrimitiveOperand (.there .here)
        (EffectPower.operand (UnsignedNarrowing.ty 8 (by decide)) pipeline
          .here (.there .here) .here)) .nil
    code.run s = .ok ⟨(s.setLocal .here ⟨2, by decide⟩).setLocal (.there .here)
      ⟨if pipeline = .legacy then 8 else 4, by cases pipeline <;> decide⟩,
      List.prefix_refl _⟩ := by
  cases pipeline <;> rfl

/-- `uint8 a = 1; uint256 b = type(uint256).max; a = a ** b;`
The exported transport admits the largest unsigned exponent independently of
base width, retaining the destination/base alias and the untouched exponent. -/
theorem max_exponent256 {E : Source.Env} (G : Source.Glob E)
    (F : Source.Fr) (st : Source.St E) :
    let y := 115792089237316195423570985008687907853269984665640564039457584007913129639935
    let s := (initial y (by decide)).push (t := .val .uint) ⟨1, by decide⟩
    (program 8 .here (.simple (.local .here))
      (.simple (.local (.there .here)))).run s =
      .ok ⟨s.setLocal .here ⟨1, by decide⟩, List.prefix_refl _⟩ := by
  dsimp only
  have run := power_run G F st
    ((initial 115792089237316195423570985008687907853269984665640564039457584007913129639935
      (by decide)).push (t := .val .uint) ⟨1, by decide⟩)
    8 (by decide) 256 (by decide) .here .here (.there .here) 1
    115792089237316195423570985008687907853269984665640564039457584007913129639935
    (by decide) (by decide) rfl rfl
  simpa only [Int.one_pow] using run

/-- `uint256 a = 1; uint8 b = type(uint8).max; a = a ** b;`
The reverse width boundary also keeps the exponent local unchanged. -/
theorem max_exponent8 {E : Source.Env} (G : Source.Glob E)
    (F : Source.Fr) (st : Source.St E) :
    let s := (initial 255 (by decide)).push (t := .val .uint) ⟨1, by decide⟩
    (program 256 .here (.simple (.local .here))
      (.simple (.local (.there .here)))).run s =
      .ok ⟨s.setLocal .here ⟨1, by decide⟩, List.prefix_refl _⟩ := by
  dsimp only
  have run := power_run G F st
    ((initial 255 (by decide)).push (t := .val .uint) ⟨1, by decide⟩)
    256 (by decide) 8 (by decide) .here .here (.there .here) 1 255
    (by decide) (by decide) rfl rfl
  simpa only [Int.one_pow] using run

#print axioms power_run
#print axioms simulates
#print axioms effect_simulates
end Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport.Unsigned
