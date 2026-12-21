import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.V07.P12ContextExtension
import Solidity.Lowering.V07.SignedNegation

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

/-! Joint-composition controls: the complete outcome `captureOut`, the common
program at failing operands, and the signed256 child's program and state. -/

private def pair (p : PrimTy) (x : p.Denote) (y : PrimTy.uint.Denote) :
    State C [.val p, .val .uint] :=
  ((State.init C).push (t := .val .uint) y).push (t := .val p) x
private def zeroDivision {Γ : Ctx} : Val C Γ .uint :=
  .binop .div rfl rfl (.simple (.lit 1 (by decide))) (.simple (.lit 0 (by decide)))

/-- `unchecked { a = a ** b; }` at uint8: `20 ** 2` wraps to 144 in place. -/
example : (captureProgram ⟨false, 8, by decide⟩ (.user "base") (.user "result")
    .here .here (.there .here)).run (pair .uint ⟨20, by decide⟩ ⟨2, by decide⟩) =
    .ok (captureOut ⟨false, 8, by decide⟩ (pair .uint ⟨20, by decide⟩ ⟨2, by decide⟩) .here 20 2) := by
  rfl

/-- The same alias at int8: `12 ** 2` reads back as -112 behind both captures. -/
example : (captureProgram ⟨true, 8, by decide⟩ (.user "base") (.user "result")
    .here .here (.there .here)).run (pair .int ⟨12, by decide⟩ ⟨2, by decide⟩) =
    .ok (captureOut ⟨true, 8, by decide⟩ (pair .int ⟨12, by decide⟩ ⟨2, by decide⟩) .here 12 2) := by
  rfl

/-- At int256 the captured word is the two's-complement base, the result -8. -/
example : (captureProgram ⟨true, 256, by decide⟩ (.user "base") (.user "result")
    .here .here (.there .here)).run (pair .int ⟨-2, by decide⟩ ⟨3, by decide⟩) =
    .ok (captureOut ⟨true, 256, by decide⟩ (pair .int ⟨-2, by decide⟩ ⟨3, by decide⟩) .here (-2) 3) := by
  rfl

/-- The signed outcome keeps result, captured word and written destination. -/
example : let post := (captureOut ⟨true, 8, by decide⟩
      (pair .int ⟨12, by decide⟩ ⟨2, by decide⟩) .here 12 2).st
    TEnv.get .here post.env = ⟨-112, by decide⟩ ∧
    TEnv.get (.there .here) post.env = ⟨12, by decide⟩ ∧
    TEnv.get (.there (.there .here)) post.env = ⟨-112, by decide⟩ ∧
    TEnv.get (.there (.there (.there .here))) post.env = ⟨2, by decide⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `unchecked { b = a ** b; }` at uint8: the destination aliases the exponent,
not the base; the base keeps 20 and the exponent slot receives 144. -/
example : let post := (captureOut ⟨false, 8, by decide⟩
      (pair .uint ⟨20, by decide⟩ ⟨2, by decide⟩) (.there .here) 20 2).st
    (captureProgram ⟨false, 8, by decide⟩ (.user "base") (.user "result")
      (.there .here) .here (.there .here)).run (pair .uint ⟨20, by decide⟩ ⟨2, by decide⟩) =
      .ok ⟨post, List.prefix_refl _⟩ ∧
    TEnv.get .here post.env = ⟨20, by decide⟩ ∧
    TEnv.get (.there .here) post.env = ⟨144, by decide⟩ := by
  exact ⟨rfl, rfl, rfl⟩

/-- The int256 outcome pins -8 and the two's-complement captured word. -/
example : let post := (captureOut ⟨true, 256, by decide⟩
      (pair .int ⟨-2, by decide⟩ ⟨3, by decide⟩) .here (-2) 3).st
    TEnv.get .here post.env = ⟨-8, by decide⟩ ∧
    TEnv.get (.there .here) post.env = ⟨115792089237316195423570985008687907853269984665640564039457584007913129639934, by decide⟩ ∧
    TEnv.get (.there (.there .here)) post.env = ⟨-8, by decide⟩ := by
  exact ⟨rfl, rfl, rfl⟩

/-- A failing unsigned base halts the common program exactly. -/
example : (captureCode ⟨false, 8, by decide⟩ (.user "base") (.user "result") .here
    zeroDivision (.simple (.local (.there .here)))).run
      (pair .uint ⟨20, by decide⟩ ⟨2, by decide⟩) = .error .revert := by
  apply captureCode_base_error
  rfl

/-- A failing signed base halts before either capture. -/
example : (captureCode ⟨true, 8, by decide⟩ (.user "base") (.user "result") .here
    (.unop .toInt rfl rfl zeroDivision) (.simple (.local (.there (.there .here))))).run
      (pair .int ⟨12, by decide⟩ ⟨2, by decide⟩) = .error .revert := by
  apply captureCode_base_error
  rfl

/-- A failing unsigned exponent halts after the base read, before the write. -/
example : (captureCode ⟨false, 8, by decide⟩ (.user "base") (.user "result") .here
    (.simple (.local .here)) zeroDivision).run
      (pair .uint ⟨20, by decide⟩ ⟨2, by decide⟩) = .error .revert := by
  apply captureCode_exponent_error (word := ⟨20, by decide⟩) <;> rfl

/-- A failing signed exponent halts behind the base capture at both readbacks. -/
example (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256) :
    (captureCode ⟨true, width, valid⟩ (.user "base") (.user "result") .here
      (.simple (.local .here)) zeroDivision).run
        (pair .int ⟨12, by decide⟩ ⟨2, by decide⟩) = .error .revert := by
  apply captureCode_exponent_error (word := ⟨12, by decide⟩) <;> rfl

/-- The common program at int256 is the prefix the signed256 child states its
transport for, and `captureOut` is the complete state that child returns. -/
example {Γ : Ctx} (out input : Idx Γ (.val .int)) (exponent : Idx Γ (.val .uint)) :
    captureProgram (C := C) ⟨true, 256, by decide⟩ (.user "base") (.user "result")
      out input exponent =
    signedPrefix 256 (.user "base") (.user "result") out (.simple (.local input))
      (.simple (.local (.there exponent))) := rfl

open Solidity.Lowering.V07 Solidity.Lowering.G16.Arithmetic in
example {Γ : Ctx} (s : State C Γ) (out : Idx Γ (.val .int)) (x : Int) (n : Nat) :
    let t := WordCasts.signed
    let value : PrimTy.int.Denote := integerValue t (t.wrap (x^n)) (t.wrap_mem _)
    captureOut ⟨true, 256, by decide⟩ s out x n =
      ⟨((s.setLocal out value).push (t := .val .uint)
        (integerValue .u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x))).push
        (t := .val .int) value, List.prefix_refl _⟩ := rfl

/-- The child's exponent halt and the common law give the same halt. -/
example : (signedPrefix 256 (.user "base") (.user "result") .here (.simple (.local .here))
    zeroDivision).run (pair .int ⟨12, by decide⟩ ⟨2, by decide⟩) =
    (captureCode ⟨true, 256, by decide⟩ (.user "base") (.user "result") .here
      (.simple (.local .here)) zeroDivision).run (pair .int ⟨12, by decide⟩ ⟨2, by decide⟩) := by
  rw [Signed256.exponent_error (word := ⟨12, by decide⟩) (e := .revert) _ _ _ _ _ _ rfl rfl,
    captureCode_exponent_error (word := ⟨12, by decide⟩) (e := .revert) _ _ _ _ _ _ _ rfl rfl]

#print axioms transport
#print axioms captureProgram_code
#print axioms captureCode_base_error
#print axioms captureCode_exponent_error
#print axioms captureCode_capture_error
#print axioms signedReadback_error
end Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport
