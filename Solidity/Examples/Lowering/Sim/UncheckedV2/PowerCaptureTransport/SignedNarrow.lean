import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.V07.P12ContextExtension
import Solidity.Lowering.V07.SignedNegation

/-! Kernel controls for the narrow cast prefix. These exercise intrinsic
execution; public producer selection and the parent diagram remain separate. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport.SignedNarrow
open Solidity.Correctness.Lowering.Sim.UncheckedV2.PowerCaptureTransport

private def C : Contract := { vars := [] }
private def initial (x : Int) (hx : PrimTy.int.inRange x = true) :
    State C [.val .int, .val .int, .val .bool] :=
  (((State.init C).push (t := .val .bool) true).push
    (t := .val .int) ⟨x, hx⟩).push (t := .val .int) ⟨17, by decide⟩

/-- `int248 z = 17; int248 a; unchecked { z = a ** 2; }` wraps at the
largest admitted narrow width and preserves both the base and another local. -/
example : (signedPrefix 248 (.user "base") (.user "result") .here
    (.simple (.local (.there .here))) (.simple (.lit 2 (by decide)))).run
      (initial 21267647932558653966460912964485513215 (by decide)) =
    .ok ⟨(((initial 21267647932558653966460912964485513215 (by decide)).setLocal .here ⟨-42535295865117307932921825928971026431, by decide⟩).push
      (t := .val .uint) ⟨21267647932558653966460912964485513215, by decide⟩).push (t := .val .int) ⟨-42535295865117307932921825928971026431, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- `unchecked { a = a ** 0; }` at int248 captures the old negative value
before writing one; the neighbouring destination and Boolean stay unchanged. -/
example : (signedPrefix 248 (.user "base") (.user "result") (.there .here)
    (.simple (.local (.there .here))) (.simple (.lit 0 (by decide)))).run
      (initial (-1) (by decide)) =
    .ok ⟨(((initial (-1) (by decide)).setLocal (.there .here) ⟨1, by decide⟩).push
      (t := .val .uint) ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, by decide⟩).push (t := .val .int) ⟨1, by decide⟩,
      List.prefix_refl _⟩ := by rfl

/-- A failing exponent reaches the cast prefix but never assigns the caller;
the helper derives failure through all shifted-modulus readback operations. -/
example : (signedPrefix 8 (.user "base") (.user "result") .here
    (.simple (.local (.there .here)))
    (.binop .div rfl rfl (.simple (.lit 1 (by decide)))
      (.simple (.lit 0 (by decide))))).run (initial 12 (by decide)) = .error .revert := by
  apply SignedNarrow.exponent_error (word := ⟨12, by decide⟩)
  · rfl
  · rfl

/-- `int8 a = -128; unchecked { a = a ** 2; }` wraps to zero at
 the smallest admitted signed width while retaining the unsigned base capture. -/
example : (signedPrefix 8 (.user "base") (.user "result") (.there .here)
    (.simple (.local (.there .here))) (.simple (.lit 2 (by decide)))).run
      (initial (-128) (by decide)) =
    .ok ⟨(((initial (-128) (by decide)).setLocal (.there .here) ⟨0, by decide⟩).push
      (t := .val .uint) ⟨115792089237316195423570985008687907853269984665640564039457584007913129639808, by decide⟩).push
      (t := .val .int) ⟨0, by decide⟩, List.prefix_refl _⟩ := by rfl

/-- `int8 z; int8 a = 3; uint8 b = 5; unchecked { z = a ** b; }`
reads the caller exponent behind the new base capture: 3**5 wraps to -13. -/
example : (signedPrefix 8 (.user "base") (.user "result") (.there .here)
    (.simple (.local (.there (.there .here)))) (.simple (.local (.there .here)))).run
      ((initial 3 (by decide)).push (t := .val .uint) ⟨5, by decide⟩) =
    .ok ⟨(((((initial 3 (by decide)).push (t := .val .uint) ⟨5, by decide⟩).setLocal
      (.there .here) ⟨-13, by decide⟩).push (t := .val .uint) ⟨3, by decide⟩).push
      (t := .val .int) ⟨-13, by decide⟩), List.prefix_refl _⟩ := by rfl

/-- `int8 z; int8 a = 3; unchecked { z = a ** 5; }` with subsequent code. -/
private def continued
    (tail : Prog C [.val .int, .val .uint, .val .int, .val .int, .val .bool]
      [.val .int, .val .uint, .val .int, .val .int, .val .bool]) :=
  Prog.cons (.declLocal .uint (.user "base")
    (some (.unop .toUint rfl rfl (.simple (.local (.there .here))))))
    (.cons (.declLocal .int (.user "result") (some (.unop .toInt rfl rfl
      (.binop .subW rfl rfl (.binop .mod rfl rfl
        (.binop .addW rfl rfl
          (.binop .powW rfl rfl (.simple (.local .here)) (.simple (.lit 5 (by decide))))
          (.simple (.lit 128 (by decide)))) (.simple (.lit 256 (by decide))))
        (.simple (.lit 128 (by decide)))))))
      (.cons (.assignLocal (.there (.there .here)) (.simple (.local .here))) tail))

/-- The continuation changes another caller local after the signed result is
assigned; both captures and every remaining state field are retained. -/
example : (continued (.cons
    (.assignLocal (.there (.there (.there (.there .here)))) (.simple (.bool false))) .nil)).run
      (initial 3 (by decide)) =
    .ok ⟨((((initial 3 (by decide)).setLocal .here ⟨-13, by decide⟩).setLocal
      (.there (.there .here)) false).push (t := .val .uint) ⟨3, by decide⟩).push
      (t := .val .int) ⟨-13, by decide⟩, List.prefix_refl _⟩ := by
  unfold continued
  rw [SignedNarrow.prefix_then]
  rfl

/-- A later assertion retains its panic rather than becoming a readback revert. -/
example : (continued (.cons (.assert (.simple (.bool false))) .nil)).run
    (initial 3 (by decide)) = .error .panic := by
  unfold continued
  rw [SignedNarrow.prefix_then]
  rfl

/-- A failing base stops before the independently failing exponent is read. -/
example : (signedPrefix 8 (.user "base") (.user "result") .here
    (.binop .div rfl rfl (.simple (.lit 1 (by decide))) (.simple (.lit 0 (by decide))))
    (.binop .div rfl rfl (.simple (.lit 1 (by decide)))
      (.simple (.lit 0 (by decide))))).run (initial 3 (by decide)) = .error .revert := by
  apply signedPrefix_base_error
  rfl

#print axioms SignedNarrow.prefix_then
#print axioms SignedNarrow.related_after_assignment
#print axioms SignedNarrow.readback_error
#print axioms SignedNarrow.exponent_error
#print axioms SignedNarrow.selected_read
#print axioms SignedNarrow.destination_read
#print axioms SignedNarrow.other_read
end Solidity.Examples.Lowering.Sim.UncheckedV2.PowerCaptureTransport.SignedNarrow
