import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerPower

/-! Preliminary producer-shape and typing checks. The executable trace is not
kernel evidence of the opaque elaborator's receipt or a simulation theorem. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerPower
open Solidity.Correctness.Lowering.Sim.UncheckedV2
open Solidity.Lowering.V07
local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

private def C : Contract := { vars := [] }
private def source : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def L (t : Source.IntTy) : List (String × Source.STy) :=
  [("z", .int t), ("a", .int t), ("b", .int (UnsignedNarrowing.ty 8 (by decide)))]

/-- `unchecked { z = a ** b; }` is typed at every base width and sign. -/
def typed (t : Source.IntTy) : ProducerPower.Locals source (L t) t 8 (by decide) "z" "a" "b" :=
  ⟨0, 1, 2, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `unchecked { z = z ** b; }` retains the destination/base alias. -/
def aliased (t : Source.IntTy) : ProducerPower.Locals source (L t) t 8 (by decide) "z" "z" "b" :=
  ⟨0, 0, 2, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Actual Source resolution retains the signed local base and two conversions. -/
example : Source.RStmt.block (typed ⟨true, 8, by decide⟩).derivation.toR =
    convertedPowerBlock ⟨true, 8, by decide⟩ 8 (by decide) .here (.there .here)
      (.there (.there .here)) (.inr rfl) := (typed _).resolved

/-- Actual Source resolution keeps a compatible destination/base alias. -/
example : Source.RStmt.block (aliased .u256).derivation.toR =
    convertedPowerBlock .u256 8 (by decide) .here .here
      (.there (.there .here)) (.inr rfl) := (aliased _).resolved

/-- Full lowering receipt for the signed fixture, before elaboration allocates casts. -/
example : (((Solidity.Goals.Shrink.Lowering.lowerAt none (ProducerPower.raw "z" "a" "b")).run
    {funs := []}).run ([("z", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)], 7)).run {} =
      .ok ((ProducerPower.raw "z" "a" "b",
        ([("z", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)], 7)), {}) :=
  ProducerPower.lowered "z" "a" "b" {funs := []}
    ⟨([("z", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)], 7), {}⟩

/-- Execute all three actual producer stages, retaining their threaded snapshots.
The observation intentionally reports shape/counter only; it is not state agreement. -/
private def trace (p : PrimTy) (bits : Nat) : Except String (String × Nat × Nat) := do
  let locals : ECtx := [("z", .val p bits), ("a", .val p bits), ("b", .val .uint 8)]
  let sc : ElabScope := { funs := [] }
  let ((lowered, st), memo) ← lowerLoops none (ProducerPower.raw "z" "a" "b") sc (locals, 7) {}
  let ((parts, st'), _) ← elabStmtsP C lowered sc st memo
  let context := ECtx.toNCtx locals
  let ⟨output, code⟩ ← SProg.chain context.names context.ctx parts
  pure (code.toStr context.names, st'.2, output.length)

/-- info: Except.ok ("z = (a **% b) % 256;", 7, 3) -/
#guard_msgs in
#eval trace .uint 8

/-- info: Except.ok ("uint se7 = uint(a); int se8 = int((((se7 **% b) +% 128) % 256) -% 128); z = se8;", 9, 5) -/
#guard_msgs in
#eval trace .int 8

/-- info: Except.ok ("uint se7 = uint(a); int se8 = int(se7 **% b); z = se8;", 9, 5) -/
#guard_msgs in
#eval trace .int 256

/-- All three names may resolve to the same unsigned slot; resolution still
preserves the typed exponent and the two conversions. -/
example :
    let t := UnsignedNarrowing.ty 8 (by decide)
    let h : ProducerPower.Locals source (L t) t 8 (by decide) "z" "z" "z" :=
      ⟨0, 0, 0, rfl, rfl, rfl, rfl, rfl, rfl⟩
    Source.RStmt.block (ProducerPower.Locals.derivation h).toR =
      convertedPowerBlock t 8 (by decide) .here .here .here (.inr rfl) := by
  exact ProducerPower.Locals.resolved _

/-- Actual unchecked respelling preserves the all-aliased assignment order. -/
example : uncheckStmts [.assign (.name "z") (.binop .pow (.name "z") (.name "z"))] =
    .ok [.assign (.name "z") (.binop .powW (.name "z") (.name "z"))] :=
  ProducerPower.uncheck_assignment "z" "z" "z"

/-- Actual chaining keeps both signed capture slots when the destination
aliases the base. This is placement of candidate parts, not an elab receipt. -/
example :
    SProg.chain [.user "a", .user "b"] [.val .int, .val .uint]
      (ProducerPower.captureParts (K := C) [(.user "a", .val .int), (.user "b", .val .uint)]
        ⟨true, 8, by decide⟩ (.user "se7") (.user "se8") .here .here (.there .here)) =
      .ok ⟨[.val .int, .val .uint, .val .int, .val .uint],
        PowerCaptureTransport.signedPrefix 8 (.user "se7") (.user "se8") .here
          (.simple (.local .here)) (.simple (.local (.there (.there .here))))⟩ :=
  ProducerPower.capture_chain (K := C) [(.user "a", .val .int), (.user "b", .val .uint)]
    ⟨true, 8, by decide⟩ (.user "se7") (.user "se8") .here .here (.there .here)

#print axioms ProducerPower.capture_chain
#print axioms ProducerPower.Locals.capture_simulates
#print axioms ProducerPower.uncheck_assignment
#print axioms ProducerPower.lowered
#print axioms ProducerPower.Locals.resolved
end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerPower
