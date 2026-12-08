import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerRing
import Solidity.Syntax.Splice
import Solidity.Semantics.Run

/-! Kernel controls over intrinsic programs emitted by the production quotation.
These controls do not certify the opaque elaborator execution receipt. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing

private def C : Contract := contract!{}

private def unsignedAdd := sol[C]{
  uint8 x = 255; uint8 y = 1; unchecked { x = x + y; };
}

private def signedAdd := sol[C]{
  int8 x = 127; int8 y = 1; unchecked { x = x + y; };
}

private def unsignedSub := sol[C]{
  uint8 x = 0; uint8 y = 1; unchecked { x = x - y; };
}

private def signedMul := sol[C]{
  int8 x = 64; int8 y = 2; unchecked { x = x * y; };
}

/-- Unsigned overflow writes the aliased left operand. -/
theorem unsigned_add_alias :
    ((Prog.run (State.init C) unsignedAdd).toOption.map fun out =>
      (TEnv.get (show Idx [.val .uint, .val .uint] (.val .uint) from .there .here) out.st.env).val) = some 0 := by rfl

/-- Signed overflow executes the producer cast captures. -/
theorem signed_add_alias :
    ((Prog.run (State.init C) signedAdd).toOption.map fun out =>
      (TEnv.get (show Idx [.val .int, .val .uint, .val .uint, .val .int, .val .int] (.val .int) from .there (.there (.there (.there .here)))) out.st.env).val) = some (-128) := by decide +kernel

/-- Unsigned subtraction underflow retains the destination/operand alias. -/
theorem unsigned_sub_alias :
    ((Prog.run (State.init C) unsignedSub).toOption.map fun out =>
      (TEnv.get (show Idx [.val .uint, .val .uint] (.val .uint) from .there .here) out.st.env).val) = some 255 := by rfl

/-- Signed multiplication overflow retains the destination/operand alias. -/
theorem signed_mul_alias :
    ((Prog.run (State.init C) signedMul).toOption.map fun out =>
      (TEnv.get (show Idx [.val .int, .val .uint, .val .uint, .val .int, .val .int] (.val .int) from .there (.there (.there (.there .here)))) out.st.env).val) = some (-128) := by decide +kernel

open Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing

/-- The actual quotation emits the retained-capture shape used by the adapter. -/
theorem signed_add_capture_shape : signedAdd =
    .cons (.declLocal .int (.user "x") (some (.simple (.lit 127 (by decide)))))
      (.cons (.declLocal .int (.user "y") (some (.simple (.lit 1 (by decide)))))
        (signedCaptures 8 .add (.fresh "se" 1) (.fresh "se" 2) (.fresh "se" 3)
          (.there .here) (.there .here) .here)) := by rfl

/-- Multiplication uses the same capture order even when its result overflows. -/
theorem signed_mul_capture_shape : signedMul =
    .cons (.declLocal .int (.user "x") (some (.simple (.lit 64 (by decide)))))
      (.cons (.declLocal .int (.user "y") (some (.simple (.lit 2 (by decide)))))
        (signedCaptures 8 .mul (.fresh "se" 1) (.fresh "se" 2) (.fresh "se" 3)
          (.there .here) (.there .here) .here)) := by rfl

private def CLeft : Contract := { C with evalOrder := .viaIR }
private def signedSubLeft := sol[CLeft]{
  int8 x = 0; int8 y = 1; unchecked { y = x - y; };
}

/-- The alternate schedule captures left first without reversing subtraction. -/
theorem signed_sub_left_capture_shape : signedSubLeft =
    .cons (.declLocal .int (.user "x") (some (.simple (.lit 0 (by decide)))))
      (.cons (.declLocal .int (.user "y") (some (.simple (.lit 1 (by decide)))))
        (signedCapturesLTR 8 .sub (.fresh "se" 1) (.fresh "se" 2) (.fresh "se" 3)
          .here (.there .here) .here)) := by rfl

/-- Destination/right-operand aliasing retains the original right operand. -/
theorem signed_sub_left_alias :
    ((Prog.run (State.init CLeft) signedSubLeft).toOption.map fun out =>
      (TEnv.get (show Idx [.val .int, .val .uint, .val .uint, .val .int, .val .int] (.val .int) from .there (.there (.there .here))) out.st.env).val) = some (-1) := by decide +kernel

#print axioms signedCapturesLTR_run
#print axioms signedCapturesLTR_simulates
#print axioms signed_sub_left_capture_shape
#print axioms signed_sub_left_alias

#print axioms Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing.uncheck_assignment
#print axioms Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing.lower_assignment
#print axioms Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing.chain_assignment
#print axioms Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing.signedAtValue_run
#print axioms Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing.signedAtValue_eq_cast
#print axioms Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing.signedAt_assignment_eq
#print axioms signedAtValue_congr
#print axioms signed_ring_eval
#print axioms signedCaptures_run
#print axioms signedCaptures_matching
#print axioms signedCaptures_simulates
#print axioms signed_add_capture_shape
#print axioms signed_mul_capture_shape
#print axioms unsigned_add_alias
#print axioms signed_add_alias
#print axioms unsigned_sub_alias
#print axioms signed_mul_alias

private def sourceContext : Source.Ctx :=
  { env := (Source.Syn.unit (.cons
      (.contract false Solidity.Correctness.Lowering.Total.Decode.contractName .none .nil .nil) .nil)).env,
    scope := some Solidity.Correctness.Lowering.Total.Decode.contractName, locals := [] }

/-- Source resolution covers all widths/signs with all three names aliased. -/
private def aliasMember (t : Source.IntTy) :
    LocalRing sourceContext [("x", .int t)] t "x" "x" "x" :=
  ⟨0, 0, 0, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All three names may alias at every supported integer type and ring operator. -/
theorem source_alias_resolved (t : Source.IntTy) (op : Solidity.Lowering.G16.Arithmetic.RingOp) :
    Source.RStmt.block ((aliasMember t).derivation op).toR =
      Solidity.Correctness.Lowering.Sim.UncheckedV2.convertedArithmeticBlock
        (R := []) (M := false) t op .here .here .here (.inl (integer_implicit sourceContext t)) :=
  (aliasMember t).resolved op

#print axioms width_context_matching
#print axioms integer_context_matching
#print axioms source_provenance
#print axioms lower_unchecked_assignment
#print axioms lowered_unchecked_assignment
#print axioms LocalRing.resolved
#print axioms LocalRing.resolved_run
#print axioms source_alias_resolved

local instance : FreshNames := Solidity.Goals.Shrink.Lowering.productionNames

/-- Actual scalar synthesis selects the newest parsed name, skipping an
unrelated primitive and retaining an older shadowed binding in the context. -/
theorem name_shadow_selection :
    synth C [(Var.ofName "pad", .val .bool), (Var.ofName "x", .val .int),
      (Var.ofName "x", .val .uint)] (.name "x") =
      .ok (.val .int (.simple (.local (.there .here)))) := by
  rw [synth]
  rfl

#print axioms chain_scopedCaptures
#print axioms selected_name_position
#print axioms selected_name_mapped
#print axioms selected_local_mapped
#print axioms LocalRing.spells_request
/-- Actual preprocessing retains both aliased unsigned operands under the
narrow-width modulus. This checks preprocessing, not public receipt selection. -/
theorem narrow_unsigned_alias :
    narrowPure C true [("x", .val .uint 8)] (.binop .addW (.name "x") (.name "x")) =
      .ok (.binop .mod (.binop .addW (.name "x") (.name "x")) (.num 256)) := by
  exact narrow_unsigned_local_ring C [("x", .val .uint 8)] .add "x" "x" 8 rfl rfl

/-- Signed aliasing keeps both word casts before the signed-width readback. -/
theorem narrow_signed_alias :
    narrowPure C true [("x", .val .int 8)] (.binop .mulW (.name "x") (.name "x")) =
      .ok (.call "int8" [.binop .mulW (.call "uint" [.name "x"])
        (.call "uint" [.name "x"])]) := by
  exact narrow_signed_local_ring C [("x", .val .int 8)] .mul "x" "x" 8 rfl rfl

/-- The native unsigned width introduces no redundant modulus. -/
theorem narrow_unsigned_word :
    narrowPure C true [("x", .val .uint 256)] (.binop .subW (.name "x") (.name "x")) =
      .ok (.binop .subW (.name "x") (.name "x")) := by
  exact narrow_unsigned_local_ring C [("x", .val .uint 256)] .sub "x" "x" 256 rfl rfl

#print axioms local_ring_type
#print axioms narrow_signed_local_ring
#print axioms narrow_unsigned_local_ring
#print axioms narrow_unsigned_alias
#print axioms narrow_signed_alias
#print axioms narrow_unsigned_word

private def aliasWordNames : NCtx := [(Var.ofName "x", .val .uint)]

private def checkedAlias (bits : Nat) (op : Solidity.Lowering.G16.Arithmetic.RingOp) :=
  check C aliasWordNames .int (signedAt bits (.binop (rawOp op) (.name "x") (.name "x")))

/-- Actual checking followed by evaluation observes signed overflow with aliased operands. -/
theorem checked_signed_add_overflow :
    ((checkedAlias 8 .add).toOption.bind fun v =>
      (v.evalT ((State.init C).push (t := .val .uint) ⟨64, by decide⟩)).toOption.map
        fun x => x.val) = some (-128) := by
  unfold checkedAlias
  rw [signedAt_ring_check C aliasWordNames 8 .add "x" "x" .here .here rfl rfl rfl rfl]
  decide +kernel

/-- The actual checked multiplication readback truncates the overflowing product. -/
theorem checked_signed_mul_overflow :
    ((checkedAlias 8 .mul).toOption.bind fun v =>
      (v.evalT ((State.init C).push (t := .val .uint) ⟨16, by decide⟩)).toOption.map
        fun x => x.val) = some 0 := by
  unfold checkedAlias
  rw [signedAt_ring_check C aliasWordNames 8 .mul "x" "x" .here .here rfl rfl rfl rfl]
  decide +kernel

/-- The native-width branch uses the actual checked word readback without narrowing. -/
theorem checked_signed_word_alias :
    ((checkedAlias 256 .sub).toOption.bind fun v =>
      (v.evalT ((State.init C).push (t := .val .uint) ⟨1, by decide⟩)).toOption.map
        fun x => x.val) = some 0 := by
  unfold checkedAlias
  rw [signedAt_ring_check C aliasWordNames 256 .sub "x" "x" .here .here rfl rfl rfl rfl]
  decide +kernel

#print axioms word_ring_synth
#print axioms signedAt_ring_check
#print axioms checked_signed_add_overflow
#print axioms checked_signed_mul_overflow
#print axioms checked_signed_word_alias

#print axioms name_shadow_selection

end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing
