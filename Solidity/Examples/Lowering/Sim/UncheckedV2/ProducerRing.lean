import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.V07.P12ContextExtension
import Solidity.Lowering.V07.SignedNegation
import Solidity.Correctness.Lowering.Total.Decode.Casts
import Solidity.Correctness.Lowering.Sim.Match.CheckedOverflowV4
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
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

private theorem parsed_int8 : castTy? "int8" = some (.int, 8) :=
  signed_ring_cast_type 8 (by decide)

/-- Actual unsigned preprocessing and checking retain overflow with aliased operands. -/
theorem unsigned_preprocess_add_overflow :
    ((narrowPure C true [("x", .val .uint 8)]
        (.binop .addW (.name "x") (.name "x")) >>=
        check C (ECtx.toNCtx [("x", .val .uint 8)]) .uint).toOption.bind
      fun v => (v.evalT ((State.init C).push (t := .val .uint) ⟨128, by decide⟩)).toOption.map
        fun x => x.val) = some 0 := by
  have h := unsigned_ring_preprocess_check C [("x", .val .uint 8)] 8 (by decide) .add
    "x" "x" rfl rfl .here .here rfl rfl rfl rfl
  simp only [rawOp] at h
  rw [h]
  decide +kernel

/-- The native-width branch composes both actual stages without adding a modulus. -/
theorem unsigned_preprocess_word_alias :
    ((narrowPure C true [("x", .val .uint 256)]
        (.binop .subW (.name "x") (.name "x")) >>=
        check C (ECtx.toNCtx [("x", .val .uint 256)]) .uint).toOption.bind
      fun v => (v.evalT ((State.init C).push (t := .val .uint) ⟨7, by decide⟩)).toOption.map
        fun x => x.val) = some 0 := by
  have h := unsigned_ring_preprocess_check C [("x", .val .uint 256)] 256 (by decide) .sub
    "x" "x" rfl rfl .here .here rfl rfl rfl rfl
  simp only [rawOp] at h
  rw [h]
  decide +kernel

/-- Actual capture emits the declaration and retains the complete arbitrary memo. -/
theorem signed_capture_alias (sc : ElabScope) (memo : CallMemo) :
    castCapture C "int8" (.binop .addW (.name "x") (.name "x")) sc
      ([("x", .val .uint 256)], 7) memo =
      .ok ((([SStmt.of aliasWordNames (.declLocal .int (.fresh "se" 7) (some
        (signedAtValue 8 (Solidity.Lowering.G16.Arithmetic.wrappingValue .u256 .add
          (.simple (.local .here)) (.simple (.local .here))))))], .name "se7"),
        ([("se7", .val .int 8), ("x", .val .uint 256)], 8)), memo) := by
  have h := castCapture_signed_ring C [("x", .val .uint 256)] "int8" "x" "x" 8 7 .add
    parsed_int8 rfl rfl .here .here rfl rfl rfl rfl sc memo
  simpa only [rawOp] using h

/-- A generated-name collision retains the exact production refusal. -/
theorem signed_capture_collision (sc : ElabScope) (memo : CallMemo) :
    castCapture C "int8" (.binop .mulW (.name "x") (.name "x")) sc
      ([("se7", .val .bool), ("x", .val .uint 256)], 7) memo =
      .error "se7 is already declared, or names a state variable" := by
  have h := castCapture_signed_ring C [("se7", .val .bool), ("x", .val .uint 256)]
    "int8" "x" "x" 8 7 .mul parsed_int8 rfl rfl (.there .here) (.there .here)
    rfl rfl rfl rfl sc memo
  simpa only [rawOp] using h

#print axioms unsigned_ring_check
#print axioms unsigned_ring_preprocess_check
#print axioms signed_ring_cast_type
#print axioms castCapture_signed_ring
#print axioms unsigned_preprocess_add_overflow
#print axioms unsigned_preprocess_word_alias
#print axioms signed_capture_alias
#print axioms signed_capture_collision

/-- Operand capture uses the signed local at its declared width and emits a word. -/
theorem signed_operand_capture (sc : ElabScope) (memo : CallMemo) :
    castCapture C "uint" (.name "x") sc ([("x", .val .int 8)], 7) memo =
      .ok ((([SStmt.of (ECtx.toNCtx [("x", .val .int 8)])
        (.declLocal .uint (.fresh "se" 7) (some
          (.unop .toUint rfl rfl (.simple (.local .here)))))], .name "se7"),
        ([("se7", .val .uint 256), ("x", .val .int 8)], 8)), memo) := by
  exact castCapture_signed_operand C [("x", .val .int 8)] "x" 8 7
    rfl .here rfl rfl sc memo

/-- Operand capture refuses the exact generated-name collision. -/
theorem signed_operand_collision (sc : ElabScope) (memo : CallMemo) :
    castCapture C "uint" (.name "x") sc
      ([("se7", .val .uint 256), ("x", .val .int 256)], 7) memo =
      .error "se7 is already declared, or names a state variable" := by
  exact castCapture_signed_operand C
    [("se7", .val .uint 256), ("x", .val .int 256)] "x" 256 7
    rfl (.there .here) rfl rfl sc memo

#print axioms castCapture_signed_operand
#print axioms signed_operand_capture
#print axioms signed_operand_collision

/-- The actual public assignment helper emits a same-width signed writeback. -/
theorem named_signed_writeback (sc : ElabScope) (memo : CallMemo) :
    elabStmt1 C (.assign (.name "x") (.name "y")) sc
      ([("y", .val .int 8), ("x", .val .int 8)], 9) memo =
      .ok (([SStmt.of (ECtx.toNCtx [("y", .val .int 8), ("x", .val .int 8)])
        (.assignLocal (.there .here) (.simple (.local .here)))],
        ([("y", .val .int 8), ("x", .val .int 8)], 9)), memo) := by
  exact elabStmt1_named_assign C [("y", .val .int 8), ("x", .val .int 8)]
    "x" "y" .int 8 9 rfl rfl (.there .here) .here rfl rfl rfl rfl sc memo

/-- Destination/source aliasing remains admitted at native unsigned width. -/
theorem named_unsigned_alias_writeback (sc : ElabScope) (memo : CallMemo) :
    elabStmt1 C (.assign (.name "x") (.name "x")) sc
      ([("x", .val .uint 256)], 4) memo =
      .ok (([SStmt.of (ECtx.toNCtx [("x", .val .uint 256)])
        (.assignLocal .here (.simple (.local .here)))],
        ([("x", .val .uint 256)], 4)), memo) := by
  exact elabStmt1_named_assign C [("x", .val .uint 256)]
    "x" "x" .uint 256 4 rfl rfl .here .here rfl rfl rfl rfl sc memo

#print axioms elabStmt1_named_assign
#print axioms named_signed_writeback
#print axioms named_unsigned_alias_writeback

section
open Solidity.Lowering.G16.Arithmetic Solidity.Lowering.V07

private def unsignedAliasProduced (bits : Nat) (op : RingOp)
    (sc : ElabScope) (memo : CallMemo) :
    Except String (((Σ Γ', Prog C [.val .uint] Γ') × (ECtx × Nat)) × CallMemo) :=
  (narrowPure C true [("x", .val .uint bits)]
      (.binop (rawOp op) (.name "x") (.name "x")) >>= fun r =>
    elabStmt1 C (.assign (.name "x") r) sc ([("x", .val .uint bits)], 7) memo) >>=
      fun out => do
        let program ← SProg.chain (ECtx.toNCtx [("x", .val .uint bits)]).names
          [.val .uint] out.1.1
        pure ((program, out.1.2), out.2)

private theorem unsignedAliasProduced_eq (bits : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
    (sc : ElabScope) (memo : CallMemo) :
    unsignedAliasProduced bits op sc memo =
      .ok ((⟨[.val .uint], .cons (.assignLocal .here
        (wrappingValue (UnsignedNarrowing.ty bits valid) op
          (.simple (.local .here)) (.simple (.local .here)))) .nil⟩,
        ([("x", .val .uint bits)], 7)), memo) := by
  exact preprocess_unsigned_assignment_chain C [("x", .val .uint bits)]
    "x" "x" "x" bits 7 valid op rfl rfl rfl .here .here .here
    rfl rfl rfl rfl rfl rfl sc memo

/-- The actual preprocessing, assignment and chain output executes with all names aliased. -/
theorem produced_unsigned_add_overflow (sc : ElabScope) (memo : CallMemo) :
    ∃ program : Prog C [.val .uint] [.val .uint],
      unsignedAliasProduced 8 .add sc memo =
        .ok ((⟨[.val .uint], program⟩, ([("x", .val .uint 8)], 7)), memo) ∧
      ((Prog.run ((State.init C).push (t := .val .uint) ⟨128, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .uint] (.val .uint) from .here) out.st.env).val) = some 0 := by
  refine ⟨.cons (.assignLocal .here
    (wrappingValue (UnsignedNarrowing.ty 8 (by decide)) .add
      (.simple (.local .here)) (.simple (.local .here)))) .nil, ?_, ?_⟩
  · exact unsignedAliasProduced_eq 8 (by decide) .add sc memo
  · decide +kernel

/-- The actual preprocessing, assignment and chain output executes with all names aliased. -/
theorem produced_unsigned_mul_overflow (sc : ElabScope) (memo : CallMemo) :
    ∃ program : Prog C [.val .uint] [.val .uint],
      unsignedAliasProduced 16 .mul sc memo =
        .ok ((⟨[.val .uint], program⟩, ([("x", .val .uint 16)], 7)), memo) ∧
      ((Prog.run ((State.init C).push (t := .val .uint) ⟨256, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .uint] (.val .uint) from .here) out.st.env).val) = some 0 := by
  refine ⟨.cons (.assignLocal .here
    (wrappingValue (UnsignedNarrowing.ty 16 (by decide)) .mul
      (.simple (.local .here)) (.simple (.local .here)))) .nil, ?_, ?_⟩
  · exact unsignedAliasProduced_eq 16 (by decide) .mul sc memo
  · decide +kernel

/-- The actual preprocessing, assignment and chain output executes with all names aliased. -/
theorem produced_unsigned_word_sub_alias (sc : ElabScope) (memo : CallMemo) :
    ∃ program : Prog C [.val .uint] [.val .uint],
      unsignedAliasProduced 256 .sub sc memo =
        .ok ((⟨[.val .uint], program⟩, ([("x", .val .uint 256)], 7)), memo) ∧
      ((Prog.run ((State.init C).push (t := .val .uint) ⟨7, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .uint] (.val .uint) from .here) out.st.env).val) = some 0 := by
  refine ⟨.cons (.assignLocal .here
    (wrappingValue (UnsignedNarrowing.ty 256 (by decide)) .sub
      (.simple (.local .here)) (.simple (.local .here)))) .nil, ?_, ?_⟩
  · exact unsignedAliasProduced_eq 256 (by decide) .sub sc memo
  · decide +kernel

#print axioms LocalRing.unsigned_component_simulates
#print axioms preprocess_unsigned_assignment
#print axioms preprocess_unsigned_assignment_chain
#print axioms produced_unsigned_add_overflow
#print axioms produced_unsigned_mul_overflow
#print axioms produced_unsigned_word_sub_alias
end

/-- The second operand capture still reads the original signed local after the
first word is prepended, even when both source operands name that same local. -/
theorem signed_second_operand_alias (sc : ElabScope) (memo : CallMemo) :
    castCapture C "uint" (.name "x") sc
      ([("se3", .val .uint 256), ("x", .val .int 8)], 4) memo =
      .ok ((([SStmt.of (ECtx.toNCtx [("se3", .val .uint 256), ("x", .val .int 8)])
        (.declLocal .uint (.fresh "se" 4) (some
          (.unop .toUint rfl rfl (.simple (.local (.there .here))))))], .name "se4"),
        ([("se4", .val .uint 256), ("se3", .val .uint 256), ("x", .val .int 8)], 5)), memo) := by
  exact castCapture_signed_operand_after_word C [("x", .val .int 8)] "se3" "x"
    8 4 (by decide) rfl .here rfl rfl sc memo

/-- The next actual capture's freshness refusal survives context extension. -/
theorem signed_second_operand_collision (sc : ElabScope) (memo : CallMemo) :
    castCapture C "uint" (.name "x") sc
      ([("se3", .val .uint 256), ("se4", .val .bool), ("x", .val .int 8)], 4) memo =
      .error "se4 is already declared, or names a state variable" := by
  exact castCapture_signed_operand_after_word C [("se4", .val .bool), ("x", .val .int 8)]
    "se3" "x" 8 4 (by decide) rfl (.there .here) rfl rfl sc memo

/-- Actual outer-capture output, then actual chaining, executes signed overflow.
The two generated words are retained; this does not assert public receipt selection. -/
theorem produced_outer_signed_overflow (sc : ElabScope) (memo : CallMemo) :
    ∃ program : Prog C [.val .uint, .val .uint] [.val .int, .val .uint, .val .uint],
      (castCapture C "int8" (.binop .addW (.name "se3") (.name "se4")) sc
        ([("se4", .val .uint 256), ("se3", .val .uint 256)], 5) memo >>=
          fun out => SProg.chain [.fresh "se" 4, .fresh "se" 3]
            [.val .uint, .val .uint] out.1.1.1) =
        .ok ⟨[.val .int, .val .uint, .val .uint], program⟩ ∧
      ((Prog.run (((State.init C).push (t := .val .uint) ⟨64, by decide⟩).push
          (t := .val .uint) ⟨64, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .int, .val .uint, .val .uint] (.val .int)
          from .here) out.st.env).val) = some (-128) := by
  refine ⟨.cons (.declLocal .int (.fresh "se" 5) (some
    (signedAtValue 8 (Solidity.Lowering.G16.Arithmetic.wrappingValue .u256 .add
      (.simple (.local (.there .here))) (.simple (.local .here)))))) .nil, ?_, ?_⟩
  · have h := castCapture_signed_ring_after_words C [] 8 3 (by decide) .add true sc memo
    change castCapture C "int8" (.binop .addW (.name "se3") (.name "se4")) sc
      ([("se4", .val .uint 256), ("se3", .val .uint 256)], 5) memo = _ at h
    rw [h]
    rfl
  · decide +kernel

/-- Reversing evaluation order retains the source subtraction operand positions. -/
theorem signed_outer_reverse_sub (sc : ElabScope) (memo : CallMemo) :
    castCapture C "int8" (.binop .subW (.name "se4") (.name "se3")) sc
      ([("se4", .val .uint 256), ("se3", .val .uint 256)], 5) memo =
      .ok ((([SStmt.of (ECtx.toNCtx [("se4", .val .uint 256), ("se3", .val .uint 256)])
        (.declLocal .int (.fresh "se" 5) (some
          (signedAtValue 8 (Solidity.Lowering.G16.Arithmetic.wrappingValue .u256 .sub
            (.simple (.local .here)) (.simple (.local (.there .here)))))))], .name "se5"),
        ([("se5", .val .int 8), ("se4", .val .uint 256), ("se3", .val .uint 256)], 6)), memo) := by
  exact castCapture_signed_ring_after_words C [] 8 3 (by decide) .sub false sc memo

#print axioms castCapture_signed_operand_after_word
#print axioms castCapture_signed_ring_after_words
#print axioms signed_second_operand_alias
#print axioms signed_second_operand_collision
#print axioms produced_outer_signed_overflow
#print axioms signed_outer_reverse_sub

private theorem parsed_collision_check : check C (ECtx.toNCtx
    [("se3", .val .uint 256), ("se03", .val .int 8)]) .uint
    (.unop .toUint (.name "se03")) = .error "operator uint does not take uint" := by
  have named : synth C (ECtx.toNCtx
      [("se3", .val .uint 256), ("se03", .val .int 8)]) (.name "se03") =
      .ok (.val .uint (.simple (.local .here))) := by
    rw [synth]
    rfl
  rw [check, checkVia, synth, named]
  rfl
  all_goals simp only [RawExpr.unop.injEq, reduceCtorEq, false_and,
    imp_self, implies_true]

/-- Raw-name freshness does not imply parsed-name separation. This concrete
counterexample explains the explicit representation premise on the second
operand theorem; the actual cast refuses the shadowed unsigned slot. -/
theorem signed_operand_parsed_collision (sc : ElabScope) (memo : CallMemo) :
    checkFresh C [("se03", .val .int 8)] "se3" = .ok () ∧
    Var.ofName "se03" = Var.ofName "se3" ∧
    castCapture C "uint" (.name "se03") sc
      ([("se3", .val .uint 256), ("se03", .val .int 8)], 4) memo =
      .error "operator uint does not take uint" := by
  refine ⟨rfl, rfl, ?_⟩
  have parsed : castTy? "uint" = some (.uint, 256) := by
    unfold castTy?
    rw [Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk]
    decide +kernel
  have typed : intTyOf C [("se3", .val .uint 256), ("se03", .val .int 8)]
      (.name "se03") = some (.int, 8) := by
    change (match Semantics.lookupBy "se03"
        [("se3", LocalTy.val .uint 256), ("se03", LocalTy.val .int 8)] with
      | some (.val p n _) => some (p, n)
      | some _ => some (.uint, 256)
      | none => match C.rootType "se03" with
        | some (.prim p) => some (p, (Semantics.lookupBy "se03" C.widths).getD 256)
        | _ => some (.uint, 256)) = _
    rfl
  unfold castCapture
  rw [parsed]
  simp only [ctx, nctx, checkIn, bind, pure, get, getThe, MonadStateOf.get,
    ReaderT.bind, StateT.bind, StateT.get, ReaderT.pure, StateT.pure,
    liftM, monadLift, MonadLift.monadLift, Except.bind, Except.pure]
  rw [typed]
  simp only [RawExpr.litVal?, show (PrimTy.int == PrimTy.uint) = false from rfl,
    show (PrimTy.uint == PrimTy.int) = false from rfl, BEq.rfl, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, lowBits, Nat.le_refl,
    ReaderT.bind, ReaderT.pure, ElabM.lift]
  simp only [bind, pure, StateT.bind, StateT.pure, StateT.get,
    StateT.lift, Except.bind, Except.pure, parsed_collision_check]

#print axioms signed_operand_parsed_collision

#print axioms name_shadow_selection

end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing
