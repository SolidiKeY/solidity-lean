import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.V07.P12ContextExtension
import Solidity.Lowering.V07.SignedNegation
import Solidity.Correctness.Lowering.Total.Decode.Casts
import Solidity.Correctness.Lowering.Sim.Match.CheckedOverflowV4
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Elab.Total
import Solidity.Syntax.Splice
import Solidity.Semantics.Run

/-! Kernel controls over actual signed writeback and chaining. These do not
identify the opaque public statement receipt with the helper sequence. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing.SignedProduction
open Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing
private def C : Contract := contract!{}
private def after : ECtx :=
  [("se5", .val .int 8), ("se4", .val .uint 256), ("se3", .val .uint 256), ("x", .val .int 8)]

/-- Actual final writeback selects the original destination under all captures,
while reading the newest signed result and retaining the entire compiler state. -/
theorem signed_writeback_shape (sc : ElabScope) (memo : CallMemo) :
    elabStmt1 C (.assign (.name "x") (.name "se5")) sc (after, 6) memo =
      .ok (([SStmt.of after.toNCtx (.assignLocal (.there (.there (.there .here)))
        (.simple (.local .here)))], (after, 6)), memo) := by
  have separate : ∀ name ∈ ["se3", "se4", "se5"], Var.ofName name ≠ Var.ofName "x" := by
    intro name member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> decide
  exact elabStmt1_signed_writeback C [("x", .val .int 8)] "x" "se3" "se4" "se5" 8 6
    separate rfl .here rfl rfl sc memo

/-- The actual public assignment helper followed by actual placement updates
the original destination to the signed overflow result retained by the captures. -/
theorem produced_signed_writeback (sc : ElabScope) (memo : CallMemo) :
    ∃ program : Prog C after.toNCtx.ctx after.toNCtx.ctx,
      (elabStmt1 C (.assign (.name "x") (.name "se5")) sc (after, 6) memo >>=
        fun out => SProg.chain after.toNCtx.names after.toNCtx.ctx out.1.1) =
        .ok ⟨after.toNCtx.ctx, program⟩ ∧
      ((Prog.run (((((State.init C).push (t := .val .int) ⟨64, by decide⟩).push
          (t := .val .uint) ⟨64, by decide⟩).push (t := .val .uint) ⟨64, by decide⟩).push
          (t := .val .int) ⟨-128, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx after.toNCtx.ctx (.val .int)
          from .there (.there (.there .here))) out.st.env).val) = some (-128) := by
  refine ⟨.cons (.assignLocal (.there (.there (.there .here))) (.simple (.local .here))) .nil,
    ?_, ?_⟩
  · rw [signed_writeback_shape]
    exact chain_assignment after.toNCtx _ _
  · decide +kernel

/-- A collision with a captured result is not silently treated as separation. -/
theorem result_name_is_not_separate :
    ¬ (∀ name ∈ ["se3", "se4", "se5"], Var.ofName name ≠ Var.ofName "se05") := by
  intro h
  exact h "se5" (by simp) rfl

/-- Both actual operand captures read the same original signed local; the
second capture reads through the first generated slot, preserving aliasing. -/
theorem signed_pair_alias (sc : ElabScope) (memo : CallMemo) :
    (do let (P, a') ← castCapture C "uint" (.name "x")
        let (Q, b') ← castCapture C "uint" (.name "x")
        pure (P ++ Q, a', b')) sc ([("x", .val .int 8)], 3) memo =
      .ok ((([SStmt.of (ECtx.toNCtx [("x", .val .int 8)])
          (.declLocal .uint (.fresh "se" 3) (some (.unop .toUint rfl rfl (.simple (.local .here))))),
        SStmt.of (ECtx.toNCtx [("se3", .val .uint 256), ("x", .val .int 8)])
          (.declLocal .uint (.fresh "se" 4) (some (.unop .toUint rfl rfl
            (.simple (.local (.there .here))))))], .name "se3", .name "se4"),
        ([("se4", .val .uint 256), ("se3", .val .uint 256), ("x", .val .int 8)], 5)), memo) := by
  exact castCapture_signed_pair C [("x", .val .int 8)] "x" "x" 8 3 (by decide)
    rfl rfl .here .here rfl rfl rfl rfl sc memo

/-- A second-capture refusal survives the successful first capture exactly. -/
theorem signed_pair_second_refusal (sc : ElabScope) (memo : CallMemo) :
    (do let (P, a') ← castCapture C "uint" (.name "x")
        let (Q, b') ← castCapture C "uint" (.name "x")
        pure (P ++ Q, a', b')) sc ([("se4", .val .bool), ("x", .val .int 8)], 3) memo =
      .error "se4 is already declared, or names a state variable" := by
  exact castCapture_signed_pair C [("se4", .val .bool), ("x", .val .int 8)]
    "x" "x" 8 3 (by decide) rfl rfl (.there .here) (.there .here) rfl rfl rfl rfl sc memo

#print axioms castCapture_signed_pair
#print axioms signed_pair_alias
#print axioms signed_pair_second_refusal

#print axioms hoistPair_uint_names
#print axioms hoistBinop_uint_names
#print axioms elabStmt1_signed_writeback
#print axioms signed_writeback_shape
#print axioms produced_signed_writeback
#print axioms result_name_is_not_separate
private def aliasComponent (op : Solidity.Lowering.G16.Arithmetic.RingOp) (ltr : Bool)
    (sc : ElabScope) (memo : CallMemo) :=
  signedComponentRun C [("x", .val .int 8)] "x" "x" "x" 8 3 op ltr sc memo

private theorem aliasComponent_eq (op : Solidity.Lowering.G16.Arithmetic.RingOp)
    (ltr : Bool) (sc : ElabScope) (memo : CallMemo) :
    aliasComponent op ltr sc memo =
      .ok ((⟨after.toNCtx.ctx,
        if ltr then signedCapturesLTR 8 op (.fresh "se" 3) (.fresh "se" 4) (.fresh "se" 5)
          .here .here .here
        else signedCaptures 8 op (.fresh "se" 3) (.fresh "se" 4) (.fresh "se" 5)
          .here .here .here⟩, (after, 6)), memo) := by
  have sep : ∀ j ∈ [3, 4, 5], Var.ofName (toString (Var.fresh "se" j)) ≠ Var.ofName "x" := by
    intro j member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> decide
  have second : Var.ofName (toString (Var.fresh "se" 3)) ≠
      Var.ofName (if ltr then "x" else "x") := by simp only [ite_self]; decide
  have h := signed_component_chain C [("x", .val .int 8)] "x" "x" "x" 8 3
    (by decide) op ltr sep second rfl rfl rfl .here .here .here
    rfl rfl rfl rfl rfl rfl sc memo
  exact h

/-- The actual complete helper composition, for either schedule, captures the
original signed input, overflows at int8 addition, and writes the aliased local.
Public statement-receipt selection remains a separate obligation. -/
theorem produced_signed_component_overflow (ltr : Bool) (sc : ElabScope) (memo : CallMemo) :
    ∃ program : Prog C [.val .int] after.toNCtx.ctx,
      aliasComponent .add ltr sc memo = .ok ((⟨after.toNCtx.ctx, program⟩, (after, 6)), memo) ∧
      ((Prog.run ((State.init C).push (t := .val .int) ⟨64, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx after.toNCtx.ctx (.val .int)
          from .there (.there (.there .here))) out.st.env).val) = some (-128) := by
  refine ⟨if ltr then signedCapturesLTR 8 .add (.fresh "se" 3) (.fresh "se" 4) (.fresh "se" 5)
      .here .here .here
    else signedCaptures 8 .add (.fresh "se" 3) (.fresh "se" 4) (.fresh "se" 5)
      .here .here .here, aliasComponent_eq .add ltr sc memo, ?_⟩
  cases ltr <;> decide +kernel

#print axioms LocalRing.signed_component_simulates
#print axioms signed_component_chain
#print axioms produced_signed_component_overflow

section
open Solidity.Lowering.G16.Arithmetic Solidity.Lowering.V07

private def unsignedHoistedAliasProduced (bits : Nat) (op : RingOp)
    (sc : ElabScope) (memo : CallMemo) :
    Except String (((Σ Γ', Prog C [.val .uint] Γ') × (ECtx × Nat)) × CallMemo) :=
  (narrowPure C true [("x", .val .uint bits)]
      (.binop (rawOp op) (.name "x") (.name "x")) >>= fun r =>
    (do let (P, s) ← hoistStmt C (.assign (.name "x") r)
        let Q ← elabStmt1 C s
        pure (P ++ Q)) sc ([("x", .val .uint bits)], 7) memo) >>=
      fun out => do
        let program ← SProg.chain (ECtx.toNCtx [("x", .val .uint bits)]).names
          [.val .uint] out.1.1
        pure ((program, out.1.2), out.2)

private theorem unsignedHoistedAliasProduced_eq (bits : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
    (sc : ElabScope) (memo : CallMemo) :
    unsignedHoistedAliasProduced bits op sc memo =
      .ok ((⟨[.val .uint], .cons (.assignLocal .here
        (wrappingValue (UnsignedNarrowing.ty bits valid) op
          (.simple (.local .here)) (.simple (.local .here)))) .nil⟩,
        ([("x", .val .uint bits)], 7)), memo) := by
  exact preprocess_hoist_unsigned_assignment_chain C [("x", .val .uint bits)]
    "x" "x" "x" bits 7 valid op rfl rfl rfl .here .here .here
    rfl rfl rfl rfl rfl rfl sc memo

/-- The actual preprocessing, public hoisting, assignment and chain output executes with all names aliased. -/
theorem produced_hoisted_unsigned_add_overflow (sc : ElabScope) (memo : CallMemo) :
    ∃ program : Prog C [.val .uint] [.val .uint],
      unsignedHoistedAliasProduced 8 .add sc memo =
        .ok ((⟨[.val .uint], program⟩, ([("x", .val .uint 8)], 7)), memo) ∧
      ((Prog.run ((State.init C).push (t := .val .uint) ⟨128, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .uint] (.val .uint) from .here) out.st.env).val) = some 0 := by
  refine ⟨.cons (.assignLocal .here
    (wrappingValue (UnsignedNarrowing.ty 8 (by decide)) .add
      (.simple (.local .here)) (.simple (.local .here)))) .nil, ?_, ?_⟩
  · exact unsignedHoistedAliasProduced_eq 8 (by decide) .add sc memo
  · decide +kernel

/-- The actual preprocessing, public hoisting, assignment and chain output executes with all names aliased. -/
theorem produced_hoisted_unsigned_mul_overflow (sc : ElabScope) (memo : CallMemo) :
    ∃ program : Prog C [.val .uint] [.val .uint],
      unsignedHoistedAliasProduced 16 .mul sc memo =
        .ok ((⟨[.val .uint], program⟩, ([("x", .val .uint 16)], 7)), memo) ∧
      ((Prog.run ((State.init C).push (t := .val .uint) ⟨256, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .uint] (.val .uint) from .here) out.st.env).val) = some 0 := by
  refine ⟨.cons (.assignLocal .here
    (wrappingValue (UnsignedNarrowing.ty 16 (by decide)) .mul
      (.simple (.local .here)) (.simple (.local .here)))) .nil, ?_, ?_⟩
  · exact unsignedHoistedAliasProduced_eq 16 (by decide) .mul sc memo
  · decide +kernel

/-- The actual preprocessing, public hoisting, assignment and chain output executes with all names aliased. -/
theorem produced_hoisted_unsigned_word_sub_alias (sc : ElabScope) (memo : CallMemo) :
    ∃ program : Prog C [.val .uint] [.val .uint],
      unsignedHoistedAliasProduced 256 .sub sc memo =
        .ok ((⟨[.val .uint], program⟩, ([("x", .val .uint 256)], 7)), memo) ∧
      ((Prog.run ((State.init C).push (t := .val .uint) ⟨7, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .uint] (.val .uint) from .here) out.st.env).val) = some 0 := by
  refine ⟨.cons (.assignLocal .here
    (wrappingValue (UnsignedNarrowing.ty 256 (by decide)) .sub
      (.simple (.local .here)) (.simple (.local .here)))) .nil, ?_, ?_⟩
  · exact unsignedHoistedAliasProduced_eq 256 (by decide) .sub sc memo
  · decide +kernel

#print axioms LocalRing.request_pipeline
#print axioms LocalRing.unchecked_pipeline_associated
#print axioms LocalRing.request_production
#print axioms LocalRing.unchecked_request_association
#print axioms hoistBinop_ring_names
#print axioms hoist_ring_names
#print axioms hoistTop_ring_modulus
#print axioms hoistStmt_unsigned_ring
#print axioms preprocess_hoist_unsigned_assignment_chain
#print axioms LocalRing.unsigned_hoisted_component_simulates
#print axioms produced_hoisted_unsigned_add_overflow
#print axioms produced_hoisted_unsigned_mul_overflow
#print axioms produced_hoisted_unsigned_word_sub_alias
end

end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing.SignedProduction
