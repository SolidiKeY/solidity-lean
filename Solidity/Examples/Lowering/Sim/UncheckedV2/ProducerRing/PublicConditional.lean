import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerRing.PublicConditional
import Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing.KnotV2Production

/-! Controls on the public `elabStmtsP`, each conditional on a variable
`hk : Solidity.Goals.elabKernelTotal`: actual output of `unchecked { x = x + x; }` at
unsigned and signed overflow, with destination and both operands aliased. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing.PublicConditional
open Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing Solidity.Lowering.G16.Arithmetic
private def C : Contract := contract!{}
variable (hk : Solidity.Goals.elabKernelTotal)
include hk

/-- Actual public output for `unchecked { x = x + x; }` on a `uint8` local, entered from
any scope: the receipt exists, restores the context, and its program takes `128` to `0`. -/
theorem unsigned_alias_overflow (sc : ElabScope) (memo : CallMemo) :
    ∃ (parts : SProg C) (program : Prog C [.val .uint] [.val .uint]),
      elabStmtsP C [.unchecked [originalAssignment .add "x" "x" "x"]] sc
        ([("x", .val .uint 8)], 7) memo = .ok ((parts, ([("x", .val .uint 8)], 7)), memo) ∧
      SProg.chain (ECtx.toNCtx [("x", .val .uint 8)]).names [.val .uint] parts =
        .ok ⟨_, program⟩ ∧
      ((Prog.run ((State.init C).push (t := .val .uint) ⟨128, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .uint] (.val .uint) from .here) out.st.env).val) =
          some 0 := by
  obtain ⟨parts, receipt, chain⟩ := KnotV2.unsigned_exists Public.level C [("x", .val .uint 8)]
    "x" "x" "x" 8 7 (by decide) .add rfl rfl rfl .here .here .here rfl rfl rfl rfl rfl rfl
    {sc with unchecked := true, top := false} memo rfl
  refine ⟨parts ++ [], _, ?_, by rw [List.append_nil]; exact chain, by decide +kernel⟩
  rw [Public.wrapper_eq hk C, Public.block_eq C Public.level _ _ _ memo
    (Public.unsigned_stmt_v2 hk C [("x", .val .uint 8)] "x" "x" "x" 8 7 .add rfl rfl rfl .here
      rfl rfl _ memo rfl Public.level), receipt]
  rfl

/-- Actual public output for `unchecked { x = x + x; }` on an `int8` local, entered from
any scope: the receipt exists, restores the context, and its program takes `64` to `-128`. -/
theorem signed_alias_overflow (sc : ElabScope) (memo : CallMemo) :
    ∃ (parts : SProg C)
      (program : Prog C [.val .int] [.val .int, .val .uint, .val .uint, .val .int]),
      elabStmtsP C [.unchecked [originalAssignment .add "x" "x" "x"]] sc
        ([("x", .val .int 8)], 3) memo = .ok ((parts, ([("x", .val .int 8)], 6)), memo) ∧
      SProg.chain (ECtx.toNCtx [("x", .val .int 8)]).names [.val .int] parts =
        .ok ⟨_, program⟩ ∧
      ((Prog.run ((State.init C).push (t := .val .int) ⟨64, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .int, .val .uint, .val .uint, .val .int] (.val .int)
          from .there (.there (.there .here))) out.st.env).val) = some (-128) := by
  have separate : ∀ j ∈ [3, 4, 5], Var.ofName (toString (Var.fresh "se" j)) ≠ Var.ofName "x" := by
    intro j member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> decide
  obtain ⟨program, produced, value⟩ := SignedProduction.produced_signed_component_overflow
    C.evalOrder.binaryLeftToRight {sc with unchecked := true, top := false} memo
  obtain ⟨parts, receipt, chain⟩ := KnotV2.signed_exists Public.level C [("x", .val .int 8)]
    "x" "x" "x" 8 3 (by decide) .add (by simp only [ite_self]; decide) rfl rfl .here .here rfl rfl
    rfl rfl _ memo rfl rfl Nat.one_pos Nat.one_pos rfl .here rfl rfl separate rfl
    (Nat.lt_succ_self 1) _ _ _ produced
  refine ⟨parts ++ [], program, ?_, by rw [List.append_nil]; exact chain, value⟩
  rw [Public.wrapper_eq hk C, Public.block_eq C Public.level _ _ _ memo
    (Public.signed_stmt_v2 hk C [("x", .val .int 8)] "x" "x" "x" 8 3 (by decide) .add
      (by simp only [ite_self]; decide) rfl rfl .here .here rfl rfl rfl rfl _ memo rfl rfl rfl
      .here rfl rfl separate rfl Public.level Nat.one_pos Nat.one_pos (Nat.lt_succ_self 1)),
    receipt]
  rfl

#print axioms unsigned_alias_overflow
#print axioms signed_alias_overflow
#print axioms Public.unsigned_stmt_v2
#print axioms Public.signed_stmt
#print axioms Public.signed_stmt_v2
#print axioms Public.wrapper_eq
#print axioms Public.unsigned_wrapped_production
#print axioms Public.signed_wrapped_production
end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing.PublicConditional
