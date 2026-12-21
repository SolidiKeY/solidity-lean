import Solidity.Correctness.Elab.KnotStable.StmtConditional
import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing.SignedProduction

/-! Controls on `elabStmtsPV2`: actual unsigned output and any signed receipt at every
measure, and actual signed and wrapped output at one admitting measure. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing.KnotV2Production
open Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing Solidity.Lowering.G16.Arithmetic
private def C : Contract := contract!{}
/-- Any V2 receipt for `x = x + x` on an `int8` local, in an unchecked scope, emits one
program; from `64` it leaves `-128` in the aliased slot. No receipt is exhibited here. -/
theorem signed_alias_overflow {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : ElabV2.Call → ElabScope → α)
    (sc : ElabScope) (unchecked : sc.unchecked = true) (memo m : CallMemo) (st : ECtx × Nat)
    (parts : SProg C) (placed : (Δ : Ctx) × Prog C [.val .int] Δ)
    (receipt : elabStmtsPV2 μ C [rawAssignment .add "x" "x" "x"] sc ([("x", .val .int 8)], 3) memo =
      .ok ((parts, st), m))
    (chain : SProg.chain (ECtx.toNCtx [("x", .val .int 8)]).names [.val .int] parts = .ok placed) :
    ∃ program : Prog C [.val .int] [.val .int, .val .uint, .val .uint, .val .int],
      placed = ⟨_, program⟩ ∧ m = memo ∧ st = (KnotV2.signedCtx [("x", .val .int 8)] 8 3, 6) ∧
      ((Prog.run ((State.init C).push (t := .val .int) ⟨64, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .int, .val .uint, .val .uint, .val .int] (.val .int)
          from .there (.there (.there .here))) out.st.env).val) = some (-128) := by
  have separate : ∀ j ∈ [3, 4, 5], Var.ofName (toString (Var.fresh "se" j)) ≠ Var.ofName "x" := by
    intro j member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> decide
  have run := KnotV2.signed_receipt μ C [("x", .val .int 8)] "x" "x" "x" 8 3 (by decide) .add
    (by simp only [ite_self]; decide) rfl rfl .here .here rfl rfl rfl rfl sc memo rfl rfl rfl .here rfl rfl separate
    unchecked _ _ st _ m parts placed (lower_assignment .add "x" "x" "x" sc ⟨_, memo⟩) receipt chain
  obtain ⟨program, produced, value⟩ :=
    SignedProduction.produced_signed_component_overflow C.evalOrder.binaryLeftToRight sc memo
  cases Except.ok.inj (produced.symm.trans run)
  exact ⟨program, rfl, rfl, rfl, value⟩

/-- Actual V2 output for `x = x + x` on a `uint8` local in an unchecked scope, at every
measure: the receipt exists, and its placed program takes `128` to the wrapped `0`. -/
theorem unsigned_alias_overflow {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : ElabV2.Call → ElabScope → α)
    (sc : ElabScope) (unchecked : sc.unchecked = true) (memo : CallMemo) :
    ∃ (parts : SProg C) (program : Prog C [.val .uint] [.val .uint]),
      elabStmtsPV2 μ C [rawAssignment .add "x" "x" "x"] sc ([("x", .val .uint 8)], 7) memo =
        .ok ((parts, ([("x", .val .uint 8)], 7)), memo) ∧
      SProg.chain (ECtx.toNCtx [("x", .val .uint 8)]).names [.val .uint] parts =
        .ok ⟨_, program⟩ ∧
      ((Prog.run ((State.init C).push (t := .val .uint) ⟨128, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .uint] (.val .uint) from .here) out.st.env).val) =
          some 0 := by
  obtain ⟨parts, receipt, chain⟩ := KnotV2.unsigned_exists μ C [("x", .val .uint 8)] "x" "x" "x" 8 7
    (by decide) .add rfl rfl rfl .here .here .here rfl rfl rfl rfl rfl rfl sc memo unchecked
  exact ⟨parts, _, receipt, chain, by decide +kernel⟩

/-- A measure admitting the chain: wrapper, statement, call hoist, name cast. -/
private def level : ElabV2.Call → ElabScope → Nat
  | .stmt (.unchecked _), _ => 3
  | .stmt _, _ => 2
  | .hoist (.call _ [.name _]), _ => 0
  | .hoist _, _ => 1
  | _, _ => 0

/-- Actual V2 output at the measure `level` for `x = x + x` on an `int8` local in an
unchecked scope: the receipt exists, and its placed program takes `64` to `-128`. -/
theorem signed_alias_actual (sc : ElabScope) (unchecked : sc.unchecked = true) (memo : CallMemo) :
    ∃ (parts : SProg C)
      (program : Prog C [.val .int] [.val .int, .val .uint, .val .uint, .val .int]),
      elabStmtsPV2 level C [rawAssignment .add "x" "x" "x"] sc ([("x", .val .int 8)], 3) memo =
        .ok ((parts, (KnotV2.signedCtx [("x", .val .int 8)] 8 3, 6)), memo) ∧
      SProg.chain (ECtx.toNCtx [("x", .val .int 8)]).names [.val .int] parts =
        .ok ⟨_, program⟩ ∧
      ((Prog.run ((State.init C).push (t := .val .int) ⟨64, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .int, .val .uint, .val .uint, .val .int] (.val .int)
          from .there (.there (.there .here))) out.st.env).val) = some (-128) := by
  have separate : ∀ j ∈ [3, 4, 5], Var.ofName (toString (Var.fresh "se" j)) ≠ Var.ofName "x" := by
    intro j member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> decide
  obtain ⟨program, produced, value⟩ :=
    SignedProduction.produced_signed_component_overflow C.evalOrder.binaryLeftToRight sc memo
  obtain ⟨parts, receipt, chain⟩ := KnotV2.signed_exists level C [("x", .val .int 8)] "x" "x" "x"
    8 3 (by decide) .add (by simp only [ite_self]; decide) rfl rfl .here .here rfl rfl rfl rfl
    sc memo rfl rfl (show 0 < 1 by decide) (show 0 < 1 by decide) rfl .here rfl rfl separate
    unchecked (show 1 < 2 by decide) _ _ _ produced
  exact ⟨parts, program, receipt, chain, value⟩

/-- Actual V2 output at `level` for `unchecked { x = x + x; }` entered from any scope:
both receipts exist, restore the outer context, and wrap `128` to `0` and `64` to `-128`. -/
theorem wrapped_alias_actual (sc : ElabScope) (memo : CallMemo) :
    (∃ (parts : SProg C) (program : Prog C [.val .uint] [.val .uint]),
      elabStmtsPV2 level C [.unchecked [originalAssignment .add "x" "x" "x"]] sc
        ([("x", .val .uint 8)], 7) memo = .ok ((parts, ([("x", .val .uint 8)], 7)), memo) ∧
      SProg.chain (ECtx.toNCtx [("x", .val .uint 8)]).names [.val .uint] parts =
        .ok ⟨_, program⟩ ∧
      ((Prog.run ((State.init C).push (t := .val .uint) ⟨128, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .uint] (.val .uint) from .here) out.st.env).val) =
          some 0) ∧
    ∃ (parts : SProg C)
      (program : Prog C [.val .int] [.val .int, .val .uint, .val .uint, .val .int]),
      elabStmtsPV2 level C [.unchecked [originalAssignment .add "x" "x" "x"]] sc
        ([("x", .val .int 8)], 3) memo = .ok ((parts, ([("x", .val .int 8)], 6)), memo) ∧
      SProg.chain (ECtx.toNCtx [("x", .val .int 8)]).names [.val .int] parts =
        .ok ⟨_, program⟩ ∧
      ((Prog.run ((State.init C).push (t := .val .int) ⟨64, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .int, .val .uint, .val .uint, .val .int] (.val .int)
          from .there (.there (.there .here))) out.st.env).val) = some (-128) := by
  obtain ⟨pu, programU, receiptU, chainU, valueU⟩ :=
    unsigned_alias_overflow level {sc with unchecked := true, top := false} rfl memo
  obtain ⟨ps, programS, receiptS, chainS, valueS⟩ :=
    signed_alias_actual {sc with unchecked := true, top := false} rfl memo
  refine ⟨⟨pu ++ [], programU, ?_, by rw [List.append_nil]; exact chainU, valueU⟩,
    ps ++ [], programS, ?_, by rw [List.append_nil]; exact chainS, valueS⟩
  · rw [KnotV2.wrapper_eq level C .add "x" "x" "x" sc _ memo (show 2 < 3 by decide), receiptU]; rfl
  · rw [KnotV2.wrapper_eq level C .add "x" "x" "x" sc _ memo (show 2 < 3 by decide), receiptS]; rfl

#print axioms signed_alias_overflow
#print axioms unsigned_alias_overflow
#print axioms KnotV2.unsigned_production
#print axioms KnotV2.signed_production
#print axioms wrapped_alias_actual
end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing.KnotV2Production
