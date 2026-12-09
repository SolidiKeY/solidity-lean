import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerRing.KnotV2Production
import Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing.SignedProduction

/-! Conditional controls on any `elabStmtsPV2` receipt: aliased signed and unsigned overflow. -/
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

/-- Any V2 receipt for `x = x + x` on a `uint8` local, in an unchecked scope, emits one
program; from `128` it leaves the wrapped `0`. No receipt is exhibited here. -/
theorem unsigned_alias_overflow {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : ElabV2.Call → ElabScope → α)
    (sc : ElabScope) (unchecked : sc.unchecked = true) (memo m : CallMemo) (st : ECtx × Nat)
    (parts : SProg C) (placed : (Δ : Ctx) × Prog C [.val .uint] Δ)
    (receipt : elabStmtsPV2 μ C [rawAssignment .add "x" "x" "x"] sc ([("x", .val .uint 8)], 7) memo =
      .ok ((parts, st), m))
    (chain : SProg.chain (ECtx.toNCtx [("x", .val .uint 8)]).names [.val .uint] parts = .ok placed) :
    ∃ program : Prog C [.val .uint] [.val .uint],
      placed = ⟨_, program⟩ ∧ m = memo ∧ st = ([("x", .val .uint 8)], 7) ∧
      ((Prog.run ((State.init C).push (t := .val .uint) ⟨128, by decide⟩) program).toOption.map
        fun out => (TEnv.get (show Idx [.val .uint] (.val .uint) from .here) out.st.env).val) =
          some 0 := by
  have run := KnotV2.unsigned_receipt μ C [("x", .val .uint 8)] "x" "x" "x" 8 7 .add rfl rfl rfl
    .here rfl rfl sc memo unchecked _ _ st _ m parts placed
    (lower_assignment .add "x" "x" "x" sc ⟨_, memo⟩) receipt chain
  obtain ⟨program, produced, value⟩ := SignedProduction.produced_hoisted_unsigned_add_overflow sc memo
  cases Except.ok.inj (produced.symm.trans run)
  exact ⟨program, rfl, rfl, rfl, value⟩

#print axioms signed_alias_overflow
#print axioms unsigned_alias_overflow
#print axioms KnotV2.unsigned_production
#print axioms KnotV2.signed_production
end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing.KnotV2Production
