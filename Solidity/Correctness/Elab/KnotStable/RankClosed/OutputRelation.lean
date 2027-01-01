import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputsPayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputsPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceCodings

/-!
# Hoisted outputs at scoped rank charges

`outputsWithin_scoped` combines the weight bound with non-rise of the leading count and
expression payment in every observation scope. The leading charges vanish on silent calls.
The payment charges agree with the base there and dominate it pointwise on the input.
`outputsWithin_sliced_callValue` checks these conditions for the sliced payment with a
natural-number uplift at `#callValue`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.OutputRelation

open Semantics ElabV3 ElabControlProof ElabAgree.HoistBuiltinDecreases RankPotential
open LoopPayment (hoistWeights hoistLoops)
open OutputCodings (Silent count hoisted_calm node_effects)
open OutputsPaymentCharges (cost_mono marker_not_silent sliced_silent sliced_landed)
open SlicePayment (cost sliced withCalls)

mutual
/-- The payment of a calm expression depends only on the charges at silent names. -/
theorem calm_cost_eq {u v : String → Nat} (agree : ∀ f, Silent f → u f = v f)
    (e : RawExpr) (calm : e.hasIncDec = false) : cost u e = cost v e := by
  cases e with
  | num | name | bool | env => rfl
  | field a | unop _ a | newArr _ a =>
    have ha := calm_cost_eq agree a (by simpa [RawExpr.hasIncDec, RawExpr.any] using calm)
    simp only [cost, exprPotential, withCalls] at ha ⊢
    rw [ha]
  | index a b | binop _ a b =>
    simp only [node_effects, Bool.or_eq_false_iff] at calm
    have ha := calm_cost_eq agree a calm.1
    have hb := calm_cost_eq agree b calm.2
    simp only [cost, exprPotential, withCalls] at ha hb ⊢
    rw [ha, hb]
  | ternary a b c | modular _ a b c =>
    simp only [node_effects, Bool.or_eq_false_iff] at calm
    have ha := calm_cost_eq agree a calm.1.1
    have hb := calm_cost_eq agree b calm.1.2
    have hc := calm_cost_eq agree c calm.2
    simp only [cost, exprPotential, withCalls] at ha hb hc ⊢
    rw [ha, hb, hc]
  | incDec | named | assign | opAssign => simp [RawExpr.hasIncDec, RawExpr.any] at calm
  | tuple args =>
    have hargs := calm_costs_eq agree args (by simpa [RawExpr.hasIncDec, RawExpr.any] using calm)
    exact congrArg (hoistWeights.tuple + ·) hargs
  | call f args =>
    simp only [RawExpr.hasIncDec, RawExpr.any, Bool.or_eq_false_iff] at calm
    have silent : Silent f := by
      unfold Silent
      cases hc : castTy? f <;> cases hb : bytesTy? f <;> simp_all
    have hargs := calm_costs_eq agree args (by simpa using calm.2)
    change u f + exprPotentials (withCalls u) args = v f + exprPotentials (withCalls v) args
    rw [agree f silent, hargs]

private theorem calm_costs_eq {u v : String → Nat} (agree : ∀ f, Silent f → u f = v f)
    (args : List RawExpr) (calm : ∀ a ∈ args, a.hasIncDec = false) :
    exprPotentials (withCalls u) args = exprPotentials (withCalls v) args := by
  cases args with
  | nil => rfl
  | cons a args =>
    change max (cost u a) (exprPotentials (withCalls u) args) =
      max (cost v a) (exprPotentials (withCalls v) args)
    rw [calm_cost_eq agree a (calm a (List.mem_cons_self ..)),
      calm_costs_eq agree args (fun b hb => calm b (List.mem_cons_of_mem _ hb))]
end

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  [FreshNames]

/-- Each observation scope may select its own leading and payment charges. -/
theorem outputsWithin_scoped (μ : ElabV2.Call → ElabScope → α) (C : Contract)
    (leading payment : ElabScope → String → Nat)
    (silent : ∀ sc f, Silent f → leading sc f = 0)
    (agree : ∀ sc f, Silent f → payment sc f = hoistWeights.call f)
    (dominates : ∀ sc f, hoistWeights.call f ≤ payment sc f) :
    OutputsWithin (fun e a => Within C e a ∧ ∀ sc,
      count (leading sc) a ≤ count (leading sc) e ∧ cost (payment sc) a ≤ cost (payment sc) e)
      (knotWith μ C) := by
  intro e runScope out run
  obtain ⟨counts, weight⟩ := SliceCodings.outputsWithin_count μ C silent e runScope out run
  refine ⟨weight, fun sc => ⟨counts sc, ?_⟩⟩
  calc
    cost (payment sc) out.2 = hoistLoops out.2 :=
      calm_cost_eq (agree sc) _ (hoisted_calm μ C e runScope out run)
    _ ≤ hoistLoops e := OutputsPayment.outputsWithin_hoistLoops μ C e runScope out run
    _ ≤ cost (payment sc) e := cost_mono (dominates sc) e

/-- Sliced call charges with an additional scope-dependent payment at `#callValue`. -/
def callValuePayment (uplift : ElabScope → Nat) (sc : ElabScope) (f : String) : Nat :=
  sliced hoistWeights.call f + if f = callValueName then uplift sc else 0

/-- Slicing and the `#callValue` uplift preserve the output relation at every observation scope. -/
theorem outputsWithin_sliced_callValue (μ : ElabV2.Call → ElabScope → α) (C : Contract)
    (leading : ElabScope → String → Nat) (uplift : ElabScope → Nat)
    (silent : ∀ sc f, Silent f → leading sc f = 0) :
    OutputsWithin (fun e a => Within C e a ∧ ∀ sc,
      count (leading sc) a ≤ count (leading sc) e ∧
        cost (callValuePayment uplift sc) a ≤ cost (callValuePayment uplift sc) e)
      (knotWith μ C) := by
  apply outputsWithin_scoped μ C leading (callValuePayment uplift) silent
  · intro sc f hf
    have marker : ¬ Silent callValueName := marker_not_silent (by decide) (by decide)
    have different : f ≠ callValueName := fun same => marker (same ▸ hf)
    have zero : hoistWeights.call f = 0 := Nat.eq_zero_of_le_zero (by
      simpa only [sliced_silent f hf] using sliced_landed f)
    simp only [callValuePayment, different, if_false, Nat.add_zero, sliced_silent f hf, zero]
  · intro sc f
    exact Nat.le_trans (sliced_landed f) (Nat.le_add_right ..)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutputRelation.calm_cost_eq' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calm_cost_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutputRelation.outputsWithin_scoped' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin_scoped
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutputRelation.outputsWithin_sliced_callValue' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin_sliced_callValue

end Solidity.ElabKnotLaws.RankClosed.OutputRelation
