import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment

/-!
# Hoisted values at a larger charge of calls

`SlicePayment.cost u` is `LoopPayment.hoistLoops` with the charges `u` of calls. If hoisting does
not raise `hoistLoops`, then it does not raise `cost u`, under two conditions on `u`:

* `silent`: `u` is zero at every `OutputCodings.Silent` name;
* `landed`: `u` is at least `hoistWeights.call` at every name.

A hoisted value has no effect (`OutputCodings.hoisted_calm`), so the first condition bounds its cost
by its `hoistLoops` (`calm_cost`). The second bounds the `hoistLoops` of the source by its cost
(`cost_mono`).

* `outputsWithin_cost`: the transfer, at every measured knot.
* `outputsWithin_sliced`: its instance at `sliced hoistWeights.call`, which also charges `#slice`.
* `outputsWithin_kept`, `Kept.keep`: the same beside `CodingsWithin` and `Within C`, and the
  premise `keep` of `SlicePayment.sliced_noRise` for that conjunction.

That hoisting does not raise `hoistLoops` is the hypothesis `out` of these theorems and is not
proved here. Only outputs are treated, not requests or statements; `RawOpens` is not proved.
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.OutputsPaymentCharges
open Semantics ElabV3 ElabControlProof ElabAgree
  ElabAgree.HoistBuiltinDecreases RankPotential
open LoopPayment (hoistWeights hoistLoops)
open OutputCodings (Silent count callWeights count_silent hoisted_calm CodingsWithin
  outputsWithin_codings_weight)
open SlicePayment (withCalls cost sliced RawOpens paymentAt)

variable {u v : String → Nat}

/-! ## The cost of one expression -/

/-- `withCalls u` changes the charges of calls only. -/
private theorem landed_fields : (withCalls u).atom = hoistWeights.atom ∧
    (withCalls u).unary = hoistWeights.unary ∧ (withCalls u).binary = hoistWeights.binary ∧
    (withCalls u).ternary = hoistWeights.ternary ∧
    (withCalls u).assignment = hoistWeights.assignment ∧
    (withCalls u).compound = hoistWeights.compound ∧ (withCalls u).call = u ∧
    (withCalls u).named = hoistWeights.named ∧ (withCalls u).tuple = hoistWeights.tuple :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem count_call (f : String) : (callWeights u).call f = u f := rfl

mutual
/-- The calls on a path add at most their own charges to the landed charge. -/
theorem cost_le_add_count (u : String → Nat) (e : RawExpr) :
    cost u e ≤ hoistLoops e + count u e := by
  cases e with
  | num | name | bool | env => exact Nat.zero_le _
  | field a | unop _ a | incDec _ a | newArr _ a =>
    have := cost_le_add_count u a
    simp only [cost, hoistLoops, count, exprPotential, landed_fields] at this ⊢; omega
  | index a b | binop _ a b | assign a b | opAssign _ a b =>
    have := cost_le_add_count u a
    have := cost_le_add_count u b
    simp only [cost, hoistLoops, count, exprPotential, landed_fields] at *; omega
  | ternary a b c | modular _ a b c =>
    have := cost_le_add_count u a
    have := cost_le_add_count u b
    have := cost_le_add_count u c
    simp only [cost, hoistLoops, count, exprPotential, landed_fields] at *; omega
  | call _ args | named _ _ args | tuple args =>
    have := costs_le_add_counts u args
    simp only [cost, hoistLoops, count, exprPotential, landed_fields, count_call] at this ⊢; omega
theorem costs_le_add_counts (u : String → Nat) (args : List RawExpr) :
    exprPotentials (withCalls u) args ≤
      exprPotentials hoistWeights args + exprPotentials (callWeights u) args := by
  cases args with
  | nil => exact Nat.zero_le _
  | cons a args =>
    have := cost_le_add_count u a
    have := costs_le_add_counts u args
    simp only [cost, hoistLoops, count, exprPotentials] at *; omega
end

/-- **An expression without effects** costs no more at `u` than its landed charge, if `u` is zero
at silent names. -/
theorem calm_cost (silent : ∀ f, Silent f → u f = 0) {e : RawExpr} (h : e.hasIncDec = false) :
    cost u e ≤ hoistLoops e := by
  have := cost_le_add_count u e
  rwa [count_silent silent e h] at this

mutual
/-- **`cost` is monotone** in the charges of calls. -/
theorem cost_mono (le : ∀ f, u f ≤ v f) (e : RawExpr) : cost u e ≤ cost v e := by
  cases e with
  | num | name | bool | env => exact Nat.le_refl _
  | field a | unop _ a | incDec _ a | newArr _ a => exact Nat.add_le_add_left (cost_mono le a) _
  | index a b | binop _ a b | assign a b | opAssign _ a b =>
    have := cost_mono le a
    have := cost_mono le b
    simp only [cost, exprPotential, landed_fields] at *; omega
  | ternary a b c | modular _ a b c =>
    have := cost_mono le a
    have := cost_mono le b
    have := cost_mono le c
    simp only [cost, exprPotential, landed_fields] at *; omega
  | tuple args => exact Nat.add_le_add_left (costs_mono le args) _
  | call f args | named f _ args =>
    have := le f
    have := costs_mono le args
    simp only [cost, exprPotential, landed_fields] at *; omega
theorem costs_mono (le : ∀ f, u f ≤ v f) (args : List RawExpr) :
    exprPotentials (withCalls u) args ≤ exprPotentials (withCalls v) args := by
  cases args with
  | nil => exact Nat.le_refl _
  | cons a args =>
    have := cost_mono le a
    have := costs_mono le args
    simp only [cost, exprPotentials] at *; omega
end

/-! ## The charges `sliced hoistWeights.call` -/

/-- No name that starts with `#` is silent, but the marker of byte literals. -/
theorem marker_not_silent {f : String} (h : f.get 0 = '#') (lit : f ≠ bytesLitName) :
    ¬ Silent f := by
  have first (p : String) (hp : 0 < p.endPos.byteIdx) (hne : '#' ≠ p.get 0) :
      f.startsWith p = false := HoistConditional.prefix_first_ne_export f p hp (h ▸ hne)
  have narrow : narrowTy? f = none := by
    unfold narrowTy?
    rw [first "uint" (by decide) (by decide), first "int" (by decide) (by decide)]; rfl
  have cast : castTy? f = none := by
    unfold castTy?; rw [narrow]
    dsimp only
    split <;> first | rfl | exact absurd h (by decide)
  have bytes : bytesTy? f = none := by
    unfold bytesTy?; rw [first "bytes" (by decide) (by decide)]; rfl
  simp only [Silent, cast, bytes, lit, Option.isSome_none, Bool.false_eq_true, or_self,
    not_false_eq_true]

theorem slice_not_silent : ¬ Silent "#slice" := marker_not_silent (by decide) (by decide)

theorem sliceCopy_not_silent : ¬ Silent "#sliceCopy" := marker_not_silent (by decide) (by decide)

/-- The first condition: only `#slice` and `#sliceCopy` are charged, and neither is silent. -/
theorem sliced_silent (f : String) (h : Silent f) : sliced hoistWeights.call f = 0 := by
  have slice : f ≠ "#slice" := fun same => slice_not_silent (same ▸ h)
  have copy : f ≠ "#sliceCopy" := fun same => sliceCopy_not_silent (same ▸ h)
  simp only [sliced, hoistWeights, slice, copy, if_false]

/-- The second condition: `#slice` was free, and no other charge changes. -/
theorem sliced_landed (f : String) : hoistWeights.call f ≤ sliced hoistWeights.call f := by
  unfold sliced
  split
  · rename_i same; subst same; decide
  · exact Nat.le_refl _

/-! ## Outputs of the measured knot -/

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  [FreshNames] {μ : ElabV2.Call → ElabScope → α} {C : Contract}

/-- **The transfer**: at every rank and contract, if hoisting does not raise `hoistLoops`, it does
not raise the cost at charges `u` that are zero at silent names and nowhere below the landed. -/
theorem outputsWithin_cost (silent : ∀ f, Silent f → u f = 0)
    (landed : ∀ f, hoistWeights.call f ≤ u f)
    (out : OutputsWithin (fun e e' => hoistLoops e' ≤ hoistLoops e) (knotWith μ C)) :
    OutputsWithin (fun e e' => cost u e' ≤ cost u e) (knotWith μ C) := fun e sc a run =>
  Nat.le_trans (calm_cost silent (hoisted_calm μ C e sc a run)) <|
    Nat.le_trans (out e sc a run) (cost_mono landed e)

/-- **The instance** at the charges where a slice costs what its copy does. -/
theorem outputsWithin_sliced
    (out : OutputsWithin (fun e e' => hoistLoops e' ≤ hoistLoops e) (knotWith μ C)) :
    OutputsWithin (fun e e' => cost (sliced hoistWeights.call) e' ≤
      cost (sliced hoistWeights.call) e) (knotWith μ C) :=
  outputsWithin_cost sliced_silent sliced_landed out

/-- `a` counts no more codings than `e`, weighs no more, and costs no more at the charges
`sliced hoistWeights.call`. -/
def Kept (C : Contract) (e a : RawExpr) : Prop :=
  (CodingsWithin e a ∧ Within C e a) ∧
    cost (sliced hoistWeights.call) a ≤ cost (sliced hoistWeights.call) e

omit [FreshNames] in
/-- The premise `keep` of `SlicePayment.sliced_noRise`, at `R := Kept C`. -/
theorem Kept.keep : ∀ e a, Kept C e a →
    cost (sliced hoistWeights.call) a ≤ cost (sliced hoistWeights.call) e := fun _ _ h => h.2

/-- **All three relations at once**, under the hypothesis on `hoistLoops`. -/
theorem outputsWithin_kept
    (out : OutputsWithin (fun e e' => hoistLoops e' ≤ hoistLoops e) (knotWith μ C)) :
    OutputsWithin (Kept C) (knotWith μ C) := fun e sc a run =>
  ⟨outputsWithin_codings_weight μ C e sc a run, outputsWithin_sliced out e sc a run⟩

omit [FreshNames] in
/-- `sliced_noRise` takes `Kept.keep`; `RawOpens` stays its premise. -/
example (raw : RawOpens (sliced hoistWeights.call)) :
    LexLift.NoRise (SliceRequest (Kept C)) (SliceGenerated (Kept C))
      (paymentAt (sliced hoistWeights.call)) := SlicePayment.sliced_noRise raw Kept.keep

/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutputsPaymentCharges.calm_cost' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calm_cost
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutputsPaymentCharges.cost_mono' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cost_mono
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutputsPaymentCharges.outputsWithin_cost' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin_cost
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutputsPaymentCharges.outputsWithin_sliced' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin_sliced
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutputsPaymentCharges.outputsWithin_kept' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin_kept

end Solidity.ElabKnotLaws.RankClosed.OutputsPaymentCharges
