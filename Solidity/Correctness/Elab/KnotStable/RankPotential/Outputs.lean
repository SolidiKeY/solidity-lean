import Solidity.Correctness.Elab.KnotStable.RankPotential.Outputs.Calls
import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Bounds

/-!
# Hoisting never raises the weight of an expression

`Lighter C e e'` says that `e'` weighs no more than `e` (`RankPotential.weight`).
Every successful hoisting run returns a `Lighter` expression, at every
constructor: no arm needs a larger weight or a weaker relation.

* `outputsWithin_layer`: one layer, for a knot whose own `.hoist` results are `Lighter`.
* `outputsWithin_knotWith`: the measured knot, for every well-founded rank with
  a decidable relation. No property of the rank is used: a request that is not
  below its caller fails, so it returns nothing to bound.

These give the `OutputsWithin` premise of `hoistEntryBelow_structural` and
`callEntry_below` at `R := Lighter C`. They bound expressions only; no potential
is defined, no decrease is proved, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabControlProof ElabAgree ElabAgree.HoistBuiltinDecreases

/-- `e'` weighs no more than `e`. -/
def Lighter (C : Contract) (e e' : RawExpr) : Prop := weight C e' ≤ weight C e

variable {C : Contract} [FreshNames] {k : DecodeKnot C}

-- Keep the large producers folded while record projections are compared.
attribute [local irreducible] fnMemoryDispatchWith abiEncodeWith

/-- The arm that `knotF` runs at an expression, over the hoister of `callBodyRec C k`. -/
private theorem arm_weighs (rec : ∀ a, Weighs C (weight C a) ((callBodyRec C k).hoist a))
    (e : RawExpr) : Weighs C (weight C e) (knotF C k (.hoist e)) := by
  change Weighs C (weight C e) (hoistWith C (callBodyRec C k) e)
  by_cases call : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := call
    exact call_weighs rec
      (fun std strs xs marks sel sc st memo out st' memo' run =>
        encode_result_name C _ std strs xs marks sel sc st st' memo memo' out run)
      (fun h ty xs => memory_dispatch_result_name C _ h ty xs) f args
  · exact structural_weighs rfl rfl e (fun f args h => call ⟨f, args, h⟩) fun a _ => rec a

/-- The structural hoister around `k` is bounded where `k` is. -/
private theorem rec_weighs (hk : ∀ e, Weighs C (weight C e) (k (.hoist e))) (e : RawExpr) :
    Weighs C (weight C e) ((callBodyRec C k).hoist e) := by
  rw [HoistConditional.structural_entry]
  split
  · exact hk _
  · rename_i noncall
    refine structural_weighs (rc := callBodyRec C k) rfl rfl e (fun f args h => noncall f args h)
      fun a ha => ?_
    by_cases call : ∃ f args, a = .call f args
    · obtain ⟨f, args, rfl⟩ := call
      rw [HoistConditional.structural_entry]
      exact hk _
    · have := ha.resolve_right call
      exact rec_weighs hk a
termination_by e.nodes

/-- **One layer**: where the knot's own hoisted values are `Lighter`, so is
every value of the hoister that the production arms run around it. -/
theorem outputsWithin_layer (hk : ∀ e sc v, Out sc (k (.hoist e)) v → Lighter C e v.2) :
    OutputsWithin (Lighter C) k := fun e sc v ⟨st, memo, st', memo', run⟩ =>
  rec_weighs (fun e sc st memo v st' memo' run => hk e sc v ⟨st, memo, st', memo', run⟩)
    e sc st memo v st' memo' run

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- **The measured knot**: hoisting through `knotWith μ C` returns an expression
that weighs no more than its input, for every rank `μ`. -/
theorem knotWith_hoist_lighter (μ : ElabV2.Call → ElabScope → α) (C : Contract) (e : RawExpr)
    (sc : ElabScope) (v : SProg C × RawExpr) (run : Out sc (knotWith μ C (.hoist e)) v) :
    Lighter C e v.2 := by
  let Q : (i : ElabV2.Call) → ElabScope → ECtx × Nat → ElabV2.Call.Res C i → ECtx × Nat → Prop :=
    fun i _ _ out _ => match i, out with
      | .hoist e, out => weight C out.2 ≤ weight C e
      | .stmt _, _ | .callRet .., _ => True
  have kept (K : DecodeKnot C) (hK : ElabV2.Sat Q K) : ElabV2.Sat Q (knotF C K) := by
    intro i sc st out st' memo memo' run
    cases i with
    | hoist e =>
      exact arm_weighs (rec_weighs fun e sc st memo out st' memo' run =>
        hK (.hoist e) sc st out st' memo memo' run) e sc st memo out st' memo' run
    | stmt | callRet => trivial
  obtain ⟨st, memo, st', memo', run⟩ := run
  exact ElabV2.fix_induction (μ := μ) Q kept (.hoist e) sc st v st' memo memo' run

/-- **`OutputsWithin` at every measured knot**, the premise of the Hoist arm. -/
theorem outputsWithin_knotWith (μ : ElabV2.Call → ElabScope → α) (C : Contract) :
    OutputsWithin (Lighter C) (knotWith μ C) :=
  outputsWithin_layer (knotWith_hoist_lighter μ C)

end Solidity.ElabKnotLaws.RankPotential
