import Solidity.Correctness.Elab.KnotStable.RankClosed.TailClauses
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift
import Solidity.Correctness.Elab.KnotStable.RankPotential.Outputs

/-! # The call tail at the landed potential, under any first component

For every contract `C`, with `potential C` and `Within C` of `RankPotential`:

* `tail_boundsV2`: `CallTailBoundsV2 C (Within C) (potential C)`, in full. No field needs another
  component. A `ValueCall` is not `Early` (`valueCall_late`), which `potential_tailBounds` asks at
  `valueResult` and `dispatchTree`.
* `pair_boundsV2`: the bounds at `pair g (potential C)`, for every first component `g` and every
  output relation `R` contained in `Within C`, from the hypothesis `steady`: `g` drops or stays
  equal at every `TailRequest C R`. `pair_boundsV2_of_le` is the form for `g` in `Nat`.
* `pair_tail`: the statement of the field `RankCompose.OpenRoutes.tail` at that
  pair, for every knot that meets the hypothesis `outputs`: its hoisted values lie in `R`.
* `potential_tail`: that statement at `potential C` alone, under `outputs` only;
  `potential_tail_knotWith` is the case of the knot measured by `potential C`, with no hypothesis.

**Who discharges the hypotheses.** Both are for the plan step `et3r-rank-open-discharge`:

* `steady`, for the first component that `et3r-rank-potential-bounds-rest` chooses, from the
  per-field results of `et3r-rank-closed-tail-codings`;
* `outputs`, at the knot measured by the pair, from the landed output theorems
  (`RankPotential.outputsWithin_knotWith`, `OutputCodings.outputsWithin_codings_weight`).

No first component is chosen here. The other fields of `OpenRoutes` and the statement arm are not
treated, and `Solidity.Goals.elabKernelTotal` is not proved. -/
namespace Solidity.ElabKnotLaws.RankClosed.Tail
open Semantics ElabV2 ElabAgree ElabAgree.HoistCallTailDecreases
  ElabAgree.HoistConditional RankPotential TailClauses TailLexLift
open ElabAgree.HoistBuiltinDecreases (OutputsWithin)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope} {f : String}
  {args : List RawExpr} {α : Type} [WellFoundedRelation α]

/-- **A call of a function value is not `Early`**: it goes through the reserved name, or through
an undeclared name that production does not answer before the tail. -/
theorem valueCall_late {h : RawExpr} {rest : List RawExpr} (v : ValueCall C sc f args h rest) :
    ¬ Early f args := by
  obtain ⟨⟨⟨generic, literal, later⟩, unselected, _⟩, callee, _⟩ := v
  rcases callee with ⟨rfl, _⟩ | ⟨undeclared, _⟩
  · exact late_callValue args
  · exact late_local undeclared generic literal later unselected

/-- **The inequalities of the call tail hold at the landed potential**, all twelve, in every
contract. -/
theorem tail_boundsV2 (C : Contract) : CallTailBoundsV2 C (Within C) (potential C) :=
  have b := potential_tailBounds C
  { conversion := fun sc f a i _ _ r => b.argument sc f [a] a i List.mem_cons_self r
    argument := fun sc f args a i _ _ ha r => b.argument sc f args a i ha r
    lateCopy := fun sc f args T y x _ _ _ _ => b.lateCopy sc f args T y x
    declaredResult := fun sc f args args' res w resNew _ _ declared prepared length _ =>
      b.callRet sc f args args' res w resNew prepared (fun _ => declared) fun _ => length
    valueResult := fun sc f args _ _ x w v =>
      b.callRet sc f args args (some x) w true (fun _ h => .inl h)
        (fun early => absurd early (valueCall_late v)) fun _ => Nat.le_refl _
    structCapture := fun sc f args m n y _ _ _ hm =>
      b.structCapture sc f args m.2 n m.1 y (List.of_mem_zip hm).2
    structWrite := fun sc f args values x s _ hv hs =>
      b.structWrite sc f args values x s (hv.imp And.right And.right) hs
    base := fun sc e i _ r => b.argument sc _ _ _ i List.mem_cons_self
      (.operand (e := .field e "push") List.mem_cons_self r)
    push := fun sc e e' T x _ h => b.push sc e e' T x h
    redirect := fun sc g rest _ h => b.redirect sc g rest h
    dispatchCapture := fun sc f args h rest v => b.dispatchCapture sc f args h rest v.callee
    dispatchTree := fun sc f args h rest v tag dst ys cands ht hn hc hd =>
      b.dispatchTree sc f args h rest v.callee (valueCall_late v) tag dst _ ys cands ht hn hc hd
        (by split <;> simp [CallArm.panicRevert]) }

/-- **The inequalities of the call tail at the pair**, for any first component `g` and any output
relation `R` within `Within C`.

`steady` is open here. `et3r-rank-open-discharge` discharges it for the first component that
`et3r-rank-potential-bounds-rest` chooses, from the per-field results of
`et3r-rank-closed-tail-codings`. -/
theorem pair_boundsV2 {g : Call → ElabScope → α} (sub : ∀ e e', R e e' → Within C e e')
    (steady : ∀ sc f args i, TailRequest C R sc f args i →
      Lowers g sc f args i ∨ g i sc = g (.hoist (.call f args)) sc) :
    CallTailBoundsV2 C R (pair g (potential C)) :=
  boundsV2_of_steady (boundsV2_mono sub (tail_boundsV2 C)) steady

/-- `pair_boundsV2` for a first component in `Nat`: `steady` is one inequality per request,
discharged as there. -/
theorem pair_boundsV2_of_le {g : Call → ElabScope → Nat} (sub : ∀ e e', R e e' → Within C e e')
    (steady : ∀ sc f args i, TailRequest C R sc f args i →
      g i sc ≤ g (.hoist (.call f args)) sc) :
    CallTailBoundsV2 C R (pair g (potential C)) :=
  boundsV2_of_le (boundsV2_mono sub (tail_boundsV2 C)) steady

/-! ## The route -/

variable [FreshNames]

/-- **The field `RankCompose.OpenRoutes.tail` at the pair**, for every knot whose hoisted values
lie in `R`.

`steady` is discharged as in `pair_boundsV2`. `et3r-rank-open-discharge` discharges `outputs` at
the knot measured by the pair from the landed output theorems. For `g` in `Nat`,
`Nat.lt_or_eq_of_le` turns the inequality of `pair_boundsV2_of_le` into `steady`. -/
theorem pair_tail {g : Call → ElabScope → α} (sub : ∀ e e', R e e' → Within C e e')
    (steady : ∀ sc f args i, TailRequest C R sc f args i →
      Lowers g sc f args i ∨ g i sc = g (.hoist (.call f args)) sc)
    (k : DecodeKnot C) (outputs : OutputsWithin R k) :
    ∀ f args sc st memo, Conversion.dedicated f args = false →
      (RawExpr.call f args).bytesLit? = none →
      (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false →
      CallTailBelow (ElabV3.weightedRank C (pair g (potential C)))
        (ElabV3.weightedRank C (pair g (potential C)) (.hoist (.call f args)) sc)
        k f args sc st memo :=
  lexCallTailBelow (lexTailBounds_iff.mpr (pair_boundsV2 sub steady)) k
    fun e sc st m v st' m' run => outputs e sc v ⟨st, m, st', m', run⟩

/-- **The field `RankCompose.OpenRoutes.tail` at the landed potential alone**, for every knot
whose hoisted values weigh no more than their sources. -/
theorem potential_tail (k : DecodeKnot C) (outputs : OutputsWithin (Within C) k) :
    ∀ f args sc st memo, Conversion.dedicated f args = false →
      (RawExpr.call f args).bytesLit? = none →
      (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false →
      CallTailBelow (ElabV3.weightedRank C (potential C))
        (ElabV3.weightedRank C (potential C) (.hoist (.call f args)) sc) k f args sc st memo :=
  callTailBelow_of_outputsV2 (tail_boundsV2 C) k
    fun e sc st m v st' m' run => outputs e sc v ⟨st, m, st', m', run⟩

/-- `potential_tail` at the knot measured by the landed potential, with no hypothesis. -/
theorem potential_tail_knotWith (C : Contract) :
    ∀ f args sc st memo, Conversion.dedicated f args = false →
      (RawExpr.call f args).bytesLit? = none →
      (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false →
      CallTailBelow (ElabV3.weightedRank C (potential C))
        (ElabV3.weightedRank C (potential C) (.hoist (.call f args)) sc)
        (knotWith (ElabV3.weightedRank C (potential C)) C) f args sc st memo :=
  potential_tail _ (outputsWithin_knotWith _ C)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.Tail.pair_tail' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_tail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.Tail.potential_tail_knotWith' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms potential_tail_knotWith

end Solidity.ElabKnotLaws.RankClosed.Tail
