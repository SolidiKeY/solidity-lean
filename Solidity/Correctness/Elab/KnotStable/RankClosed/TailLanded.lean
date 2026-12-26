import Solidity.Correctness.Elab.KnotStable.RankClosed.TailClauses
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings

/-! # The call tail at the landed potential

For every contract `C`, at `RankPotential.potential C`:

* `valueCall_late`: a call through a function value is not `RankPotential.Early`.
* `landed_boundsV2`: `CallTailBoundsV2 C (Within C) (potential C)`, from `potential_tailBounds`.
  Version 1, `CallTailBounds`, is false there (`TailClauses.no_callTailBounds`).
* `landed_tail`: the statement of `RankCompose.OpenRoutes.tail` at `potential C`, for the measured
  knot of that potential, with no hypothesis on the potential or on hoisted outputs left.
* `landed_lex_tail`: the same at the pair of a first component `g` in `Nat` and `potential C`, for
  the measured knot of the pair, given that `g` rises at no request of the call tail.

No first component is chosen and no potential is defined. The other routes of `OpenRoutes` are not
treated, and `Solidity.Goals.elabKernelTotal` is not proved. -/
namespace Solidity.ElabKnotLaws.RankClosed.TailLanded
open Semantics ElabV2 ElabAgree ElabAgree.HoistCallTailDecreases ElabAgree.HoistConditional
  RankPotential CallArm TailLexLift OutputCodings

variable {C : Contract} {sc : ElabScope} {f : String} {args : List RawExpr}

/-- **A call through a function value is not `Early`**: through the reserved name by
`late_callValue`, through a local name by `late_local`. -/
theorem valueCall_late {h : RawExpr} {rest : List RawExpr} (v : ValueCall C sc f args h rest) :
    ¬ Early f args := by
  have ⟨⟨generic, literal, later⟩, unselected, _⟩ := v.dispatched
  rcases v.callee with ⟨rfl, _⟩ | ⟨undeclared, _, _⟩
  · exact TailClauses.late_callValue args
  · exact TailClauses.late_local undeclared generic literal later unselected

/-- **The bounds of the call tail, version 2, hold at the landed potential.** `valueResult` and
`dispatchTree` use `valueCall_late`; `declaredResult` has its callee in scope. -/
theorem landed_boundsV2 (C : Contract) : CallTailBoundsV2 C (Within C) (potential C) :=
  have b := potential_tailBounds C
  { conversion := fun sc f a i _ _ r => b.argument sc f [a] a i List.mem_cons_self r
    argument := fun sc f args a i _ _ ha r => b.argument sc f args a i ha r
    lateCopy := fun sc f args T y x _ _ _ _ => b.lateCopy sc f args T y x
    declaredResult := fun sc f args args' res w resNew _ _ known prepared count _ =>
      b.callRet sc f args args' res w resNew prepared (fun _ => known) fun _ => count
    valueResult := fun sc f args _ _ x w v =>
      b.callRet sc f args args (some x) w true (fun _ h => .inl h)
        (fun early => absurd early (valueCall_late v)) fun _ => Nat.le_refl _
    structCapture := fun sc f args m n y _ _ _ hm =>
      b.structCapture sc f args m.2 n m.1 y (List.of_mem_zip hm).2
    structWrite := fun sc f args values x s _ hv hs =>
      b.structWrite sc f args values x s (hv.imp And.right And.right) hs
    base := fun sc b' i _ r => b.argument sc _ _ _ i List.mem_cons_self
      (.operand (e := .field b' "push") List.mem_cons_self r)
    push := fun sc b' b'' T x _ h => b.push sc b' b'' T x h
    redirect := fun sc g rest _ h => b.redirect sc g rest h
    dispatchCapture := fun sc f args h rest v => b.dispatchCapture sc f args h rest v.callee
    dispatchTree := fun sc f args h rest v tag dst ys cands ht hn hc hd =>
      b.dispatchTree sc f args h rest v.callee (valueCall_late v) tag dst _ ys cands ht hn hc hd
        (by split <;> simp [panicRevert]) }

variable [FreshNames]

/-- **The call tail decreases at the landed potential**: the statement of
`RankCompose.OpenRoutes.tail` at `potential C`, for the measured knot of that potential. Its
hoisted outputs respect `Within C` by `outputsWithin_knotWith`. -/
theorem landed_tail (C : Contract) :
    ∀ f args sc st memo, Conversion.dedicated f args = false →
      (RawExpr.call f args).bytesLit? = none →
      (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false →
      CallTailBelow (ElabV3.weightedRank C (potential C))
        (ElabV3.weightedRank C (potential C) (.hoist (.call f args)) sc)
        (knotWith (ElabV3.weightedRank C (potential C)) C) f args sc st memo :=
  callTailBelow_of_outputsV2 (landed_boundsV2 C) _
    fun e sc st memo out st' memo' run =>
      outputsWithin_knotWith _ C e sc out ⟨st, memo, st', memo', run⟩

/-- **The call tail decreases at the pair of `g` and the landed potential**: the statement of
`RankCompose.OpenRoutes.tail` there, for the measured knot of the pair. The one hypothesis, `le`,
is that `g` rises at no request of the call tail, where hoisted outputs raise neither the count of
codings nor the weight (`outputsWithin_codings_weight`). It is not proved here for any `g`: plan
step `et3r-rank-closed-tail` discharges it at the final potential. -/
theorem landed_lex_tail (C : Contract) (g : Call → ElabScope → Nat)
    (le : ∀ sc f args i,
      TailRequest C (fun e e' => CodingsWithin e e' ∧ Within C e e') sc f args i →
        g i sc ≤ g (.hoist (.call f args)) sc) :
    ∀ f args sc st memo, Conversion.dedicated f args = false →
      (RawExpr.call f args).bytesLit? = none →
      (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false →
      CallTailBelow (ElabV3.weightedRank C (pair g (potential C)))
        (ElabV3.weightedRank C (pair g (potential C)) (.hoist (.call f args)) sc)
        (knotWith (ElabV3.weightedRank C (pair g (potential C))) C) f args sc st memo :=
  callTailBelow_of_outputsV2
    (boundsV2_of_le (boundsV2_mono (fun _ _ => And.right) (landed_boundsV2 C)) le) _
    fun e sc st memo out st' memo' run =>
      outputsWithin_codings_weight _ C e sc out ⟨st, memo, st', memo', run⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailLanded.landed_boundsV2' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_boundsV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailLanded.landed_tail' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_tail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailLanded.landed_lex_tail' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_lex_tail

end Solidity.ElabKnotLaws.RankClosed.TailLanded
