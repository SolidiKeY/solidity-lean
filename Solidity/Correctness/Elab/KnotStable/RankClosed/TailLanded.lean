import Solidity.Correctness.Elab.KnotStable.RankClosed.Tail
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings

/-! # The call tail at a pair with the landed potential, for its measured knot

`Tail.pair_tail` leaves two hypotheses open. `landed_lex_tail` discharges the one on hoisted
outputs, for a first component `g` in `Nat` and the knot measured by `pair g (potential C)`. What
is left is that `g` rises at no request of the call tail.

The bounds at `potential C` alone and the route there are `Tail.tail_boundsV2` and
`Tail.potential_tail_knotWith`. No first component is chosen here, the other routes of
`RankCompose.OpenRoutes` are not treated, and `Solidity.Goals.elabKernelTotal` is not proved. -/
namespace Solidity.ElabKnotLaws.RankClosed.TailLanded
open Semantics ElabV2 ElabAgree ElabAgree.HoistConditional RankPotential TailLexLift
  OutputCodings

variable [FreshNames]

/-- **The call tail decreases at the pair of `g` and the landed potential**: the statement of
`RankCompose.OpenRoutes.tail` there, for the measured knot of the pair. The one hypothesis, `le`,
is that `g` rises at no request of the call tail, where hoisted outputs raise neither the count of
codings nor the weight (`outputsWithin_codings_weight`). It is not proved here for any `g`.

`g` is one count in `Nat`, and `R` is fixed. The first component planned for the final rank is a
pair (`LeadingCount`), and `LeadingCount.tail_le` bounds its count under another condition on outputs.
There `et3r-rank-open-discharge` uses `Tail.pair_tail`, with its own `steady` and `outputs`. -/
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
  Tail.pair_tail (fun _ _ => And.right)
    (fun sc f args i r => Nat.lt_or_eq_of_le (le sc f args i r)) _
    (outputsWithin_codings_weight _ C)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailLanded.landed_lex_tail' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_lex_tail

end Solidity.ElabKnotLaws.RankClosed.TailLanded
