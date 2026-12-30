import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve

/-!
# Ordinary Outside comparisons at the raised rank

`shapes` supplies the eight comparisons for `OrdinaryOutsideRefined.nested_cut_agree`.
Both components pay for the dispatch in its reader scope, including the capture
and candidate statements, both memory failure forms, and the guarded selector chain.
-/
namespace Solidity.ElabKnotLaws.RankClosed.OrdinaryOutsideReserve
open Semantics ElabV2
open RankCompose (Outside)
open DispatchReserve (value raised final_pays dispatch_noRise)
open NestedOrdinaryOutside (Shapes NestedLow nested_of_leading)

/-- The leading count with the raised reserve of one. -/
noncomputable abbrev leading (K : String → Prop) : Call → ElabScope → Nat :=
  value (raised K 1 LeadingCount.lead .leading)

/-- The sliced loop payment with the raised reserve of three. -/
noncomputable abbrev payment (K : String → Prop) : Call → ElabScope → Nat :=
  value (raised K 3 (fun _ => SlicePayment.sliced LoopPayment.hoistWeights.call) .payment)

/-- The eight nested comparisons at an ordinary Outside parent. For each shape, the proof uses
non-rise of both raised components with the same reserve set in the reader scope. -/
theorem shapes {K : String → Prop} {C : Contract} {sc : ElabScope} {f : String}
    {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {t rn sf : Bool}
    [FreshNames] (_outside : Outside sc f false) (_ordinary : f ≠ callValueName) :
    Shapes C sc f args res (NestedLow (leading K) (payment K) sc
      (leading K (.callRet f args res w t false rn sf) sc)
      (payment K (.callRet f args res w t false rn sf) sc)) :=
  let paid := (final_pays (K := K) sc f).2
  nested_of_leading (dispatch_noRise paid.1) (dispatch_noRise paid.2)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.OrdinaryOutsideReserve.shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shapes

end Solidity.ElabKnotLaws.RankClosed.OrdinaryOutsideReserve
