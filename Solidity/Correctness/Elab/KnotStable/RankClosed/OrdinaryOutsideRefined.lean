import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedOrdinaryOutside
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential

/-!
# Ordinary Outside cut agreement at the refined potential

`nested_cut_agree` lifts the landed agreement to `FreshCallValue.refined C` with the same
leading count, payment and eight shape bounds. The refined cut keeps every callback kept by
the landed cut, so both knots give the same result after the landed cut.
-/
namespace Solidity.ElabKnotLaws.RankClosed.OrdinaryOutsideRefined
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional RankPotential RankCompose
open StatementLexLift (pair rel_iff)
open NestedOrdinaryOutside (Shapes NestedLow)

/-- The ordinary Outside call agrees with its refined cut at any knot, given the landed bounds on
`Shapes` at the leading count and payment. -/
theorem nested_cut_agree {C : Contract} {sc : ElabScope} {f : String} {args : List RawExpr}
    {res : Option (Var × PrimTy)} {w : Nat} {t rn sf : Bool} {c m : Call → ElabScope → Nat}
    [FreshNames] (k : DecodeKnot C) (h : Outside sc f false) (hf : f ≠ callValueName)
    (keep : Shapes C sc f args res (NestedLow c m sc (c (.callRet f args res w t false rn sf) sc)
      (m (.callRet f args res w t false rn sf) sc))) :
    let μ := ElabV3.weightedRank C (pair (pair c m) (FreshCallValue.refined C))
    Agree sc (knotF C k (.callRet f args res w t false rn sf))
      (knotF C (cut μ (μ (.callRet f args res w t false rn sf) sc) k)
        (.callRet f args res w t false rn sf)) := by
  intro μ st memo
  let parent := Call.callRet f args res w t false rn sf
  have plain : ¬ RefinedPotential.Exceptional parent sc := by
    dsimp only [parent]
    rintro ⟨_, _, eq | ⟨_, eq, _⟩⟩ <;> cases eq
  have landed (k' : DecodeKnot C) :=
    NestedOrdinaryOutside.nested_cut_agree (w := w) (t := t) (rn := rn) (sf := sf) k' h hf keep st memo
  refine (landed k).trans (.trans ?_ (landed (cut μ (μ parent sc) k)).symm)
  refine congrArg (fun k' => knotF C k' parent sc st memo) ?_
  refine cut_congr fun i sc' low => (if_pos (Prod.lex_def.mpr ?_)).symm
  exact (Prod.lex_def.mp low).imp_right fun ⟨depth, inner⟩ =>
    ⟨depth, rel_iff.mpr ((rel_iff.mp inner).imp_right fun ⟨leading, trailing⟩ =>
      ⟨leading, RefinedPotential.transfer plain trailing⟩)⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.OrdinaryOutsideRefined.nested_cut_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_cut_agree

end Solidity.ElabKnotLaws.RankClosed.OrdinaryOutsideRefined
