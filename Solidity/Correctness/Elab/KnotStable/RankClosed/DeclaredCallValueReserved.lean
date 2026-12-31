import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential

/-!
# The declared call-value route at the reserved rank

The seven landed comparisons transfer to `FreshCallValue.refined C` at the
`.callRet` parent. `DispatchReserve.pair_callValue` supplies both reserved
comparisons at those sites, including captured calls at arbitrary fresh names
and memory chains ending in revert or panic revert.

`declaredCallValue` supplies the declared route for item (4) of
`et3r-rank-open-discharge`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueReserved
open Semantics ElabV2 CallArm
open StatementLexLift (pair)
open RankPotential.LexLift (callValueBounds_imp)

/-- The guarded declared-name route at the nested rank with both dispatch reserves
and the refined potential. -/
theorem declaredCallValue [FreshNames] (C : Contract) :
    RankCompose.DeclaredCallValue C
      (pair (pair (DispatchReserve.value DispatchReserve.leading)
        (DispatchReserve.value DispatchReserve.payment)) (FreshCallValue.refined C)) :=
  declaredCallValue_of_bounds C fun h rest res w rn sf sc declared => by
    have plain : ¬ RefinedPotential.Exceptional
        (.callRet callValueName (h :: rest) res w false false rn sf) sc := by
      rintro ⟨_, _, eq | ⟨_, eq, _⟩⟩ <;> cases eq
    have trailing : CallValueBounds C (FreshCallValue.refined C) sc h rest res w rn
        (FreshCallValue.refined C (.callRet callValueName (h :: rest) res w false false rn sf) sc) :=
      callValueBounds_imp (fun _ low => RefinedPotential.transfer plain low)
        (DeclaredCallValue.callValueBounds C h rest res w rn sf sc declared)
    obtain ⟨leadingPays, paymentPays⟩ :=
      (DispatchReserve.final_pays (K := DispatchReserve.Callable) sc callValueName).1
    exact DispatchReserve.pair_callValue leadingPays paymentPays trailing

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueReserved.declaredCallValue' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declaredCallValue

end Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueReserved
