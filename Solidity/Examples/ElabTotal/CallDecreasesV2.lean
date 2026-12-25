import Solidity.Correctness.Elab.KnotStable.CallDecreasesV2
import Solidity.Examples.ElabTotal.HoistBuiltinDecreases

/-! The Call arm's reserves at a potential in `Nat × Nat`, ordered lexicographically.

A check that the statements fit together: the reserves and every other open part
are hypotheses, and no potential that meets them is given. -/
namespace Solidity.Examples.ElabTotal.CallDecreasesV2
open Solidity Semantics ElabV2 ElabAgree ElabKnotLaws ElabKnotLaws.RankCompose

/-- The order found for `Nat × Nat` is the lexicographic one. -/
example (a b : Nat × Nat) :
    WellFoundedRelation.rel a b ↔ a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2 :=
  Prod.lex_def

/-- The hypothesis `dispatch` of `elabKernelTotal_of_open_guarded` for a
potential in `Nat × Nat`, from its reserves. -/
theorem pair_dispatch (p : Contract → Call → ElabScope → Nat × Nat)
    (reserve : ∀ [FreshNames] (C : Contract) f args res w t c rn sf sc, Outside sc f c →
      CallArm.CallBoundsV2 C (p C) sc f args res w rn
        (p C (.callRet f args res w t c rn sf) sc)) :
    ∀ [FreshNames] (C : Contract) f args res w t c rn sf sc, Outside sc f c →
      CallArm.ReachedDecreases C (p C) (knotWith (ElabV3.weightedRank C (p C)) C) sc
        f args res w t c rn sf :=
  fun C => reached_of_reservesV2 (reserve C)

/-- **Conditional**: the composition accepts it. None of the hypotheses below is proved. -/
example (p : Contract → Call → ElabScope → Nat × Nat)
    (R : ∀ [FreshNames], Contract → RawExpr → RawExpr → Prop)
    (parts : ∀ [FreshNames] (C : Contract), RankOpen C (R C) (p C))
    (reserve : ∀ [FreshNames] (C : Contract) f args res w t c rn sf sc, Outside sc f c →
      CallArm.CallBoundsV2 C (p C) sc f args res w rn
        (p C (.callRet f args res w t c rn sf) sc))
    (declared : ∀ [FreshNames] (C : Contract), DeclaredCallValue C (p C))
    (record : ∀ [FreshNames] (C : Contract),
      elabRec C () = elabRecV2 (ElabV3.weightedRank C (p C)) C ())
    (call : ∀ [FreshNames] (C : Contract) f args res resW targets ctor resNew selfFrame,
      elabCallRet C f args res resW targets ctor resNew selfFrame =
        elabCallRetV2 (ElabV3.weightedRank C (p C)) C
          f args res resW targets ctor resNew selfFrame) :
    Goals.elabKernelTotal :=
  elabKernelTotal_of_open_guarded HoistBuiltinDecreases.layered_trans p R parts
    (pair_dispatch p reserve)
    declared record call

end Solidity.Examples.ElabTotal.CallDecreasesV2
