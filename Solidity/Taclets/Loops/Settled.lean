import Solidity.Taclets.Common.Settled
import Solidity.Taclets.Loops.Derived1
import Solidity.Taclets.Loops.Derived2
import Solidity.Taclets.Loops.Refuted
import Solidity.Taclets.Loops.RefutedLong

/-! The `Loops` conjunct of `Solidity.Goals.solkeyTacletsDerived`, from the obligations
not derived yet: each hypothesis of `settled_of` is one of them, named after its function.
The rest is derived (`Derived1.lean`, `Derived2.lean`) or refuted (`Refuted.lean`,
`RefutedLong.lean`); the chain follows the order of `problems`, then the `ensures` of
`invariantQuantifiedOverUintPrefix`. -/

namespace Solidity.Taclets.Loops

open Solidity
open scoped Scoped

theorem settled_of
    (invariantCalleeModifierWritesMemory :
      ⊢ Solkey.Taclets.Loops.invariantCalleeModifierWritesMemory.problem)
    (invariantCalleeModifierReadsMemory :
      ⊢ Solkey.Taclets.Loops.invariantCalleeModifierReadsMemory.problem)
    (invariantDoWhileExitsAtBound : ⊢ Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.problem)
    (invariantDoWhileCounter : ⊢ Solkey.Taclets.Loops.invariantDoWhileCounter.problem)
    (invariantDoWhileConditionReadsBodyFlag :
      ⊢ Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.problem)
    (invariantDoWhileBreakInFirstIteration :
      ⊢ Solkey.Taclets.Loops.invariantDoWhileBreakInFirstIteration.problem)
    (invariantReturnLeavesLoop : ⊢ Solkey.Taclets.Loops.invariantReturnLeavesLoop.problem)
    (invariantReturnFromNestedLoop : ⊢ Solkey.Taclets.Loops.invariantReturnFromNestedLoop.problem)
    (invariantDoWhileContinueInFirstIteration :
      ⊢ Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.problem)
    (invariantDoWhileReturn : ⊢ Solkey.Taclets.Loops.invariantDoWhileReturn.problem)
    (invariantInModifier : ⊢ Solkey.Taclets.Loops.invariantInModifier.problem)
    (invariantQuantifiedOverUintPrefix :
      ⊢ spec[Solkey.Taclets.Loops]{invariantQuantifiedOverUintPrefix}) :
    Settled (Solkey.Taclets.Loops.problems ++
      [spec[Solkey.Taclets.Loops]{invariantQuantifiedOverUintPrefix}])
    [Solkey.Taclets.Loops.invariantClosedFormSum.problem,
     Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.problem,
     Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.problem,
     Solkey.Taclets.Loops.unprovableInvariantDiamondBreakPostcondition.problem,
     Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.problem,
     Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.problem,
     Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.problem] :=
  Settled.of_covered
    (by
      simp only [List.forall_mem_cons]
      exact ⟨Solkey.Taclets.Loops.invariantClosedFormSum.refuted,
        Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.refuted,
        Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.refuted,
        Solkey.Taclets.Loops.unprovableInvariantDiamondBreakPostcondition.refuted,
        Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.refuted,
        Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.refuted,
        Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.refuted,
        fun _ h => nomatch h⟩) <|
    .cons_derived Solkey.Taclets.Loops.whileCountsUp.proved <|
    .cons_derived Solkey.Taclets.Loops.whileBodyDeclaresLocal.proved <|
    .cons_derived Solkey.Taclets.Loops.whileBreakLeavesLoop.proved <|
    .cons_derived Solkey.Taclets.Loops.whileContinueSkipsRest.proved <|
    .cons_derived Solkey.Taclets.Loops.forContinueStillUpdates.proved <|
    .cons_derived Solkey.Taclets.Loops.forBreakKeepsCounter.proved <|
    .cons_derived Solkey.Taclets.Loops.doWhileRunsBodyFirst.proved <|
    .cons_derived Solkey.Taclets.Loops.forWritesStorageArray.proved <|
    .cons_derived Solkey.Taclets.Loops.returnLeavesNestedLoops.proved <|
    .cons_derived Solkey.Taclets.Loops.invariantCountsToBound.proved <|
    .cons_derived Solkey.Taclets.Loops.invariantForCountsArrayLength.proved <|
    .cons_refuted (.head _) <|
    .cons_derived Solkey.Taclets.Loops.invariantBreakLeavesInvariantRange.proved <|
    .cons_derived Solkey.Taclets.Loops.invariantForContinueRunsUpdate.proved <|
    .cons_derived Solkey.Taclets.Loops.invariantForBreakSkipsUpdate.proved <|
    .cons_refuted (.tail _ <| .head _) <|
    .cons_refuted (.tail _ <| .tail _ <| .head _) <|
    .cons_derived Solkey.Taclets.Loops.invariantVariantSkipsBreakIteration.proved <|
    .cons_refuted (.tail _ <| .tail _ <| .tail _ <| .tail _ <| .tail _ <| .head _) <|
    .cons_refuted (.tail _ <| .tail _ <| .tail _ <| .tail _ <| .tail _ <| .tail _ <| .head _) <|
    .cons_refuted (.tail _ <| .tail _ <| .tail _ <| .head _) <|
    .cons_refuted (.tail _ <| .tail _ <| .tail _ <| .tail _ <| .head _) <|
    .cons_derived Solkey.Taclets.Loops.invariantOverStorageWrites.proved <|
    .cons_derived Solkey.Taclets.Loops.invariantQuantifiedOverPrefix.proved <|
    .cons_derived invariantCalleeModifierWritesMemory <|
    .cons_derived invariantCalleeModifierReadsMemory <|
    .cons_derived invariantDoWhileExitsAtBound <|
    .cons_derived invariantDoWhileCounter <|
    .cons_derived invariantDoWhileConditionReadsBodyFlag <|
    .cons_derived invariantDoWhileBreakInFirstIteration <|
    .cons_derived invariantReturnLeavesLoop <|
    .cons_derived invariantReturnFromNestedLoop <|
    .cons_derived invariantDoWhileContinueInFirstIteration <|
    .cons_derived invariantDoWhileReturn <|
    .cons_derived Solkey.Taclets.Loops.invariantInInternalHelper.proved <|
    .cons_derived Solkey.Taclets.Loops.invariantPureCallKeepsStorage.proved <|
    .cons_derived Solkey.Taclets.Loops.invariantViewCallKeepsStorage.proved <|
    .cons_derived invariantInModifier <|
    .cons_derived invariantQuantifiedOverUintPrefix <|
    .nil

/--
info: 'Solidity.Taclets.Loops.settled_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms settled_of

end Solidity.Taclets.Loops
