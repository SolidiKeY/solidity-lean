import Solidity.Goals.SolkeyTaclets
import Solidity.Taclets.Calls.Derived1
import Solidity.Taclets.Calls.Refuted
import Solidity.Taclets.EvaluationOrder.Derived1
import Solidity.Taclets.Expressions.Derived1
import Solidity.Taclets.Expressions.Refuted
import Solidity.Taclets.Loops.Derived1
import Solidity.Taclets.Loops.Refuted
import Solidity.Taclets.Loops.RefutedLong
import Solidity.Taclets.Memory.Derived1
import Solidity.Taclets.Memory.Refuted
import Solidity.Taclets.Modifiers.Derived
import Solidity.Taclets.NestedArrays.Derived
import Solidity.Taclets.Payments.Derived
import Solidity.Taclets.Remaining.ZeroPowerRefuted
import Solidity.Taclets.RequireAssert.Settled
import Solidity.Taclets.Storage.Derived1
import Solidity.Taclets.StorageArrays.Derived5

/-!
# `solkeyTacletsDerived` is not empty

The goal (`Solidity/Goals/SolkeyTaclets.lean`) says `Settled obls refuted` of eleven imported
files: each refuted entry is not derivable and each obligation is refuted or derivable.  Empty
lists would settle it for nothing, and so would the filler `true` that `f.problem` falls back on
(`N.problems.getD i true`) when `f` has no entry.  No list is
empty, and every function named here has its entry:

* `obligation_counts`: every file has obligations, 753 in all;
* `derived_witnesses`: every file has a named function whose entry is in the list and derived;
* `refuted_are_obligations`, `refuted_witnesses`: the thirteen refuted entries are obligations
  of their files, and none is derivable;
* `wrong_not_derivable`: `testSimpleAssert` asserting `43` for `42` is not derivable, although
  the imported one (`right_eq_imported`) is; `Settled` rejects the wrong one as an obligation
  (`wrong_not_settled`), a refuted function not listed as refuted (`unlisted_not_settled`) and
  a derived function listed as refuted (`mislisted_not_settled`).

The goal itself is neither proved nor assumed here, and its `spec[N]{f}` obligations get no
witness.
-/

namespace Solidity.Examples.NonVacuity.SolkeyTacletsGoal

open Solidity Solidity.Taclets
open scoped Scoped

/-! ## The lists are not empty -/

/-- The length of each imported `N.problems`, in the order of the goal. -/
theorem obligation_counts :
    Solkey.Taclets.Calls.problems.length = 65 ∧
    Solkey.Taclets.EvaluationOrder.problems.length = 56 ∧
    Solkey.Taclets.Expressions.problems.length = 111 ∧
    Solkey.Taclets.Loops.problems.length = 38 ∧
    Solkey.Taclets.Memory.problems.length = 123 ∧
    Solkey.Taclets.Modifiers.problems.length = 14 ∧
    Solkey.Taclets.NestedArrays.problems.length = 17 ∧
    Solkey.Taclets.Payments.problems.length = 16 ∧
    Solkey.Taclets.RequireAssert.problems.length = 15 ∧
    Solkey.Taclets.Storage.problems.length = 118 ∧
    Solkey.Taclets.StorageArrays.problems.length = 180 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Concrete obligations meet both sides of `Settled` -/

/-- In each file, a named function's obligation is an entry of the list and is derived. -/
theorem derived_witnesses :
    (Solkey.Taclets.Calls.indexParameter.problem ∈ Solkey.Taclets.Calls.problems ∧
      (⊢ Solkey.Taclets.Calls.indexParameter.problem)) ∧
    (Solkey.Taclets.EvaluationOrder.testMemoryEvaluationOrder.problem ∈ Solkey.Taclets.EvaluationOrder.problems ∧
      (⊢ Solkey.Taclets.EvaluationOrder.testMemoryEvaluationOrder.problem)) ∧
    (Solkey.Taclets.Expressions.additionBothStorage.problem ∈ Solkey.Taclets.Expressions.problems ∧
      (⊢ Solkey.Taclets.Expressions.additionBothStorage.problem)) ∧
    (Solkey.Taclets.Loops.whileCountsUp.problem ∈ Solkey.Taclets.Loops.problems ∧
      (⊢ Solkey.Taclets.Loops.whileCountsUp.problem)) ∧
    (Solkey.Taclets.Memory.memoryWriteFromStoragePath.problem ∈ Solkey.Taclets.Memory.problems ∧
      (⊢ Solkey.Taclets.Memory.memoryWriteFromStoragePath.problem)) ∧
    (Solkey.Taclets.Modifiers.modifierCallsInternalFunction.problem ∈ Solkey.Taclets.Modifiers.problems ∧
      (⊢ Solkey.Taclets.Modifiers.modifierCallsInternalFunction.problem)) ∧
    (Solkey.Taclets.NestedArrays.dynamicMatrixMemoryToStorageIsDeep.problem ∈ Solkey.Taclets.NestedArrays.problems ∧
      (⊢ Solkey.Taclets.NestedArrays.dynamicMatrixMemoryToStorageIsDeep.problem)) ∧
    (Solkey.Taclets.Payments.transferToOwner.problem ∈ Solkey.Taclets.Payments.problems ∧
      (⊢ Solkey.Taclets.Payments.transferToOwner.problem)) ∧
    (Solkey.Taclets.RequireAssert.testSimpleAssert.problem ∈ Solkey.Taclets.RequireAssert.problems ∧
      (⊢ Solkey.Taclets.RequireAssert.testSimpleAssert.problem)) ∧
    (Solkey.Taclets.Storage.storageAssignmentValueNested.problem ∈ Solkey.Taclets.Storage.problems ∧
      (⊢ Solkey.Taclets.Storage.storageAssignmentValueNested.problem)) ∧
    (Solkey.Taclets.StorageArrays.storageIndexSubAssignUnfold.problem ∈ Solkey.Taclets.StorageArrays.problems ∧
      (⊢ Solkey.Taclets.StorageArrays.storageIndexSubAssignUnfold.problem)) :=
  ⟨⟨List.mem_of_getElem? (i := 0) rfl, Solkey.Taclets.Calls.indexParameter.proved⟩,
   ⟨List.mem_of_getElem? (i := 0) rfl, Solkey.Taclets.EvaluationOrder.testMemoryEvaluationOrder.proved⟩,
   ⟨List.mem_of_getElem? (i := 0) rfl, Solkey.Taclets.Expressions.additionBothStorage.proved⟩,
   ⟨List.mem_of_getElem? (i := 0) rfl, Solkey.Taclets.Loops.whileCountsUp.proved⟩,
   ⟨List.mem_of_getElem? (i := 0) rfl, Solkey.Taclets.Memory.memoryWriteFromStoragePath.proved⟩,
   ⟨List.mem_of_getElem? (i := 0) rfl, Solkey.Taclets.Modifiers.modifierCallsInternalFunction.proved⟩,
   ⟨List.mem_of_getElem? (i := 3) rfl, Solkey.Taclets.NestedArrays.dynamicMatrixMemoryToStorageIsDeep.proved⟩,
   ⟨List.mem_of_getElem? (i := 0) rfl, Solkey.Taclets.Payments.transferToOwner.proved⟩,
   ⟨List.mem_of_getElem? (i := 14) rfl, Solkey.Taclets.RequireAssert.testSimpleAssert.proved⟩,
   ⟨List.mem_of_getElem? (i := 0) rfl, Solkey.Taclets.Storage.storageAssignmentValueNested.proved⟩,
   ⟨List.mem_of_getElem? (i := 144) rfl, Solkey.Taclets.StorageArrays.storageIndexSubAssignUnfold.proved⟩⟩

/-- Every entry of the goal's four nonempty refuted lists is an obligation of its file. -/
theorem refuted_are_obligations :
    (∀ φ ∈ [Solkey.Taclets.Calls.bitXorAverage.problem],
      φ ∈ Solkey.Taclets.Calls.problems) ∧
    (∀ φ ∈ [Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.problem,
      Solkey.Taclets.Expressions.unprovableShiftLeftKeepsWideValue.problem,
      Solkey.Taclets.Expressions.unprovableZeroPowerWideExponent.problem],
      φ ∈ Solkey.Taclets.Expressions.problems) ∧
    (∀ φ ∈ [Solkey.Taclets.Loops.invariantClosedFormSum.problem,
      Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.problem,
      Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.problem,
      Solkey.Taclets.Loops.unprovableInvariantDiamondBreakPostcondition.problem,
      Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.problem,
      Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.problem,
      Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.problem],
      φ ∈ Solkey.Taclets.Loops.problems) ∧
    (∀ φ ∈ [Solkey.Taclets.Memory.newArrayLengthUnfold.problem,
      Solkey.Taclets.Memory.newArrayLengthUnfoldField.problem],
      φ ∈ Solkey.Taclets.Memory.problems) := by
  simp only [List.forall_mem_cons]
  exact ⟨⟨List.mem_of_getElem? (i := 12) rfl, nofun⟩,
   ⟨List.mem_of_getElem? (i := 12) rfl,
    List.mem_of_getElem? (i := 32) rfl,
    List.mem_of_getElem? (i := 31) rfl, nofun⟩,
   ⟨List.mem_of_getElem? (i := 11) rfl,
    List.mem_of_getElem? (i := 15) rfl,
    List.mem_of_getElem? (i := 16) rfl,
    List.mem_of_getElem? (i := 20) rfl,
    List.mem_of_getElem? (i := 21) rfl,
    List.mem_of_getElem? (i := 18) rfl,
    List.mem_of_getElem? (i := 19) rfl, nofun⟩,
   ⟨List.mem_of_getElem? (i := 22) rfl,
    List.mem_of_getElem? (i := 23) rfl, nofun⟩⟩

/-- No entry of those lists is derivable. -/
theorem refuted_witnesses :
    (∀ φ ∈ [Solkey.Taclets.Calls.bitXorAverage.problem],
      ¬ (⊢ φ)) ∧
    (∀ φ ∈ [Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.problem,
      Solkey.Taclets.Expressions.unprovableShiftLeftKeepsWideValue.problem,
      Solkey.Taclets.Expressions.unprovableZeroPowerWideExponent.problem],
      ¬ (⊢ φ)) ∧
    (∀ φ ∈ [Solkey.Taclets.Loops.invariantClosedFormSum.problem,
      Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.problem,
      Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.problem,
      Solkey.Taclets.Loops.unprovableInvariantDiamondBreakPostcondition.problem,
      Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.problem,
      Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.problem,
      Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.problem],
      ¬ (⊢ φ)) ∧
    (∀ φ ∈ [Solkey.Taclets.Memory.newArrayLengthUnfold.problem,
      Solkey.Taclets.Memory.newArrayLengthUnfoldField.problem],
      ¬ (⊢ φ)) := by
  simp only [List.forall_mem_cons]
  exact ⟨⟨Solkey.Taclets.Calls.bitXorAverage.refuted, nofun⟩,
   ⟨Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.refuted,
    Solkey.Taclets.Expressions.unprovableShiftLeftKeepsWideValue.refuted,
    Solkey.Taclets.Expressions.unprovableZeroPowerWideExponent.refuted, nofun⟩,
   ⟨Solkey.Taclets.Loops.invariantClosedFormSum.refuted,
    Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.refuted,
    Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.refuted,
    Solkey.Taclets.Loops.unprovableInvariantDiamondBreakPostcondition.refuted,
    Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.refuted,
    Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.refuted,
    Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.refuted, nofun⟩,
   ⟨Solkey.Taclets.Memory.newArrayLengthUnfold.refuted,
    Solkey.Taclets.Memory.newArrayLengthUnfoldField.refuted, nofun⟩⟩

/-! ## A deliberately wrong taclet is rejected -/

/-- `RequireAssert.sol`'s `testSimpleAssert`, written out. -/
def right : Fml Solkey.Taclets.RequireAssert [] := dl[Solkey.Taclets.RequireAssert]{
  this < 1461501637330902918203684832716283019655932542976 → wt(storage) →
    ⟨ age = 42; uint v = age; assert(v == 42); ⟩ true }

/-- The same function with `43` for `42` in the assertion. -/
def wrong : Fml Solkey.Taclets.RequireAssert [] := dl[Solkey.Taclets.RequireAssert]{
  this < 1461501637330902918203684832716283019655932542976 → wt(storage) →
    ⟨ age = 42; uint v = age; assert(v == 43); ⟩ true }

/-- `right` is the imported obligation, so `wrong` differs from it in one literal. -/
theorem right_eq_imported : Solkey.Taclets.RequireAssert.testSimpleAssert.problem = right := rfl

/-- The wrong obligation is not derivable.  A counterexample state satisfies the premises that
`right` shares with it, so `right` is not derived from contradictory premises. -/
theorem wrong_not_derivable : ¬ (⊢ wrong) := by
  unfold wrong
  sol_refute

/-- The import did not produce the wrong obligation. -/
theorem wrong_not_imported : wrong ∉ Solkey.Taclets.RequireAssert.problems := fun h =>
  (RequireAssert.settled.2 _ h).elim nofun wrong_not_derivable

/-- An obligation that is neither listed as refuted nor derivable is not settled. -/
theorem not_settled_of_missing {C : Contract} {obls refuted : List (Fml C [])} {φ : Fml C []}
    (hm : φ ∈ obls) (hr : φ ∉ refuted) (hd : ¬ (⊢ φ)) : ¬ Settled obls refuted := fun h =>
  (h.2 φ hm).elim hr hd

/-- The `RequireAssert` conjunct fails once the wrong obligation joins the imported ones. -/
theorem wrong_not_settled : ¬ Settled (Solkey.Taclets.RequireAssert.problems ++ [wrong]) [] :=
  not_settled_of_missing (List.mem_append_right _ (.head _)) nofun wrong_not_derivable

/-- The goal's first conjunct fails when `bitXorAverage` is dropped from its refuted list. -/
theorem unlisted_not_settled : ¬ Settled (Solkey.Taclets.Calls.problems ++
    [spec[Solkey.Taclets.Calls]{specFileLevelEnumAndStruct}]) [] :=
  not_settled_of_missing (List.mem_append_left _ (refuted_are_obligations.1 _ (.head _))) nofun
    Solkey.Taclets.Calls.bitXorAverage.refuted

/-- The `RequireAssert` conjunct fails when a derived function is listed as refuted. -/
theorem mislisted_not_settled : ¬ Settled Solkey.Taclets.RequireAssert.problems
    [Solkey.Taclets.RequireAssert.testSimpleAssert.problem] := fun h =>
  h.1 _ (.head _) Solkey.Taclets.RequireAssert.testSimpleAssert.proved

/-! ## Axioms -/

/--
info: 'Solidity.Examples.NonVacuity.SolkeyTacletsGoal.obligation_counts' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms obligation_counts

/--
info: 'Solidity.Examples.NonVacuity.SolkeyTacletsGoal.derived_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms derived_witnesses

/--
info: 'Solidity.Examples.NonVacuity.SolkeyTacletsGoal.refuted_are_obligations' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms refuted_are_obligations

/--
info: 'Solidity.Examples.NonVacuity.SolkeyTacletsGoal.refuted_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refuted_witnesses

/--
info: 'Solidity.Examples.NonVacuity.SolkeyTacletsGoal.right_eq_imported' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms right_eq_imported

/--
info: 'Solidity.Examples.NonVacuity.SolkeyTacletsGoal.wrong_not_derivable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wrong_not_derivable

/--
info: 'Solidity.Examples.NonVacuity.SolkeyTacletsGoal.wrong_not_imported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wrong_not_imported

/--
info: 'Solidity.Examples.NonVacuity.SolkeyTacletsGoal.not_settled_of_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_settled_of_missing

/--
info: 'Solidity.Examples.NonVacuity.SolkeyTacletsGoal.wrong_not_settled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wrong_not_settled

/--
info: 'Solidity.Examples.NonVacuity.SolkeyTacletsGoal.unlisted_not_settled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unlisted_not_settled

/--
info: 'Solidity.Examples.NonVacuity.SolkeyTacletsGoal.mislisted_not_settled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mislisted_not_settled

end Solidity.Examples.NonVacuity.SolkeyTacletsGoal
