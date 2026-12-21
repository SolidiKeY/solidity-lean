import Solidity.Solkey.Taclets.RequireAssert

/-!
# solkey's `taclets/RequireAssert.sol`, derived

Each obligation `Solkey.Taclets.RequireAssert.f.problem` (stated as solkey states
it, `Solidity/Solkey/Taclets/RequireAssert.lean`) derived by `⊢`.  Every function
here is also a `TestSuite.sol` function of the same name, and the proof is that
derivation's (`Solidity/TestSuite/Derived*.lean`).  `Report.lean` pins the count.
-/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.RequireAssert.requireGuardBox.proved : ⊢ Solkey.Taclets.RequireAssert.requireGuardBox.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.requireHoldsDiamond.proved : ⊢ Solkey.Taclets.RequireAssert.requireHoldsDiamond.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.requireTrueLiteral.proved : ⊢ Solkey.Taclets.RequireAssert.requireTrueLiteral.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.requireFalseLiteral.proved : ⊢ Solkey.Taclets.RequireAssert.requireFalseLiteral.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.testStorageComplexReceiverEmptyPush.proved : ⊢ Solkey.Taclets.RequireAssert.testStorageComplexReceiverEmptyPush.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.storageFieldDecomposition.proved : ⊢ Solkey.Taclets.RequireAssert.storageFieldDecomposition.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.storageFieldDeepValue.proved : ⊢ Solkey.Taclets.RequireAssert.storageFieldDeepValue.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.storageIndexDecomposition.proved : ⊢ Solkey.Taclets.RequireAssert.storageIndexDecomposition.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.storageIndexRootArray.proved : ⊢ Solkey.Taclets.RequireAssert.storageIndexRootArray.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.storageFieldDisjointFields.proved : ⊢ Solkey.Taclets.RequireAssert.storageFieldDisjointFields.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.storageFieldDisjointRoots.proved : ⊢ Solkey.Taclets.RequireAssert.storageFieldDisjointRoots.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.memoryAssignForms.proved : ⊢ Solkey.Taclets.RequireAssert.memoryAssignForms.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.memoryDelete.proved : ⊢ Solkey.Taclets.RequireAssert.memoryDelete.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.storageAliasRebindOriginal.proved : ⊢ Solkey.Taclets.RequireAssert.storageAliasRebindOriginal.problem := by
  sol_prove

theorem Solkey.Taclets.RequireAssert.testSimpleAssert.proved : ⊢ Solkey.Taclets.RequireAssert.testSimpleAssert.problem := by
  sol_prove
