import Solidity.Solkey.Taclets.StorageArrays

/-! `taclets/StorageArrays.sol` derived by `⊢`: the slow walk, apart so the other parts
check fast.  Upstream changed this body from `TestSuite.sol`'s, which Lean refuted
(`Solidity/TestSuite/Refuted.lean`): it now first pushes two rows and deletes the matrix,
and is derived (about 4 min). -/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComplexReceiver.proved : ⊢ Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComplexReceiver.problem := by
  sol_prove
