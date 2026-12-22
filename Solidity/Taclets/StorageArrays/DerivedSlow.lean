import Solidity.Solkey.Taclets.StorageArrays

/-! `taclets/StorageArrays.sol` derived by `⊢`: the slow walk, apart so the other parts
check fast (about 4 min); unlike `TestSuite.sol`'s refuted body
(`Solidity/TestSuite/Refuted.lean`), it first pushes two rows and deletes the matrix. -/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComplexReceiver.proved : ⊢ Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComplexReceiver.problem := by sol_prove
