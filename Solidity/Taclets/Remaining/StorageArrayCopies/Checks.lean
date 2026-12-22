import Solidity.Solkey.Taclets.StorageArrays
import Solidity.Calculus.Closers
import Solidity.Taclets.Remaining.StorageArrayCopies.Cut

/-! Controls of the cut before a storage copy (`Fml.Valid.of_copy`): a length and an element read
after a copy, from facts on the source alone; and facts too weak for the read, refused. -/

open Solidity
open scoped Scoped

local instance StorageArrayCopies.inChecks : InContract := ⟨Solkey.Taclets.StorageArrays⟩

/-- The length after the copy is the source's. -/
example : ⊨ᶠ dl!{
    { storage := delAt(storage, rowsSource) }
      { storage := save(storage, rows, find(storage, rowsSource)) } rows.length = 0 } :=
  .of_copy 1 dl!{ rowsSource.length = 0 } (by decide +kernel) (by decide +kernel)

/-- The copied element, read under an assertion on the target's length. -/
example : ⊨ᶠ dl!{
    (1 <= rowsSource.length ∧ rowsSource.length <= 1 ∧ rowsSource[0][0] = 11) →
      { storage := save(storage, rows, find(storage, rowsSource)) }
        (rows.length = 1 → rows[0][0] = 11) } :=
  .of_copy 1 dl!{ 1 <= rowsSource.length ∧ rowsSource.length <= 1 ∧ rowsSource[0][0] = 11 }
    (by decide +kernel) (by decide +kernel)

/-- A lower bound alone on the source's length does not give the target's. -/
example : Seq.checkParts (Fml.cutTail dl!{ 1 <= rowsSource.length } dl!{
    { storage := delAt(storage, rowsSource) }
      { storage := save(storage, rows, find(storage, rowsSource)) } rows.length = 0 } 1)
    = false := by
  decide +kernel
