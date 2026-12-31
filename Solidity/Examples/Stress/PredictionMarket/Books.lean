import Solidity.Examples.Stress.PredictionMarket.Source

/-! What each function does to the words the solvency proof counts. Unlike `Specs`, these boxes
have no layout premise; only `buy_moves` has a precondition, the `requires` of `buy`. -/

namespace Solidity.Examples.Stress.PredictionMarket
open scoped Scoped
set_option Elab.async false
theorem constructor_books : ⊢ dl!{ ∀ uint a; ∀ uint b; ∀ uint c; ({ old := storage } [ constructor(a, b, c); ]
   (find(storage, outcome) = find(old, outcome) ∧ find(storage, paidOut) = find(old, paidOut) ∧ find(storage, totalYes) = find(old, totalYes) ∧ find(storage, totalNo) = find(old, totalNo) ∧
    (∀ uint a; (find(storage, yesShares[a]) = find(old, yesShares[a]) ∧ find(storage, noShares[a]) = find(old, noShares[a]))))) } := by sol_prove
theorem setOracle_books : ⊢ dl!{ ∀ uint a; ({ old := storage } [ setOracle(a); ]
   (find(storage, outcome) = find(old, outcome) ∧ find(storage, paidOut) = find(old, paidOut) ∧ find(storage, totalYes) = find(old, totalYes) ∧ find(storage, totalNo) = find(old, totalNo) ∧
    (∀ uint a; (find(storage, yesShares[a]) = find(old, yesShares[a]) ∧ find(storage, noShares[a]) = find(old, noShares[a]))))) } := by sol_prove
theorem setPaused_books : ⊢ dl!{ ∀ bool b; ({ old := storage } [ setPaused(b); ]
   (find(storage, outcome) = find(old, outcome) ∧ find(storage, paidOut) = find(old, paidOut) ∧ find(storage, totalYes) = find(old, totalYes) ∧ find(storage, totalNo) = find(old, totalNo) ∧
    (∀ uint a; (find(storage, yesShares[a]) = find(old, yesShares[a]) ∧ find(storage, noShares[a]) = find(old, noShares[a]))))) } := by sol_prove
theorem voidExpired_books : ⊢ dl!{ { old := storage } [ voidExpired(); ]
   (find(old, outcome) = 0 ∧ find(storage, outcome) = 3 ∧ find(storage, paidOut) = find(old, paidOut) ∧ find(storage, totalYes) = find(old, totalYes) ∧ find(storage, totalNo) = find(old, totalNo) ∧
    (∀ uint a; (find(storage, yesShares[a]) = find(old, yesShares[a]) ∧ find(storage, noShares[a]) = find(old, noShares[a])))) } := by sol_prove
theorem resolve_books : ⊢ dl!{ ∀ bool b; ({ old := storage } [ resolve(b); ]
   (find(old, outcome) = 0 ∧ (find(storage, outcome) = 3 ∨ (find(storage, outcome) = 1 ∧ ¬find(storage, totalYes) = 0) ∨ (find(storage, outcome) = 2 ∧ ¬find(storage, totalNo) = 0)) ∧
    find(storage, paidOut) = find(old, paidOut) ∧ find(storage, totalYes) = find(old, totalYes) ∧ find(storage, totalNo) = find(old, totalNo) ∧
    (∀ uint a; (find(storage, yesShares[a]) = find(old, yesShares[a]) ∧ find(storage, noShares[a]) = find(old, noShares[a]))))) } := by sol_prove
theorem redeem_books : ⊢ dl!{ { old := storage } [ uint r; r = redeem(); ]
   (¬r = 0 ∧ find(storage, outcome) = find(old, outcome) ∧ find(storage, paidOut) = find(old, paidOut) + r ∧ find(storage, totalYes) = find(old, totalYes) ∧ find(storage, totalNo) = find(old, totalNo) ∧
    ((find(storage, outcome) = 1 ∧ r = (find(storage, totalYes) + find(storage, totalNo)) * find(old, yesShares[msg.sender]) / find(storage, totalYes) ∧
        find(storage, yesShares[msg.sender]) = 0 ∧ find(storage, noShares[msg.sender]) = find(old, noShares[msg.sender])) ∨
      (find(storage, outcome) = 2 ∧ r = (find(storage, totalYes) + find(storage, totalNo)) * find(old, noShares[msg.sender]) / find(storage, totalNo) ∧
        find(storage, noShares[msg.sender]) = 0 ∧ find(storage, yesShares[msg.sender]) = find(old, yesShares[msg.sender]))) ∧
    (∀ uint a; (¬a = msg.sender → find(storage, yesShares[a]) = find(old, yesShares[a]) ∧ find(storage, noShares[a]) = find(old, noShares[a])))) } := by sol_prove
theorem refund_books : ⊢ dl!{ { old := storage } [ uint r; r = refund(); ]
   (find(old, outcome) = 3 ∧ find(storage, outcome) = find(old, outcome) ∧ find(storage, paidOut) = find(old, paidOut) + r ∧ find(storage, totalYes) = find(old, totalYes) ∧ find(storage, totalNo) = find(old, totalNo) ∧
    r = find(old, yesShares[msg.sender]) + find(old, noShares[msg.sender]) ∧ find(storage, yesShares[msg.sender]) = 0 ∧ find(storage, noShares[msg.sender]) = 0 ∧
    (∀ uint a; (¬a = msg.sender → find(storage, yesShares[a]) = find(old, yesShares[a]) ∧ find(storage, noShares[a]) = find(old, noShares[a])))) } := by sol_prove
theorem buy_moves : ⊢ dl!{ ∀ bool yes; (find(storage, yesShares[msg.sender]) <= find(storage, totalYes) ∧
      find(storage, noShares[msg.sender]) <= find(storage, totalNo) → { old := storage } [ buy(yes); ]
    ((find(old, yesShares[msg.sender]) <= find(old, totalYes) ∧ find(old, noShares[msg.sender]) <= find(old, totalNo)) ∧
     (((find(old, outcome) = 0 ∧ ¬find(old, paused) = true) ∧ ¬block.timestamp >= find(storage, closeTime)) ∧ ¬msg.value < 1000) ∧
     (yes = true → find(storage, yesShares[msg.sender]) = find(old, yesShares[msg.sender]) +% msg.value ∧ find(storage, totalYes) = find(old, totalYes) + msg.value) ∧
     (yes = true → find(storage, noShares[msg.sender]) = find(old, noShares[msg.sender]) ∧ find(storage, totalNo) = find(old, totalNo)) ∧
     (¬yes = true → find(storage, noShares[msg.sender]) = find(old, noShares[msg.sender]) +% msg.value ∧ find(storage, totalNo) = find(old, totalNo) + msg.value) ∧
     (¬yes = true → find(storage, yesShares[msg.sender]) = find(old, yesShares[msg.sender]) ∧ find(storage, totalYes) = find(old, totalYes)) ∧
     (∀ uint a; (¬a = msg.sender → find(storage, yesShares[a]) = find(old, yesShares[a]) ∧ find(storage, noShares[a]) = find(old, noShares[a]))) ∧
     (((find(storage, outcome) = find(old, outcome) ∧ find(storage, paidOut) = find(old, paidOut)) ∧ find(storage, owner) = find(old, owner)) ∧ find(storage, oracle) = find(old, oracle)) ∧
     ((find(storage, paused) = true ↔ find(old, paused) = true) ∧ (find(storage, entered) = true ↔ find(old, entered) = true)))) } := by sol_prove
end Solidity.Examples.Stress.PredictionMarket
