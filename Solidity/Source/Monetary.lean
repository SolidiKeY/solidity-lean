import Solidity.Roadmap.Contracts

namespace Solidity.Source.Monetary
open Solidity.Roadmap (Address Word)

abbrev Balance := Nat

def wordLimit : Nat := 2 ^ 256

def Fits (balance : Balance) : Prop := balance < wordLimit

instance (balance : Balance) : Decidable (Fits balance) :=
  inferInstanceAs (Decidable (balance < wordLimit))

def BalancesFit (balances : Address → Balance) : Prop :=
  ∀ address, Fits (balances address)

def ofWord (word : Word) : Balance := word.val

def wordView (balance : Balance) : Word :=
  ⟨balance % wordLimit, Nat.mod_lt _ (by decide : 0 < wordLimit)⟩

def checkedWord (balance : Balance) : Option Word :=
  if h : Fits balance then some ⟨balance,h⟩ else none

def fromWords (balances : Address → Word) : Address → Balance :=
  fun address => ofWord (balances address)

def credit? (balance : Balance) (value : Word) : Option Balance :=
  if balance + value.val < wordLimit then some (balance + value.val) else none

def debit? (balance : Balance) (value : Word) : Option Balance :=
  if value.val ≤ balance then some (balance - value.val) else none

def wide : Balance := wordLimit


theorem ofWord_fits (word : Word) : Fits (ofWord word) := word.isLt

theorem wordView_exact (balance : Balance) (h : Fits balance) :
    (wordView balance).val = balance := by
  simp only [wordView, Nat.mod_eq_of_lt h]

theorem fromWords_fit (snapshot : Address → Word) : BalancesFit (fromWords snapshot) :=
  fun address => (snapshot address).isLt

theorem wide_exact : wide = 2 ^ 256 := rfl
theorem wide_not_fits : ¬ Fits wide := by decide
theorem wide_checked_rejected : checkedWord wide = none := by decide
theorem wide_word_projection : (wordView wide).val = 0 := by decide
theorem wide_debit : debit? wide ⟨1,by decide⟩ = some (2 ^ 256 - 1) := by decide
theorem credit_overflow_refused : credit? (2 ^ 256 - 1) ⟨1,by decide⟩ = none := by decide

end Solidity.Source.Monetary
