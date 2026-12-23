import Solidity.Calculus.LabelledOld.Entry
import Solidity.Examples.LabelledOld.Meaning

/-!
# The entry label in a function's contract

A labelled body proved to leave `total` as it was at `entry` keeps today's
contract with the postcondition `total == \old(total)`.
-/

namespace Solidity.Examples.LabelledOld

open Solidity.LabelledOld

local instance : InContract := ⟨StandardExample⟩

/-- `total == \old(total)` -/
def unchanged : TwoState StandardExample [] :=
  cdlIn![old, oldNet]{ find(storage, total) = find(old, total) }

/-- The body leaves `total` as it was at the entry, and its read of `here` holds. -/
theorem insideBranch_unchanged : Correct .tt insideBranch (unchanged.since .entry) := by
  intro σ hσ
  refine ⟨(insideBranch_correct σ hσ).1, ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, someTest.evalT σ = .ok b := ⟨_, rfl⟩
  show Modality.box.afterRunTR _ (Except.bind (Except.bind (someTest.evalT σ) _) _)
  rw [hb]
  cases b <;> exact ⟨⟨_, rfl, rfl⟩, fun h => by cases h⟩

/-- Today's contract of the body without its marks. -/
theorem insideBranch_contract :
    FunContract (CallRet.none (Γ := [])) insideBranch.erase .tt unchanged .box :=
  funContract_of_correct (req' := .tt) rfl insideBranch_unchanged (fun _ h => h) (fun _ h => h)

/-- The obligation starts with the update today's do. -/
example : ∃ φ, insideBranch.obligation .tt (unchanged.since .entry) =
    .ok (.imp .tt (.upd .box snapOld φ)) := by
  rw [← snapAt_entry]
  exact ⟨_, rfl⟩

end Solidity.Examples.LabelledOld
