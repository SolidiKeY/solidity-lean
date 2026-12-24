import Solidity.Automation.Certificate.TrackedSound
import Solidity.Calculus.Notation
import Solidity.Calculus.Surface

/-!
# Certificates over a tracked state, by hand

`segment` on certificates written by hand for two small programs: the one
accepted, whose goal it proves, and each way of being wrong refused.  Every
verdict is the kernel's (`by decide`, `rfl`).
-/

namespace Solidity.Examples.Automation.Certificate.TrackedWalks

open Solidity Solidity.Automation.Certificate
open RuleName
open scoped Solidity.Scoped

local instance : InContract := ⟨StandardExample⟩

/-! ## Certificates by hand -/

/-- `⟨ uint x = 3; if (x > 2) { total = 1; } else { total = 2; } ⟩ total == n`. -/
def branch (n : Nat) : TSeq StandardExample where
  Γ := []
  H := .nil
  ρ := Track.init
  k := 0
  φ := cond (n == 1)
    cdl!{ ⟨ uint x = 3; if (x > 2) { total = 1; } else { total = 2; }; ⟩ total == 1 }
    cdl!{ ⟨ uint x = 3; if (x > 2) { total = 1; } else { total = 2; }; ⟩ total == 2 }

/-- Its walk, the branch the guard selects by `st`, the program's last leaf
closed by `l`. -/
def branchWalk (st l : TEntry) : List TEntry :=
  [.rule bind, .rule update, .rule unfold, .rule bind, .rule update, st, .rule update,
    .rule updIntro, .rule updIntro, l]

/-- The verdict the kernel gives. -/
def accepted (s : TSeq StandardExample) (cs : List TEntry) : Bool := (segment .all s cs).isSome

theorem branch_check :
    segment .all (branch 1) (branchWalk (.live true) (.leaf .scoped)) = some [] := rfl

/-- The program's goal from its certificate alone. -/
example : ⊢ cdl!{ ⟨ uint x = 3; if (x > 2) { total = 1; } else { total = 2; }; ⟩ total == 1 } :=
  TSeq.Goal.start (.of_segment _ branch_check TSeq.nil)

/-- The live branch is not refuted: `x > 2` holds. -/
example : accepted (branch 1) (branchWalk (.live false) (.leaf .scoped)) = false := by decide

/-- A split is not a check. -/
example : accepted (branch 1) (branchWalk .holds (.leaf .scoped)) = false := by decide

/-- Nor is it the rule another entry names. -/
example : accepted (branch 1) (branchWalk (.rule unfold) (.leaf .scoped)) = false := by decide

/-- A false leaf: `total == 2`. -/
example : accepted (branch 2) (branchWalk (.live true) (.leaf .scoped)) = false := by decide

/-- Nor is it closed at the state reached. -/
example : accepted (branch 2) (branchWalk (.live true) .here) = false := by decide

/-- A goal with its program still to run is no leaf. -/
example : accepted (branch 1) [.here] = false := by decide

/-- Too few entries, or one left over, refuse the certificate. -/
example : accepted (branch 1) (branchWalk (.live true) (.leaf .scoped)).dropLast = false := by
  decide
example : accepted (branch 1) (branchWalk (.live true) (.leaf .scoped) ++ [.stop]) = false := by
  decide

/-! ## An update that may halt

Under a diamond a write past the array's end does not land, so the state after
it closes nothing by itself. -/

/-- `⟨ a[i] = 5; ⟩ true` for a new array of two: the walk of a write at `i`. -/
def writeAt (i : Nat) : TSeq StandardExample where
  Γ := []
  H := .nil
  ρ := Track.init
  k := 0
  φ := cond (i == 0) cdl!{ ⟨ uint[] memory a = new uint[](2); a[0] = 5; ⟩ true }
    cdl!{ ⟨ uint[] memory a = new uint[](2); a[2] = 5; ⟩ true }

/-- The bound write lands. -/
example : accepted (writeAt 0) [.rule bind, .rule update, .rule update, .here] = true := by decide

/-- The other's walk is accepted up to its leaf … -/
example : accepted (writeAt 2) [.rule bind, .rule update, .rule update, .stop] = true := by decide

/-- … which does not close: the state closes `true`, the context owes the write. -/
example : accepted (writeAt 2) [.rule bind, .rule update, .rule update, .here] = false := by decide

end Solidity.Examples.Automation.Certificate.TrackedWalks
