import Solidity.Automation.Certificate.TrackedWalk
import Solidity.Calculus.Notation

/-!
# Worked walks certified over a tracked state

`#certify_walk` on two small programs under the diamond (a loop and an array in
memory), including a walk cut in two, and `segment` on certificates written by
hand: one accepted and several invalid certificates refused. `segment`'s
verdicts are the kernel's (`by decide`, `rfl`); the command refusals are messages.
-/

namespace Solidity.Examples.Automation.Certificate.TrackedWalks

open Solidity Solidity.Automation.Certificate
open RuleName
open scoped Solidity.Scoped

local instance : InContract := ⟨StandardExample⟩

/-! ## The command -/

/-- error: #certify_walk: segments must be positive -/
#guard_msgs in
#certify_walk zeroSegments (steps := 10) (segments := 0) :
  ⊢ cdl!{ ⟨ uint x = 0; ⟩ true }

run_cmd do
  for name in [`Solidity.Examples.Automation.Certificate.TrackedWalks.zeroSegments,
      `Solidity.Examples.Automation.Certificate.TrackedWalks.zeroSegmentsGoal,
      `Solidity.Examples.Automation.Certificate.TrackedWalks.zeroSegments.search,
      `Solidity.Examples.Automation.Certificate.TrackedWalks.zeroSegments.s0,
      `Solidity.Examples.Automation.Certificate.TrackedWalks.zeroSegments.H0] do
    if (← Lean.getEnv).contains name then
      throwError "zero-segment walk emitted {name}"

-- A loop unrolled: each guard is decided at the state reached.
#certify_walk sumTo3 (steps := 200) (segments := 1) :
  ⊢ cdl!{ ⟨ uint x = 0; uint i = 0; uint n = 3; while (i < n) { x = x + i; i = i + 1; };
    assert(x == 3); ⟩ true }

-- An array in memory: its writes land and its reads are walked at the state.
#certify_walk memoryArray (steps := 200) (segments := 1) :
  ⊢ cdl!{ ⟨ uint[] memory a = new uint[](2); a[0] = 5; a[1] = 7; uint y = a[0];
    assert(y == 5); ⟩ true }

-- The same loop cut after ten rule applications …
#certify_walk cut (steps := 10) (segments := 1) :
  ⊢ cdl!{ ⟨ uint x = 0; uint i = 0; uint n = 3; while (i < n) { x = x + i; i = i + 1; };
    assert(x == 3); ⟩ true }

-- … and gone on with from the goal left.
#certify_walk rest (steps := 200) (segments := 1) : cutGoal

example : ⊢ cdl!{ ⟨ uint x = 0; uint i = 0; uint n = 3; while (i < n) { x = x + i; i = i + 1; };
    assert(x == 3); ⟩ true } := cut rest

/-- info: 'Solidity.Examples.Automation.Certificate.TrackedWalks.memoryArray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms memoryArray

/-- error: certify: no rule or closer applies to sequent 1 of the walk -/
#guard_msgs in -- A false assertion leaves a sequent open, and that is no proof.
#certify_walk wrong (steps := 200) (segments := 9) : ⊢ cdl!{ ⟨ uint x = 2; assert(x == 3); ⟩ true }

/-- error: certify: no rule or closer applies to sequent 1 of the walk -/
#guard_msgs in -- Nor where the walk sticks in the last segment allowed.
#certify_walk wrongLast (steps := 200) (segments := 1) :
  ⊢ cdl!{ ⟨ uint x = 2; assert(x == 3); ⟩ true }

/-- error: #certify_walk: 2 sequents are left open, expected one -/
#guard_msgs in -- Nor does the command drop one of two open sequents.
#certify_walk two (steps := 6) (segments := 1) :
  ⊢ cdl!{ ∀ uint a; ⟨ if (a > 3) { total = 1; } else { total = 2; }; ⟩ true }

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
