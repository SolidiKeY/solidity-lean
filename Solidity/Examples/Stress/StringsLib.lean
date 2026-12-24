import Solidity.Examples.Stress.StringsLib.Numbers
import Solidity.Examples.Stress.StringsLib.Refusals

/-!
# Stress test: StringsLib

A production-style contract (`StringsLib/StringsLib.sol`, imported in `StringsLib/Contract.lean`)
through the standard automation.  Here are the specifications a user would write for the functions
that change the state and for the comparison; `Numbers.lean` has the functions that return a number
and `Refusals.lean` what the verifier refused or left open.  No specification here is about the
characters of a returned string.
-/

namespace Solidity.StringsLib
local instance : InContract := ⟨StringsLib⟩
open scoped Scoped

/-- The deployer is the owner, and there are no labels. -/
theorem constructor_spec : ⊢ spec!{constructor} := by sol_prove

/-! ### `transferOwnership` -/

/-- It commits for the owner only, installs the new one and keeps the rest: the count, which
numbers have a label, and the lengths of the labels. -/
theorem transferOwnership_keeps :
    ⊢ dl!{ { old := storage } [ transferOwnership(newOwner); ]
      (find(old, owner) = msg.sender ∧ find(storage, owner) = newOwner ∧
        find(storage, labelCount) = find(old, labelCount) ∧
        find(storage, labelled[j]) = find(old, labelled[j]) ∧
        find(storage, labels[j].length) = find(old, labels[j].length)) } := by sol_prove

/-- It does commit for the owner. -/
theorem transferOwnership_commits :
    ⊢ dl!{ owner = msg.sender ∧ msg.value = 0 → ⟨ transferOwnership(newOwner); ⟩ owner = newOwner } := by
  sol_prove

/-- It reverts for anyone else. -/
theorem transferOwnership_reverts :
    ⊢ dl!{ ¬ owner = msg.sender → [ transferOwnership(newOwner); ] false } := by sol_prove

/-! ### `clearLabel` -/

/-- The label is gone. -/
theorem clearLabel_clears :
    ⊢ dl!{ [ clearLabel(id); ] (labelled[id] = false ∧ labels[id].length = 0) } := by sol_prove

/-- It commits for the owner only and on a label only, and keeps the owner and the other labels'
flags and lengths. -/
theorem clearLabel_keeps :
    ⊢ dl!{ ¬ j = id → { old := storage } [ clearLabel(id); ]
      (find(old, owner) = msg.sender ∧ find(old, labelled[id]) = true ∧
        find(storage, owner) = find(old, owner) ∧
        find(storage, labelled[j]) = find(old, labelled[j]) ∧
        find(storage, labels[j].length) = find(old, labels[j].length)) } := by sol_prove

/-- It does commit there. -/
theorem clearLabel_commits :
    ⊢ dl!{ owner = msg.sender → labelled[id] = true → ⟨ clearLabel(id); ⟩ true } := by
  sol_prove <;> (sol_leaf; sol_close)

/-- It reverts for anyone but the owner. -/
theorem clearLabel_reverts_sender :
    ⊢ dl!{ ¬ owner = msg.sender → [ clearLabel(id); ] false } := by sol_prove

/-- It reverts where there is no label. -/
theorem clearLabel_reverts_unlabelled :
    ⊢ dl!{ labelled[id] = false → [ clearLabel(id); ] false } := by sol_prove

/-! ### `equal` and `parseDecimal`, on given strings -/

/-- Equal strings are equal. -/
theorem equal_same :
    ⊢ dl!{ [ string memory a = "ab"; string memory b = "ab"; bool r = equal(a, b); ] r = true } := by
  sol_prove

/-- Strings of one length that differ are not. -/
theorem equal_differ :
    ⊢ dl!{ [ string memory a = "ab"; string memory b = "ac"; bool r = equal(a, b); ] r = false } := by
  sol_prove

/-- The empty string is no number. -/
theorem parseDecimal_empty :
    ⊢ dl!{ [ string memory a = ""; uint r = parseDecimal(a); ] false } := by sol_prove

/-- Uses every theorem of the stress test, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := decimalLength_spec; have := hexLength_spec; have := magnitude_spec
  have := constructor_spec; have := transferOwnership_keeps; have := transferOwnership_commits
  have := transferOwnership_reverts; have := clearLabel_clears; have := clearLabel_keeps
  have := clearLabel_commits; have := clearLabel_reverts_sender
  have := clearLabel_reverts_unlabelled; have := equal_same; have := equal_differ
  have := parseDecimal_empty; trivial
/-- info: 'Solidity.StringsLib.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned

end Solidity.StringsLib
