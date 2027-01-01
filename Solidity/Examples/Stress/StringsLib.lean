import Solidity.Examples.Stress.StringsLib.Numbers
import Solidity.Examples.Stress.StringsLib.Refusals
import Solidity.Examples.Stress.StringsLib.ToString

/-!
# Stress test: StringsLib

A production-style contract (`StringsLib/StringsLib.sol`, imported in `StringsLib/Contract.lean`)
through the standard automation.  Here are the specifications a user would write for the functions
that change the state and for the comparison; `Numbers.lean` has the functions that return a number
and `Refusals.lean` what the verifier refused or left open.  No specification here is about the
characters of a returned string: `spec!` refuses a function that returns one, and the `dl!`
formula that binds the result of `toDecimalString` is open (`Refusals.lean`).  `ToString.lean` proves them
directly on the run of the imported `toDecimalString`: the decimal digits of its argument.

How to read the formulas: `[ call; ] φ` says that `φ` holds if the call returns, and that it does
not panic.  `[ call; ] false` says that the call never returns and never panics; it does not say
which other halt ends it, so not that it reverts.  `⟨ call; ⟩ φ` says that the call returns with
`φ` or is `exhausted`, the halt both modalities accept; so not that it returns.
-/

namespace Solidity.StringsLib
local instance : InContract := ⟨StringsLib⟩
open scoped Scoped

/-- If it returns, the deployer is the owner and the label count is zero. -/
theorem constructor_spec : ⊢ spec!{constructor} := by sol_prove

/-! ### `transferOwnership` -/

/-- If it returns, the caller was the owner, the new one is installed and the rest is kept: the count, which
numbers have a label, and the lengths of the labels. -/
theorem transferOwnership_keeps :
    ⊢ dl!{ { old := storage } [ transferOwnership(newOwner); ]
      (find(old, owner) = msg.sender ∧ find(storage, owner) = newOwner ∧
        find(storage, labelCount) = find(old, labelCount) ∧
        find(storage, labelled[j]) = find(old, labelled[j]) ∧
        find(storage, labels[j].length) = find(old, labels[j].length)) } := by sol_prove

/-- For the owner it returns with the new owner installed, or is exhausted. -/
theorem transferOwnership_owner :
    ⊢ dl!{ owner = msg.sender → ⟨ transferOwnership(newOwner); ⟩ owner = newOwner } := by sol_prove

/-- For anyone else it never returns, and it does not panic. -/
theorem transferOwnership_others :
    ⊢ dl!{ ¬ owner = msg.sender → [ transferOwnership(newOwner); ] false } := by sol_prove

/-! ### `clearLabel` -/

/-- If it returns, the label is gone. -/
theorem clearLabel_clears :
    ⊢ dl!{ [ clearLabel(id); ] (labelled[id] = false ∧ labels[id].length = 0) } := by sol_prove

/-- If it returns, the caller was the owner and `id` had a label; the owner and the other labels'
flags and lengths are kept. -/
theorem clearLabel_keeps :
    ⊢ dl!{ ¬ j = id → { old := storage } [ clearLabel(id); ]
      (find(old, owner) = msg.sender ∧ find(old, labelled[id]) = true ∧
        find(storage, owner) = find(old, owner) ∧
        find(storage, labelled[j]) = find(old, labelled[j]) ∧
        find(storage, labels[j].length) = find(old, labels[j].length)) } := by sol_prove

/-- There it returns or is exhausted. -/
theorem clearLabel_owner :
    ⊢ dl!{ owner = msg.sender → labelled[id] = true → ⟨ clearLabel(id); ⟩ true } := by
  sol_prove <;> (sol_leaf; sol_close)

/-- For anyone but the owner it never returns, and it does not panic. -/
theorem clearLabel_others :
    ⊢ dl!{ ¬ owner = msg.sender → [ clearLabel(id); ] false } := by sol_prove

/-- Where there is no label it never returns, and it does not panic. -/
theorem clearLabel_unlabelled :
    ⊢ dl!{ labelled[id] = false → [ clearLabel(id); ] false } := by sol_prove

/-! ### `labelOf`, `equal` and `parseDecimal` -/

/-- If it returns, the label of a labelled number has the length stored. -/
theorem labelOf_labelled : ⊢ dl!{ labelled[id] = true →
    [ string memory s = labelOf(id); ] s.length = labels[id].length } := by sol_prove

/-- One pair of equal strings: `true`, or exhausted. -/
theorem equal_same :
    ⊢ dl!{ ⟨ string memory a = "ab"; string memory b = "ab"; bool r = equal(a, b); ⟩ r = true } := by
  sol_prove

/-- One pair of the same length that differs: `false`, or exhausted. -/
theorem equal_differ :
    ⊢ dl!{ ⟨ string memory a = "ab"; string memory b = "ac"; bool r = equal(a, b); ⟩ r = false } := by
  sol_prove

/-- If it returns, a stored string equals itself. -/
theorem equal_self :
    ⊢ dl!{ [ string memory a = labels[i]; bool r = equal(a, a); ] r = true } := by sol_prove

/-- If it returns, stored strings of two lengths are not equal. -/
theorem equal_lengths :
    ⊢ dl!{ ¬ labels[i].length = labels[j].length → [ string memory a = labels[i];
      string memory b = labels[j]; bool r = equal(a, b); ] r = false } := by sol_prove

/-- On the empty string it never returns, and it does not panic. -/
theorem parseDecimal_empty :
    ⊢ dl!{ [ string memory a = ""; uint r = parseDecimal(a); ] false } := by sol_prove

/-- Names every theorem of the stress test, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @decimalLength_spec; have := @decimalLength_diamond; have := @hexLength_spec
  have := @magnitude_spec; have := @low_length; have := @top_exists; have := @toDigits_low
  have := @digitVal_digitChar; have := @read_low; have := @Top.lt_pow; have := @read_toDigits
  have := @read_low_eq; have := @Top.lt; have := @U_toNat; have := @word_U; have := @ev_lit
  have := @ev_op; have := @ev_cmp; have := @constructor_spec; have := @transferOwnership_keeps
  have := @transferOwnership_owner; have := @transferOwnership_others; have := @clearLabel_clears
  have := @clearLabel_keeps; have := @clearLabel_owner; have := @clearLabel_others
  have := @clearLabel_unlabelled; have := @labelOf_labelled; have := @equal_self
  have := @equal_lengths; have := @equal_same; have := @equal_differ; have := @parseDecimal_empty
  have := @wordsAt_lt; have := @wordsAt_new; have := @run_seq; have := @wrap_U; have := @run_mono
  have := @run_decl; have := @run_set; have := @run_opSet; have := @run_loop; have := @write_run
  have := @run_write; have := @run_newBytes; have := @run_rebind; have := @run_call
  have := @run_result; have := @filled_length; have := @filled_set; have := @digit_code
  have := @length_run; have := @filling_eq; have := @toString_run
  have := @toDecimalString_digits; have := @text_codes; have := @toDecimalString_reads; trivial
/-- info: 'Solidity.StringsLib.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned

end Solidity.StringsLib
