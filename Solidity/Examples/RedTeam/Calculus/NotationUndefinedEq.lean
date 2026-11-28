import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-! # `0 - 1 = 0 - 2` is valid, `0 - 1 == 0 - 2` is refuted, and `ensures r - 1 == r - 2` is proved

**Claim.** `a = b` is "KeY's `=`, total as KeY's terms are" (`Calculus/SurfaceNotation.lean:49`),
and "`==` in a formula, a spec's `==` … are this equation" (`docs/key-equality.md:15`).  In KeY
(solkey's unbounded `int`) `0 - 1 = 0 - 2` is `-1 = -2`, false; to a Solidity reader both sides
revert.  No reader takes either line for true, and the two spellings should agree.

**Culprit.** `Solidity/Calculus/Logic.lean:79` (`holds σ (.eq a b) := a.denote σ = b.denote σ`)
over `Solidity/Theory/Bridge/Denote.lean:59` (a checked `binop` that halts denotes `none`), so two
*different* halting terms are equal (`docs/key-equality.md:13` states reflexivity only); and
`Solidity/Calculus/SurfaceNotation.lean:296` (`expandOperand`): an operand of `==` is a program
expression, whose literal arithmetic is folded exactly (`-1 = -2`), where the same text beside
`=` is a checked `uint` term.

**Witness.** `0 - 1 = 0 - 2` and `1 / 0 = 2 / 0` are valid; `¬ 0 - 1 == 0 - 2` is valid too.  The
clause `ensures \result - 1 == \result - 2` of a function returning `0` is proved (`⊢ spec!{zero}`):
against `Calculus/SurfaceSpec.lean:75` ("an overflowing side makes its equation false"; the
strict `Spec` equation of `docs/correctness.md` is not the one a clause compiles to).  The order's side
of the same reading: `∃ uint x; ¬(x + 1 > x) ∧ ¬(x + 1 <= x)` is valid (`no_trichotomy`).

**Suggested fix.** Compile a clause's `==` (and `dl!`'s `=` between value terms) to the strict
equation `Spec.toFml` already has, or give formula arithmetic KeY's total integers; fold literal
arithmetic the same way under `=` and `==`. -/

namespace Solidity.Examples.RedTeam.Calculus.NotationUndefinedEq

def K : Contract := contract!{
  ensures \result - 1 == \result - 2;
  function zero() public returns (uint) { return 0; }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- Two different underflows are equal. -/
theorem sub_eq : ⊨ᶠ dl!{ 0 - 1 = 0 - 2 } := by sol_close

/-- The same text under `==`, Solidity's comparison, is refuted. -/
theorem sub_ne : ⊨ᶠ dl!{ ¬ 0 - 1 == 0 - 2 } := by sol_close

/-- Two different divisions by zero are equal. -/
theorem div_eq : ⊨ᶠ dl!{ 1 / 0 = 2 / 0 } := by sol_close

/-- At `x = 2^256 - 1`, `x + 1` is neither above `x` nor at most `x`. -/
theorem no_trichotomy : ⊨ᶠ dl!{ ∃ uint x; ¬ (x + 1 > x) ∧ ¬ (x + 1 <= x) } := by
  intro σ h
  apply h ⟨Checked.maxU, by decide⟩
  constructor <;> (intro h; cases h)

/-- The specification `ensures \result - 1 == \result - 2` of `zero()` is proved. -/
theorem spec_zero : ⊢ spec!{ zero } := by sol_prove

/-- info: dl{ msg.value = 0 → [ uint result; result = zero(); ] result - 1 = result - 2 } : Fml K [] -/
#guard_msgs in #check spec!{ zero }

end Solidity.Examples.RedTeam.Calculus.NotationUndefinedEq
