import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# Some `uint x` has neither `x + 1 > x` nor `x + 1 <= x`

**Claim.** A comparison in a formula is the equation `(a < b) = true` of
`Option`-valued denotations, and `¬` is classical. Where an operand halts
(checked `MAX + 1`), every comparison is false and so every negated
comparison is true. Hence `∃ uint x; ¬(x + 1 > x) ∧ ¬(x + 1 <= x)` is valid,
and `∀ uint x; x + 1 > x ∨ x + 1 <= x` is refuted in every state. No reading
a user brings makes that true: KeY's integers are total (`x + 1 > x`),
wrapping arithmetic gives `x + 1 <= x` at `MAX`, and a Solidity reader has no
value for a panicking expression. The same holds of the public reading
(`Spec.sat`, `Calculus/Correct.lean:93`: an equation needs both sides to
return, its negation does not), so a clause such as `ensures !(r > a + b)` is
met for free wherever `a + b` overflows.

`docs/key-equality.md` documents the ingredients ("an equation of one halting
side and one that returns is false", "`!=` of two halting sides is false");
this file records the consequence, which that page does not state: the order
on `uint` terms is not total under `¬`, so `¬(a > b)` may not be read as
`a <= b`.

**Culprit.** `Solidity/Calculus/Logic.lean:80` (`holds … (.eq a b)` compares
`Option`s) with `Solidity/Theory/Bridge/Denote.lean:59` (`.binop`: `none`
where the checked operator halts).

**Witness.** `no_trichotomy`.

**Suggested fix.** Either give `¬` of a comparison a definedness side (KeY's
well-definedness: `¬(a > b)` needs `a`, `b` to return), or make the closers'
front end warn on a negated comparison whose operands may halt (`Tm.totB`).
-/

namespace Solidity.Examples.RedTeam.Calculus.TermsTrichotomy

def K : Contract := contract!{
  uint a;
  function f(uint x) returns (uint r) { return x; }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- Valid: at `x = 2^256 - 1`, `x + 1` is neither above `x` nor at most `x`. -/
theorem no_trichotomy : ⊨ᶠ dl!{ ∃ uint x; ¬ (x + 1 > x) ∧ ¬ (x + 1 <= x) } := by
  intro σ h
  apply h ⟨Checked.maxU, by decide⟩
  constructor <;> (intro h; cases h)

/-- So totality of the order is refuted, in every state. -/
theorem total_order_refuted (σ : State K []) :
    ¬ holds σ dl!{ ∀ uint x; x + 1 > x ∨ x + 1 <= x } := by
  intro h
  exact h ⟨Checked.maxU, by decide⟩ ⟨(nomatch ·), (nomatch ·)⟩

end Solidity.Examples.RedTeam.Calculus.TermsTrichotomy
