import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-! # `¬ a && b` negates the conjunction; `¬ a ∧ b` does not

**Claim.** `&&` and `∧` are two spellings of one conjunction (`expandFml` reads both as
`RawFml.and`, `Calculus/SurfaceNotation.lean:408`), and a prefix `¬`, an update `{U}` and a
modality bind tighter than a conjunction, as KeY's `!`, `{U}` and `\<…\>` do and as Solidity's `!`
does over `&&`.

**Culprit.** `Solidity/Calculus/RuleSyntax/Grammar.lean:175`
(`syntax:50 dl_fml:55 " && " dl_fml:50 : dl_fml`): `&&` sits at level 50, the level the operand
of `¬` (`:121`), of an update (`:124`) and of a modality (`:132`, `:134`) is parsed at, while `∧`
is at 35 (`:122`).  So `¬ a && b` is `¬(a ∧ b)`, `{U} a && b` is `{U}(a ∧ b)` and `[P] a && b` is
`[P](a ∧ b)`, where the same lines with `∧` are `(¬a) ∧ b`, `({U} a) ∧ b`, `([P] a) ∧ b`.

**Witness.** `¬ x == 1 && x == 2` ("x is not 1, and x is 2", false at `x = 0`) is valid, for
every `x`; the same line with `∧` is refuted (its negation has a witness).  Likewise
`{ x := 1 } x == 1 && x == 1` is valid and its `∧` twin refuted.  The printer shows the
difference, so the print is honest; the written text is not.

**Suggested fix.** Document the level, or refuse `&&` under a bare `¬`/`{U}`/modality: level 35
would re-read posts `[P] a && b` (`Examples/Benchmark/SolkeyData/IterableMapping.lean`). -/

namespace Solidity.Examples.RedTeam.Calculus.NotationAndPrecedence

def K : Contract := contract!{ uint a; }
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- With `&&`, valid for every `x`: it is `¬(x = 1 ∧ x = 2)`. -/
theorem neg_andand : ⊨ᶠ dl!{ ¬ x == 1 && x == 2 } := by sol_close

/-- With `∧`, false at some `x`: it is `(¬x = 1) ∧ x = 2`. -/
theorem neg_and_refuted : ⊨ᶠ dl!{ ∃ uint x; ¬ (¬ x == 1 ∧ x == 2) } := by
  intro σ h
  exact h (PrimTy.uint.ofLit 0 (by decide)) fun hc =>
    absurd (show PrimTy.uint.ofLit 0 (by decide) = PrimTy.uint.ofLit 2 (by decide) from
      Option.some.inj hc.2) (by decide)

/-- info: dl{ ∀ uint x; ¬(x = 1 ∧ x = 2) } : Fml K [] -/
#guard_msgs in #check dl!{ ¬ x == 1 && x == 2 }

/-- info: dl{ ∀ uint x; ¬x = 1 ∧ x = 2 } : Fml K [] -/
#guard_msgs in #check dl!{ ¬ x == 1 ∧ x == 2 }

/-- An update too: with `&&` both equations are read after `{ x := 1 }`. -/
theorem upd_andand : ⊨ᶠ dl!{ { x := 1 } x == 1 && x == 1 } := by sol_close

/-- With `∧` the second is read before it, and is false at `x = 0`. -/
theorem upd_and_refuted : ⊨ᶠ dl!{ ∃ uint x; ¬ ({ x := 1 } x == 1 ∧ x == 1) } := by
  intro σ h
  exact h (PrimTy.uint.ofLit 0 (by decide)) fun hc =>
    absurd (show PrimTy.uint.ofLit 0 (by decide) = PrimTy.uint.ofLit 1 (by decide) from
      Option.some.inj hc.2) (by decide)

end Solidity.Examples.RedTeam.Calculus.NotationAndPrecedence
