import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-! # `where int x` and `where uint x` print the same; the print reads back as `uint`

**Claim.** "A formula prints as `dl{ φ }`, and the `φ` it shows reads back through `dl[C]{ φ }`
(or `dl!{ φ }`) as the formula it is" (`Calculus/SurfaceNotation.lean:20`).  The `where T x`
clause is printed for a memory local only (`:103`); a value local's type is in no print (a free
name is read back universally closed at `uint`, so the unsigned text changes shape, not verdict).

**Culprit.** `Solidity/Calculus/PrintStmt.lean:1010` (`viewF`, the `Fml.bind` arm): a hidden
binder prints as nothing, and only a memory local's type is collected for a `where` clause
(`:1014`; `Calculus/DelabRules.lean:86`, `ppFmlE`, writes only `T memory x`).  The type of a value
local bound by `where int x` / `where bool x` is dropped, and a free name reads back as a `uint`
(`Calculus/Notation.lean:307`, `dlParams`).

**Witness.** `¬ x < 0 where uint x` is valid and prints `dl{ ¬x < 0 }`.  `¬ x < 0 where int x`
prints the same `dl{ ¬x < 0 }` and is refuted: its negation, which prints `dl{ ¬¬x < 0 }`, is
valid.  So a valid formula and the negation of another valid formula have one print, and the print
of the signed one reads back (`dl!{ ¬x < 0 }`) as the unsigned one, with the opposite verdict.

**Suggested fix.** Collect every hidden binder's type in `Wheres` and print `where int x`
(at least for a type other than the reader's default `uint`). -/

namespace Solidity.Examples.RedTeam.Calculus.NotationHiddenBinder

def K : Contract := contract!{ uint a; }
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- Unsigned: no `x` is below `0`. -/
theorem unsigned_valid : ⊨ᶠ dl!{ ¬ x < 0 where uint x } := by sol_close

/-- info: dl{ ¬x < 0 } : Fml K [] -/
#guard_msgs in #check dl!{ ¬ x < 0 where uint x }

-- Signed: the same print.
/-- info: dl{ ¬x < 0 } : Fml K [] -/
#guard_msgs in #check dl!{ ¬ x < 0 where int x }

/-- The signed formula is refuted (at `x = -1`): its negation is valid. -/
theorem signed_refuted : ⊨ᶠ dl!{ ¬ (¬ x < 0 where int x) } := by
  intro σ h
  exact h (PrimTy.int.ofLit (-1) (by decide))
    (by show Tm.denote _ _ = Tm.denote _ _; rfl)

/-- info: dl{ ¬¬x < 0 } : Fml K [] -/
#guard_msgs in #check dl!{ ¬ (¬ x < 0 where int x) }

/-- The print of the signed formula, read back: the unsigned one, valid. -/
theorem print_read_back : ⊨ᶠ dl!{ ¬x < 0 } := by sol_close

end Solidity.Examples.RedTeam.Calculus.NotationHiddenBinder
