import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-! # `{ x := 0 - 1 } false` is valid at the box, and prints as the diamond's does

**Claim.** An update is KeY's: total, a substitution, with no modality of its own, so
`{ x := t } false` is false whatever `t` is.  And a formula's print reads back as the formula it
is (`Calculus/SurfaceNotation.lean:20`).

**Culprit.** `Solidity/Calculus/Lands.lean:888` (`Upd.afterT`): an update whose right-hand side
has no value (a checked `0 - 1`, `y - 1` at `y = 0`) "halts", and the modality it is judged at
accepts that or not (`m.onHalt`); the box does.  `Solidity/Calculus/SurfaceNotation.lean:429`
(`expandFml`, the update arm) gives an update with no modality under it the reading's (`dl!{ … }`
the diamond, `dl![.box]{ … }` the box), and the printer writes `{U} ψ` "whatever the modality it
is judged at" (`SurfaceNotation.lean:22`).  Both are documented (and `Update.lean:22`); the consequence below is not.

**Witness.** `dl![.box]{ { x := 0 - 1 } false }` is valid; `dl!{ { x := 0 - 1 } false }` is refuted
(its negation is valid); both print `dl{ { x := 0 - 1 } false }`.  At the box an update is thereby
an assumption: `{ x := y - 1 } x < y` is valid for every `y`, `y = 0` included.

**Suggested fix.** Print the modality of an update that no modal operator under it fixes (or
refuse such an update outside a derivation line), and state in `docs/key-equality.md` that a box
update assumes its right-hand sides return. -/

namespace Solidity.Examples.RedTeam.Calculus.NotationUpdateBox

def K : Contract := contract!{ uint a; }
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- At the box, `false` holds after an update that underflows. -/
theorem box_false : ⊨ᶠ dl![.box]{ { x := 0 - 1 } false } := by sol_close

/-- At the diamond the same text is refuted. -/
theorem diamond_not_false : ⊨ᶠ dl!{ ¬ { x := 0 - 1 } false } := by sol_close

/-- info: dl{ { x := 0 - 1 } false } : Fml K [] -/
#guard_msgs in #check dl![.box]{ { x := 0 - 1 } false }

/-- info: dl{ { x := 0 - 1 } false } : Fml K [] -/
#guard_msgs in #check dl!{ { x := 0 - 1 } false }

/-- A box update assumes its right-hand side returns: valid at `y = 0` too. -/
theorem box_assumes : ⊨ᶠ dl![.box]{ { x := y - 1 } x < y } := by sol_close

end Solidity.Examples.RedTeam.Calculus.NotationUpdateBox
