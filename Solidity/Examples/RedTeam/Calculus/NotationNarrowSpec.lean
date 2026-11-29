import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-! # A clause adds `uint8`s at 256 bits: `ensures \result + 1 == 256` is proved

**Claim.** "A spec's arithmetic over Solidity values is Solidity's, checked at its operands'
type … an overflowing side makes its equation false" (`Calculus/SurfaceSpec.lean:74`).  For a
`uint8` result `255`, Solidity's `\result + 1` is a `uint8` addition that overflows (and `256` is
no `uint8`), so the clause `\result + 1 == 256` should be false, as the same sum is in a body.

**Culprit.** `Solidity/Calculus/SurfaceSpec.lean:383` (`SpecExpr.term`, the `binop` arm): a
clause's operands are typed by `PrimTy` (`uint`, `int`, `bool`), where a narrow type has lost
its width, so `+` is the 256-bit checked `binop`.  `dl!{ … }` reads `u8 + 1` the same way
(`Calculus/SurfaceNotation.lean:748`, `rVal`).  The layout premise is as wide
(`SurfaceSpec.lean:187`, `rangeFml`: `u8 <= 2^256 - 1`), so the true `ensures u8 < 256` of an
empty function does not follow from it (not exercised here).

**Witness.** `top()` returns the `uint8` `255`; `ensures \result + 1 == 256` is proved
(`spec_top`).  `bump()` computes the same sum in its body and always reverts: `ensures false`
is proved (`spec_bump`).  In a formula, `u8 == 255 → u8 + 1 == 256` is valid.

**Suggested fix.** Carry the declared width into `SpecCtx.locals`/`result` and the state
variables' reads, and check a clause's arithmetic (and `rangeFml`) at it; or say in the module
text that a clause's arithmetic is at 256 bits whatever the operands' types. -/

namespace Solidity.Examples.RedTeam.Calculus.NotationNarrowSpec

def K : Contract := contract!{
  uint8 u8;
  ensures \result + 1 == 256;
  function top() public returns (uint8) { return 255; }
  ensures false;
  function bump() public returns (uint8 r) { uint8 x = 255; r = x + 1; }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- The clause's `uint8 + 1` is `256`. -/
theorem spec_top : ⊢ spec!{ top } := by sol_prove

/-- The body's `uint8 + 1` overflows: the function never returns. -/
theorem spec_bump : ⊢ spec!{ bump } := by sol_prove

/-- In a formula too, a `uint8` state variable plus one is `256`. -/
theorem fml_u8 : ⊨ᶠ dl!{ u8 == 255 → u8 + 1 == 256 } := by sol_close

end Solidity.Examples.RedTeam.Calculus.NotationNarrowSpec
