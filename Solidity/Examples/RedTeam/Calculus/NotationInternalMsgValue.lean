import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-! # `spec!{g}` of an `internal` function assumes `msg.value == 0`

**Claim.** `⊢ spec!{g}` says `g` meets its `requires`/`ensures` wherever it runs.  A function
that is not `payable` "is called with `msg.value == 0`" (`Calculus/SurfaceSpec.lean:724`): true of
an external call, which solc guards; not of an `internal` function, which cannot be marked
`payable`, may read `msg.value` (solc allows it there), and runs inside a `payable` caller's
transaction with that caller's `msg.value`.

**Culprit.** `Solidity/Calculus/SurfaceSpec.lean:739` (`specFml`'s premise `M`):
`else .eq (.env .msgValue) (.num 0)` is chosen by `d.payable` alone, whatever the visibility.

**Witness.** `g` is `internal` and returns `msg.value`; its clause `ensures \result == 0` is
proved (`spec_g`), and the obligation's print shows the premise the clause does not.  Yet a call
of `g` where `msg.value` is `5` (inside the `payable` `f`, say) returns `5`
(`g_returns_value`).  The obligation of a caller inlines `g`, so no false theorem about `f`
follows here; a reader, or a rule that used `g`'s proved contract, concludes `g() == 0`.

**Suggested fix.** For a function that is not externally callable (`internal`, `private`),
assume only `msg.value >= 0` (with the ether bound where the body reads it), as for `payable`. -/

namespace Solidity.Examples.RedTeam.Calculus.NotationInternalMsgValue

def K : Contract := contract!{
  ensures \result == 0;
  function g() internal returns (uint) { return msg.value; }
  function f() public payable returns (uint) { return g(); }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- `g`'s contract, "returns `0`", is proved: under the hidden premise `msg.value = 0`. -/
theorem spec_g : ⊢ spec!{ g } := by sol_prove

/-- info: dl{ msg.value = 0 → [ uint result; result = g(); ] result = 0 } : Fml K [] -/
#guard_msgs in #check spec!{ g }

/-- A call of `g` where `msg.value` is `5` returns `5`. -/
theorem g_returns_value : ⊨ᶠ dl!{ msg.value == 5 → [ uint r = g(); ] r == 5 } := by
  sol_symex; sol_close

end Solidity.Examples.RedTeam.Calculus.NotationInternalMsgValue
