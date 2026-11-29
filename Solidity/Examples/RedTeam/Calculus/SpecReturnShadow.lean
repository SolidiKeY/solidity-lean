import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Recursion

/-! # One name, two variables in one clause: `b` is the return, `\old(b)` the state variable

**Claim.** In an `ensures`, a name means one variable: "an `ensures` names a return by its
name … after the locals and before the state variables" (`Calculus/SurfaceSpec.lean:34`), so a
named return `b` that shadows a state variable `b` is the return wherever the clause says `b`,
as it is in the body.  solc 0.8 accepts the shadowing with a warning (2519, "This declaration
shadows an existing declaration"), and in the body `b` is the return variable.

**Culprit.** `Solidity/Calculus/SurfaceSpec.lean:357` (`SpecExpr.term`, the `.name` arm): a
return's name is looked up only where `ctx.ensures` is set, and `SpecCtx.old` (`:129`) clears
that flag ("not nested"), so under `\old(…)` the same name falls through to the state variable.
No error, no doc: the module text gives the order, not its change under `\old`.

**Witness.** `f` returns the state variable plus one and writes nothing.  Its clauses
`ensures b == \old(b) + 1` and `assignable \nothing` are both proved (`spec_f`); the obligation
is `result = find(old, b) + 1 ∧ find(storage, b) = find(old, b)`.  Read with `b` the state
variable, the clause says `f` increments it (false: the frame beside it says it is kept, and so
it is under solc); read with `b` the return, `\old(b)` is a return variable before the call,
which has no value (or `0`: then `b == 1`, false too).  Only the mixed reading is true.  Not
shown false: any theorem; the print of the obligation is honest.

**Suggested fix.** Refuse a return's name under `\old(…)` (keep `rets` in `SpecCtx.old` and
throw on a hit), or refuse a clause that names a return shadowing a state variable. -/

namespace Solidity.Examples.RedTeam.Calculus.SpecReturnShadow

/-- `f` returns `b + 1` through a return variable named as the state variable. -/
def K : Contract := contract!{
  uint b;
  function get() internal returns (uint) { return b; }
  ensures b == \old(b) + 1;
  assignable \nothing;
  function f() public returns (uint b) { b = get() + 1; }
}

local instance : InContract := ⟨K⟩
open scoped Scoped

/-- "`b` is `\old(b) + 1`" and "nothing is assigned", both proved of `f`: the first `b` is the
return, the `b` under `\old` the state variable. -/
theorem spec_f : ⊢ spec!{ f } := by sol_prove

end Solidity.Examples.RedTeam.Calculus.SpecReturnShadow
