import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Recursion

/-! # `spec!{h}` of an overloaded `h` is the first overload's; the second's clauses are never owed

**Claim.** `spec!{h}` is "the obligation of the function `h`" (`Calculus/SurfaceSpec.lean:775`),
and a contract whose every `spec!{f}` is proved meets every clause written in it.

**Culprit.** `Solidity/Calculus/SurfaceSpec.lean:658` (`lookupBy f C.funs`): the first
declaration named `f` is chosen.  `contract!{ … }` keeps both overloads with their clauses
(`Syntax/Contract.lean:456`, no check for a repeated name), solc accepts overloads that differ
in their parameters, and no name reaches the second: `spec!{h}` and a call `h(3)` (refused:
"h takes 0 arguments, not 1") both resolve to the first.  `#verify C` asks
for `spec[C]{f}` per entry of `C.funs` by name (`Tools/Verify.lean:147`; read, not run here), so
it would report `h` twice from the first overload's proof.  `docs/solc-alignment.md:42` says
elaboration "can accept and select the first" of overloads that differ in return types only
(which solc rejects); these differ in arity (which solc accepts).

**Witness.** `h()` returns `1` and `h(uint)` returns `2` with the clause
`ensures false`.  `⊢ spec!{h}` is proved (`spec_h`), and `K` holds both declarations, each with
its clause (`two_overloads`).  Not shown false: any theorem; the second overload cannot be run
or specified here at all, so its false clause is simply never asked for.

**Suggested fix.** Refuse a repeated function name in `contract!{ … }` (or in `specPieces`) until
calls and `spec!` resolve overloads by signature. -/

namespace Solidity.Examples.RedTeam.Calculus.SpecOverload

def K : Contract := contract!{
  ensures \result == 1;
  function h() public returns (uint) { return 1; }
  ensures false;
  function h(uint y) public returns (uint) { return 2; }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- "`h`'s specification" is proved: the parameterless overload's. -/
theorem spec_h : ⊢ spec!{ h } := by sol_prove

/-- info: dl{ msg.value = 0 → [ uint result; result = h(); ] result = 1 } : Fml K [] -/
#guard_msgs in #check spec!{ h }

/-- The contract holds two functions `h`, of no and of one parameter, each with a clause. -/
theorem two_overloads :
    K.funs.map (fun d => (d.1, d.2.params.length, d.2.spec.ensures.length)) =
      [("h", 0, 1), ("h", 1, 1)] := by decide

end Solidity.Examples.RedTeam.Calculus.SpecOverload
