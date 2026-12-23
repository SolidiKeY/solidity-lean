import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.TotalRecursion.Frames

/-!
# The recursive functions of the examples

`add` decreases its second argument (`Sum.lean`); `stay` decreases nothing and
is refused (`Refused.lean`).  Each group's frame is the one the elaborator
writes at a source call (`rec_frame%`), checked by an `rfl` example there.
-/

namespace Solidity.Examples.TotalRecursion

open Solidity.TotalRecursion

def Decreasing : Contract := contract!{
  function add(uint x, uint y) returns (uint r) {
    if (y == 0) { return x; }
    return add(x, y - 1) + 1;
  }
  function stay(uint n) returns (uint r) { if (n == 0) { return 0; } return stay(n); }
}

local instance : InContract := ⟨Decreasing⟩

open scoped Scoped

/-- A parameter, as a component of a measure. -/
abbrev param {Γ : Ctx} (i : Idx Γ (.val .uint)) : Val Decreasing Γ .uint := .simple (.local i)

end Solidity.Examples.TotalRecursion
