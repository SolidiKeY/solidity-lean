import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.TotalRecursion.Frames

/-!
# Recursive functions that terminate

A recursive sum (measure `y`), a recursion on two counters (measure `(m, n)`,
where `n` grows back when `m` drops) and two mutually recursive functions
(measures `(n, 1)` and `(n, 0)`: the call of `step` keeps `n`).  Each group's
frames are the ones the elaborator writes (`rec_frame%`, the `rfl` examples).
-/

namespace Solidity.Examples.TotalRecursion

open Solidity.TotalRecursion

def Decreasing : Contract := contract!{
  function add(uint x, uint y) returns (uint r) {
    if (y == 0) { return x; }
    return add(x, y - 1) + 1;
  }
  function walk(uint m, uint n) returns (uint r) {
    if (n > 0) { return walk(m, n - 1); }
    if (m > 0) { return walk(m - 1, 5); }
    return 0;
  }
  function down(uint n) returns (uint r) { if (n == 0) { return 0; } return step(n); }
  function step(uint n) returns (uint r) { return down(n - 1) + 1; }
  function stay(uint n) returns (uint r) { if (n == 0) { return 0; } return stay(n); }
}

local instance : InContract := ⟨Decreasing⟩

open scoped Scoped

/-- A parameter, as a component of a measure. -/
abbrev param {Γ : Ctx} (i : Idx Γ (.val .uint)) : Val Decreasing Γ .uint := .simple (.local i)

end Solidity.Examples.TotalRecursion
