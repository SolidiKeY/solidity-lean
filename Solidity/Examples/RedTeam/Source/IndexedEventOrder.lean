import Solidity.Examples.RedTeam.Source.Run

/-!
# Legacy evaluates indexed event arguments first, right to left

Claim: for the text below, solc 0.8.30 without `viaIR` runs `g()` before
`f()` in `emit E(f(), g())` and returns the trace `21`: the legacy code
generator evaluates the indexed arguments first, last to first, then the
others left to right (via IR: left to right, `12`).  The same holds for
`event E(uint a, uint indexed b)`.  The source semantics evaluates every
`emit` argument left to right under both pipelines and returns `12` under
legacy too, so storage after the transaction differs from solc's.

Culprit: `Solidity/Source/Eval.lean:1422-1423` (`.emit` calls `evalConvArgs`,
which is left to right; the event's `indexed` flags are not read).  Suggested
fix: under `.legacy`, evaluate the indexed arguments in reverse order before
the others (as `evalPair` and `evalArgsRev` do for operators and
`addmod`/`mulmod`), or refuse an `emit` with an effectful indexed argument.

This is a run of the source semantics, not a refutation of an endpoint
theorem.
-/

namespace Solidity.Examples.RedTeam.Source.IndexedEventOrder
open Solidity.Roadmap (Pipeline)

def src (event : String) : String := "
contract T {
  uint public tr;
  " ++ event ++ "
  function f() internal returns (uint) { tr = tr * 10 + 1; return 1; }
  function g() internal returns (uint) { tr = tr * 10 + 2; return 2; }
  function t() public returns (uint) { emit E(f(), g()); return tr; }
}"

/-- The trace `t()` returns. -/
def trace (p : Pipeline) (event : String) (n : Nat) : Bool :=
  run p (src event) "T" [⟨"t()", 0, []⟩] == some [.success [], ret n]

-- solc legacy: 21 for both events
#guard trace .legacy "event E(uint indexed a, uint indexed b);" 12
#guard trace .legacy "event E(uint a, uint indexed b);" 12
-- agreement: via IR, and legacy without an indexed parameter
#guard trace .viaIR "event E(uint indexed a, uint indexed b);" 12
#guard trace .legacy "event E(uint a, uint b);" 12

end Solidity.Examples.RedTeam.Source.IndexedEventOrder
