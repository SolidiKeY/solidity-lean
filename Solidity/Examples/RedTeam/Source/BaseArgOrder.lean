import Solidity.Examples.RedTeam.Source.Run

/-!
# Base-constructor arguments are evaluated in source order, not inheritance order

Claim: for the text below, solc 0.8.30 (legacy and via IR) deploys `C` with
`a = 2`, `b = 1`: the arguments of the bases are evaluated from the most
derived base to the most base one in the linearization (`C, B, A`: `B`'s
first), whatever the order of the invocations.  The source semantics
evaluates them in the order written and gives `a = 1`, `b = 2` under both
pipelines.

Culprit: `Solidity/Source/Elaborate.lean:143-144` (`elabBaseArgs` returns the
constructor's invocations, then the inheritance list, in source order) with
`Solidity/Source/Semantics.lean:90-102` (`giveArgs` evaluates that list in
order).  Suggested fix: have `giveArgs` (or `elabBaseArgs`) order one
contract's base arguments by the position of the base in the linearization of
the contract being deployed, most derived first.

This is a run of the source semantics, not a refutation of an endpoint
theorem.
-/

namespace Solidity.Examples.RedTeam.Source.BaseArgOrder
open Solidity.Roadmap (Pipeline)

def src : String := "
contract A { uint public a; constructor(uint x) { a = x; } }
contract B { uint public b; constructor(uint x) { b = x; } }
contract C is A, B {
  uint public n;
  function inc() internal returns (uint) { n = n + 1; return n; }
  constructor() A(inc()) B(inc()) {}
}"

/-- The source run: `a = 1`, `b = 2` (solc, both pipelines: `a = 2`, `b = 1`). -/
def observed (p : Pipeline) : Bool :=
  run p src "C" [⟨"a()", 0, []⟩, ⟨"b()", 0, []⟩] == some [.success [], ret 1, ret 2]

#guard observed .legacy
#guard observed .viaIR

end Solidity.Examples.RedTeam.Source.BaseArgOrder
