import Solidity.Examples.RedTeam.Source.Run

/-!
# Base-constructor arguments are evaluated in source order, not inheritance order

Claim: for `src` below, solc 0.8.30 (legacy and via IR) deploys `C` with
`a = 2`, `b = 1`: `B`'s argument is evaluated before `A`'s (linearization
`C, B, A`), whatever the order of the invocations.  The source semantics
evaluates them in the order written and gives `a = 1`, `b = 2` under both
pipelines.  For `src2`, where two contracts give the arguments
(linearization `C, B, M, A, N`), solc legacy gives `a = 2`, `m = 1` and via
IR gives `a = 1`, `m = 2`; the source semantics gives `a = 1`, `m = 2` under
both, so it disagrees with legacy there.

Culprit: `Solidity/Source/Elaborate.lean:143-144` (`elabBaseArgs` returns the
constructor's invocations, then the inheritance list, in source order) with
`Solidity/Source/Semantics.lean:90-111` (`giveArgs` evaluates that list in
order, `collectArgs` contract by contract).  Suggested fix: order one
contract's base arguments by the position of the base in the linearization,
most derived first (what both pipelines do on `src`); under `.legacy` order
all of them so in `collectArgs`, across the contracts that give them.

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

def src2 : String := "
contract N { uint public n; function inc() internal returns (uint) { n = n + 1; return n; } }
contract A is N { uint public a; constructor(uint x) { a = x; } }
contract M is N { uint public m; constructor(uint x) { m = x; } }
contract B is M { constructor() M(inc()) {} }
contract C is A, B { constructor() A(inc()) {} }"

/-- The two values the deployment of `C` stored. -/
def stored (p : Pipeline) (text first second : String) (x y : Nat) : Bool :=
  run p text "C" [⟨first, 0, []⟩, ⟨second, 0, []⟩] == some [.success [], ret x, ret y]

-- solc, both pipelines: `a = 2`, `b = 1`
#guard stored .legacy src "a()" "b()" 1 2
#guard stored .viaIR src "a()" "b()" 1 2
-- solc legacy: `a = 2`, `m = 1`
#guard stored .legacy src2 "a()" "m()" 1 2
-- agreement: via IR on `src2`
#guard stored .viaIR src2 "a()" "m()" 1 2

end Solidity.Examples.RedTeam.Source.BaseArgOrder
