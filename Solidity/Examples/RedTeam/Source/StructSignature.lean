import Solidity.Examples.RedTeam.Source.Run

/-!
# A struct parameter is named `tuple` in a function's signature

Claim: for the text below, solc 0.8.30 (both pipelines) gives `b` the
selector of `b((uint8,bool))` and answers that call with 5.  The source
semantics hashes `b(tuple)`: the call with solc's selector finds no function
and reverts (a completed run), and two overloads that differ in a struct
parameter get one selector.  With a hash under which the two signatures have
different selectors (Keccak-256 does), the two disagree on this input.

Culprit: `Solidity/Source/Eval.lean:91` (`STy.elemAbiName` names every other
type `tuple`, and `STy.abiName`, line 94-97, has no case for a struct).
Suggested fix: name a struct by its members' ABI names, `(T1,…,Tn)`,
recursively (and its arrays likewise), or make `dispatch` refuse (`stuck`) a
contract that exposes a struct parameter.

This is a run of the source semantics, not a refutation of an endpoint
theorem.
-/

namespace Solidity.Examples.RedTeam.Source.StructSignature
open Solidity.Roadmap (Pipeline)

def src : String := "
contract T {
  struct S { uint8 a; bool b; }
  function b(S memory s) public returns (uint) { return s.a; }
}"

/-- The call with the selector of `sig` and the words 5, 1 reverts with no data. -/
def reverts (p : Pipeline) (sig : String) : Bool :=
  run p src "T" [⟨sig, 0, [5, 1]⟩] == some [.success [], .revert []]

-- solc: `b((uint8,bool))` returns 5
#guard reverts .legacy "b((uint8,bool))"
#guard reverts .viaIR "b((uint8,bool))"
-- the selector the semantics dispatches on is `b(tuple)`'s (the run is then refused)
#guard !reverts .legacy "b(tuple)"
#guard run .legacy src "T" [⟨"b(tuple)", 0, [5, 1]⟩] == none

end Solidity.Examples.RedTeam.Source.StructSignature
