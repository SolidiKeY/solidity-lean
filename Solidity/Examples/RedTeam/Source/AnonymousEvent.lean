import Solidity.Examples.RedTeam.Source.Run

/-!
# An anonymous event is logged with a selector

Claim: for the text below, solc 0.8.30 (both pipelines) executes `LOG0` with
no topics and empty data.  The source semantics records four data bytes for
the same `emit`: the first four bytes of the hash of `Empty()`.

Culprit: `Solidity/Source/Eval.lean:1422-1426` (`.emit` always prepends
`Glob.selector` to the data; the event's `anonymous` flag and its `indexed`
flags are not read, and a log has no topics).  Suggested fix: give a log its
topics (the full signature hash unless anonymous, then the indexed
arguments) and keep only the non-indexed arguments in the data.

Logs are not observations of the source language (`Solidity/Source/Semantics.lean`),
so this is not a refutation of an endpoint theorem.  The selector is the toy
hash's; the claim is that the data is not empty.
-/

namespace Solidity.Examples.RedTeam.Source.AnonymousEvent
open Solidity.Roadmap (Pipeline)

def src : String := "
contract T {
  event Empty() anonymous;
  function t() public { emit Empty(); }
}"

/-- The lengths of the log data after `t()`. -/
def dataLengths (p : Pipeline) : Option (List Nat) :=
  (runLogs p src "T" [⟨"t()", 0, []⟩]).map (·.2.map List.length)

-- solc: one log with empty data
#guard dataLengths .legacy == some [4]
#guard dataLengths .viaIR == some [4]

end Solidity.Examples.RedTeam.Source.AnonymousEvent
