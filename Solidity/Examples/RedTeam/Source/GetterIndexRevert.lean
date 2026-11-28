import Solidity.Examples.RedTeam.Source.Run

/-!
# An array getter past the end reverts with `Panic(0x32)`

Claim: for the text below, solc 0.8.30 (both pipelines) answers `sa(3)` with
a revert carrying no data: a generated getter checks the index with a plain
`revert(0, 0)`, not with a panic.  The same holds for a dynamic array, a
nested array and an array under a mapping.  The source semantics reverts with
the 36 bytes of `Panic(0x32)`, and revert data is part of a transaction's
outcome (`Event.tx`).

Culprit: `Solidity/Source/Eval.lean:819` (`getterPath` ends an index past the
end with `lift (panic .index)`).  Suggested fix: `halt (.revert [])` there.

This is a run of the source semantics on a getter, not a refutation of an
endpoint theorem.
-/

namespace Solidity.Examples.RedTeam.Source.GetterIndexRevert
open Solidity.Roadmap (Pipeline Outcome)

def src : String := "
contract T {
  uint[3] public sa;
  uint[] public da;
  constructor() { sa[1] = 6; }
}"

/-- The length of the revert data of a getter call (`none` unless it reverts). -/
def revertLength (p : Pipeline) (sig : String) (i : Nat) : Option Nat :=
  match run p src "T" [⟨sig, 0, [i]⟩] with
  | some [_, .revert d] => some d.length
  | _ => none

-- solc: empty revert data in all four runs
#guard revertLength .legacy "sa(uint256)" 3 == some 36
#guard revertLength .viaIR "sa(uint256)" 3 == some 36
#guard revertLength .legacy "da(uint256)" 0 == some 36
#guard revertLength .viaIR "da(uint256)" 0 == some 36
-- agreement: an index in range
#guard run .legacy src "T" [⟨"sa(uint256)", 0, [1]⟩] == some [.success [], ret 6]

end Solidity.Examples.RedTeam.Source.GetterIndexRevert
