import Solidity.Goals.EndCleanup

/-! The size component of `gate.sh` (`ec4-size-ratchet`), run by `size-ratchet.py`:

    lake lean scripts/coord-tools/size-ratchet.lean -- --run scripts/coord-tools/size-ratchet.lean CHANGE

CHANGE has one tab-separated record per line: `base MODULE LINES` and `head MODULE LINES` for
the modules of the two trees, `open GOAL` for a goal open at the base, `advances GOAL` for one
the change names. Prints `admitted` or `refused`.

The verdict is `Solidity.EndCleanup.sizeGate`, which `Solidity.Goals.sizeRatchetGated`
specifies. Nothing here certifies the records themselves. -/

namespace Solidity.EndCleanup

/-- Add one record of the change file. -/
def Change.record (c : Change) (line : String) : Except String Change :=
  match line.splitOn "\t" with
  | ["base", m, n] => do
    let some n := n.toNat? | throw line
    pure { c with base.modules := ⟨m, [], n⟩ :: c.base.modules }
  | ["head", m, n] => do
    let some n := n.toNat? | throw line
    pure { c with head.modules := ⟨m, [], n⟩ :: c.head.modules }
  | ["open", g] => pure { c with base.openGoals := g :: c.base.openGoals }
  | ["advances", g] => pure { c with advances := g :: c.advances }
  | _ => throw line

end Solidity.EndCleanup

open Solidity.EndCleanup in
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "usage: size-ratchet.lean CHANGE"
  let some gate := sizeGate | throw <| IO.userError "sizeGate is not set"
  match (← IO.FS.lines path).foldlM Change.record default with
  | .error line => throw <| IO.userError s!"malformed record: {line}"
  | .ok c =>
    IO.println (if gate c then "admitted" else "refused")
    return 0
