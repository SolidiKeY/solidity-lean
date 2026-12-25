import Solidity.Goals.EndCleanup

/-! The size component of `gate.sh` (`ec4-size-ratchet`), run by `size-ratchet.py`:

    lake lean scripts/coord-tools/size-ratchet.lean -- --run scripts/coord-tools/size-ratchet.lean CHANGE

CHANGE has one tab-separated record per line: `base MODULE LINES` and `head MODULE LINES` for
the modules of the two trees, `open GOAL` for a goal open at the base, `advances GOAL` for one
the change names. Prints `admitted` or `refused`.

The verdict is `Solidity.EndCleanup.sizeGate` once that is set, and `ratchet` until then.
`ratchet_iff` is the specification `Solidity.Goals.sizeRatchetGated` asks of the gate. That
goal stays open while `sizeGate` is `none`. Nothing here certifies the records themselves. -/

namespace Solidity.EndCleanup

/-- No area of the head grows, or the change names a goal open at its base that is not a
cleanup goal. Each area is summed once. -/
def ratchet (c : Change) : Bool :=
  ((c.head.areas.foldr List.insert []).all fun a =>
    decide (c.head.areaLines a ≤ c.base.areaLines a)) ||
  c.advances.any fun g => c.base.openGoals.contains g && !cleanupGoals.contains g

theorem ratchet_iff (c : Change) : ratchet c = true ↔ c.SizeAdmitted := by
  have once (l : List String) (a : String) : a ∈ l.foldr List.insert [] ↔ a ∈ l := by
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.foldr_cons, List.mem_insert_iff, ih, List.mem_cons]
  simp only [ratchet, Change.SizeAdmitted, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    once, decide_eq_true_eq, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true',
    ← Bool.not_eq_true]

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
  match (← IO.FS.lines path).foldlM Change.record default with
  | .error line => throw <| IO.userError s!"malformed record: {line}"
  | .ok c =>
    IO.println (if sizeGate.getD ratchet c then "admitted" else "refused")
    return 0
