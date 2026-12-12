import Solidity.Calculus.TacletShapes.Deviation

/-!
# The declared deviations

Every difference between a Lean rule and a solkey taclet it claims that
`Solidity.Goals.tacletShapesAgree` accepts, with its reason.  A pair with no
entry must agree as it stands.  The edits name the taclet's schema variables
as its `.key` text does.
-/

namespace Solidity.TacletShapes

open Solidity (KeyTaclet)

/-- The storage and memory taclets of `Solidity.Goals.storageMemoryTaclets`. -/
def storageMemoryDeviations : List Deviation := [
  { rule := `Solidity.PortedMemoryTaclet.memoryFieldRead_unfold_rightSndResult
    taclets := [.memoryFieldRead_unfold_rightSndResult]
    edits := [.sort "nlhs" "\\program Path[storage,primitive]"]
    reason := "`nlhs` is one schema variable upstream, a storage or a memory path; here \
      the two are different statements, so the rule is two lines, this one the storage \
      target, any storage location (a state variable too), `Calculus/PortedMemory.lean`" },
  { rule := `Solidity.PortedMemoryTaclet.memoryFieldRead_unfold_rightSndResultMemory
    taclets := [.memoryFieldRead_unfold_rightSndResult]
    edits := [.sort "nlhs" "\\program Path[memory,primitive]"]
    reason := "`nlhs`'s memory half: the memory target `mloc`, any memory location \
      (`Calculus/PortedMemory.lean`)" },
  { rule := `Solidity.PortedMemoryTaclet.memoryIndexRead_unfold_rightSndResult
    taclets := [.memoryIndexRead_unfold_rightSndResult]
    edits := [.sort "nlhs" "\\program Path[storage,primitive]"]
    reason := "`nlhs`'s storage half, as `memoryFieldRead_unfold_rightSndResult`" },
  { rule := `Solidity.PortedMemoryTaclet.memoryIndexRead_unfold_rightSndResultMemory
    taclets := [.memoryIndexRead_unfold_rightSndResult]
    edits := [.sort "nlhs" "\\program Path[memory,primitive]"]
    reason := "`nlhs`'s memory half, as `memoryFieldRead_unfold_rightSndResultMemory`" },
  { rule := `Solidity.PortedMemoryTaclet.memoryIndexWriteStorageRefRhsCapture
    taclets := [.memoryIndexWriteStorageRefRhsCapture]
    edits := [.find ["⟨[", "{", "T", "memory", "mv", "=", "src", ";",
        "mv1", "[", "ie", "]", "=", "mv", ";", "}", "]⟩"]]
    reason := "`mv1[ie] = src;` with `src` a storage reference is not a statement of the \
      scoped syntax (a memory target takes a value or a memory path); the elaborator \
      emits the `\\replacewith` itself, and the rule, stated by hand, finds it as a \
      block (`Calculus/PortedMemory.lean`)" } ]

/-- The declared deviations. -/
def deviations : List Deviation := storageMemoryDeviations

end Solidity.TacletShapes
