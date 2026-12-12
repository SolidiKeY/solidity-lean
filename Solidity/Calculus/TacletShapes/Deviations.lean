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

/-- An index is a value of the receiver's key or index type, a primitive one:
the typed syntax states it (`Val C Γ q`, `Simple C Γ q` at a `PrimTy q`). -/
def primitiveIndex (x sort : String) : Edit :=
  .sort x s!"\\program {sort}[primitive]"

/-- The storage and memory taclets of `Solidity.Goals.storageMemoryTaclets`. -/
def storageMemoryDeviations : List Deviation := [
  { rule := `Solidity.PortedStorage.StorageTaclet.storageCopyAssignmentValue
    taclets := [.storageCopyAssignmentValue]
    edits := [.sort "e" "\\program Expression[primitive]"]
    reason := "`e` is written to `sp`, a primitive path, so it is a primitive value; \
      the typed syntax states it (`Val C Γ p`)" },
  { rule := `Solidity.PortedStorage.StorageTaclet.storageIndexRead_unfold_rightCallReceiver
    taclets := [.storageIndexRead_unfold_rightCallReceiver]
    edits := [primitiveIndex "ie" "Expression"]
    reason := "an index is a primitive value (`Val C Γ q`)" },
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
    edits := [.sort "nlhs" "\\program Path[storage,primitive]",
      primitiveIndex "ie" "SimpleExpression"]
    reason := "`nlhs`'s storage half, as `memoryFieldRead_unfold_rightSndResult`; an index \
      is a primitive value (`Simple C Γ .uint`)" },
  { rule := `Solidity.PortedMemoryTaclet.memoryIndexRead_unfold_rightSndResultMemory
    taclets := [.memoryIndexRead_unfold_rightSndResult]
    edits := [.sort "nlhs" "\\program Path[memory,primitive]",
      primitiveIndex "ie" "SimpleExpression"]
    reason := "`nlhs`'s memory half, as `memoryFieldRead_unfold_rightSndResultMemory`; an \
      index is a primitive value" },
  { rule := `Solidity.PortedMemoryTaclet.memoryIndexWriteMemRefRhsCapture
    taclets := [.memoryIndexWriteMemRefRhsCapture]
    edits := [primitiveIndex "ie" "SimpleExpression"]
    reason := "an index is a primitive value (`Simple C Γ .uint`)" },
  { rule := `Solidity.PortedMemoryTaclet.memoryIndexWriteStorageRefRhsCapture
    taclets := [.memoryIndexWriteStorageRefRhsCapture]
    edits := [.find ["⟨[", "{", "T", "memory", "mv", "=", "src", ";",
        "mv1", "[", "ie", "]", "=", "mv", ";", "}", "]⟩"],
      primitiveIndex "ie" "Expression"]
    reason := "`mv1[ie] = src;` with `src` a storage reference is not a statement of the \
      scoped syntax (a memory target takes a value or a memory path); the elaborator \
      emits the `\\replacewith` itself, and the rule, stated by hand, finds it as a \
      block (`Calculus/PortedMemory.lean`); an index is a primitive value" } ]

/-- The declared deviations. -/
def deviations : List Deviation := storageMemoryDeviations

end Solidity.TacletShapes
