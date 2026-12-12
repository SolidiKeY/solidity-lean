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

/-- A rule whose path checks its own bounds (`PTerm.at`, `Storage.checkIndex`,
the memory read and write): solkey's `inBounds`/`outOfBounds` split is that
check, which reverts, `docs/lean-key-rule-map.md`. -/
def bounds (rule : Lean.Name) (taclets : List KeyTaclet) : Deviation :=
  { rule, taclets, edits := [.boundsCheck]
    reason := "the path's own bounds check reverts out of range; solkey's \
      inBounds/outOfBounds split is that check (docs/lean-key-rule-map.md)" }

/-- The array accesses whose bounds check is the path's own. -/
def boundsDeviations : List Deviation := [
  bounds `Solidity.Taclet.storageIndexReadArrayFind [.storageIndexReadArrayFind],
  bounds `Solidity.Taclet.storageIndexReadArrayStoreRoot [.storageIndexReadArrayStoreRoot],
  bounds `Solidity.Taclet.storageIndexWriteArraySave [.storageIndexWriteArraySave],
  bounds `Solidity.Taclet.storageIndexWriteArrayCopySource [.storageIndexWriteArrayCopySource],
  bounds `Solidity.Taclet.storageIndexReadArrayBindLocalRoot [.storageIndexReadArrayBindLocalRoot],
  bounds `Solidity.Taclet.storageIndexReadArrayBindLocalRootMappingElement [
    .storageIndexReadArrayBindLocalRootMappingElement],
  bounds `Solidity.Taclet.storageIndexArrayDelete [.storageIndexArrayDelete],
  bounds `Solidity.Taclet.storageIndexArrayOpAssign [.storageIndexArrayAddAssign,
    .storageIndexArraySubAssign, .storageIndexArrayMulAssign, .storageIndexArrayDivAssign,
    .storageIndexArrayModAssign],
  bounds `Solidity.Taclet.memoryIndexArrayOpAssign [.memoryIndexArrayAddAssign,
    .memoryIndexArraySubAssign, .memoryIndexArrayMulAssign, .memoryIndexArrayDivAssign,
    .memoryIndexArrayModAssign],
  bounds `Solidity.Taclet.storageIndexIncrement [.storageIndexArrayPreincrement,
    .storageIndexArrayPredecrement, .storageIndexArrayPostincrement,
    .storageIndexArrayPostdecrement],
  bounds `Solidity.Taclet.memoryIndexArrayIncrement [.memoryIndexArrayPreincrement,
    .memoryIndexArrayPredecrement, .memoryIndexArrayPostincrement, .memoryIndexArrayPostdecrement],
  bounds `Solidity.Taclet.storageIndexIncrementAssignment [
    .storageIndexArrayPreincrementAssignment, .storageIndexArrayPredecrementAssignment,
    .storageIndexArrayPostincrementAssignment, .storageIndexArrayPostdecrementAssignment],
  bounds `Solidity.Taclet.memoryIndexArrayIncrementAssignment [
    .memoryIndexArrayPreincrementAssignment, .memoryIndexArrayPredecrementAssignment,
    .memoryIndexArrayPostincrementAssignment, .memoryIndexArrayPostdecrementAssignment],
  bounds `Solidity.Taclet.memoryIndexReadArrayValue [.memoryIndexReadArrayValue],
  bounds `Solidity.Taclet.memoryIndexReadArrayMemory [.memoryIndexReadArrayMemory],
  bounds `Solidity.Taclet.memoryIndexWriteArray [.memoryIndexWriteArray],
  bounds `Solidity.Taclet.memoryIndexWriteCopy [.memoryIndexWriteArray],
  bounds `Solidity.Taclet.memoryIndexDeletePrimitive [.memoryIndexDeletePrimitive],
  bounds `Solidity.Taclet.memoryIndexDeleteReference [.memoryIndexDeleteReference],
  bounds `Solidity.Taclet.memoryToStorageIndexArrayCopyRoot [.memoryToStorageIndexArrayCopyRoot] ]

/-- The declared deviations. -/
def deviations : List Deviation := storageMemoryDeviations ++ boundsDeviations

end Solidity.TacletShapes
