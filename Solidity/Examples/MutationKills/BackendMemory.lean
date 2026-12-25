import Solidity.Backend.MemoryCopies.NestedStorageHeaderInterface
import Solidity.Backend.MemoryOps.CalldataUintTransfer
import Solidity.Backend.MemoryOps.SourceUintFixedDecrement
import Solidity.Backend.MemoryOps.SourceUintFixedIncrement

/-!
# Mutation kills: compiled memory operations and copies

Each theorem is a law of a definition of `Backend/MemoryOps/` or `Backend/MemoryCopies/`
that one small change of the definition breaks, where the modules mentioning the
definition still checked.  The docstrings name the change.
-/

namespace Solidity.MutationKillsBackendMemory

open Solidity.Backend.MemoryOps

/-- A calldata reference to a Boolean array carries no decoded payload of its own.
Mutant: `calldataBoolPayload` reads it as the empty array. -/
theorem calldataBoolPayload_reference {D : Source.Layout} {n : Option Nat}
    (v : Source.Val D (.array .calldata .bool n)) : calldataBoolPayload (.val v) = none := rfl

/-- A calldata reference to a `uint256` array carries no decoded payload of its own.
Mutant: `calldataUintPayload` reads it as the empty array. -/
theorem calldataUintPayload_reference {D : Source.Layout} {n : Option Nat}
    (v : Source.Val D (.array .calldata (.int .u256) n)) :
    calldataUintPayload (.val v) = none := rfl

/-- An offset without a decoded object has no `uint256` payload.
Mutant: `calldataUints` reads a missing or differently typed object as the empty array. -/
theorem calldataUints_missing {D : Source.Layout} {c : Source.Calldata D} {off : Nat}
    (h : c.objects off = none) : calldataUints c off = none := by
  simp only [calldataUints, h]

/-- The selected increment is the prefix form exactly when asked for.
Mutant: `fixedUintIncrementOp` swaps `++x` and `x++`. -/
theorem fixedUintIncrementOp_isPre (pre : Bool) : (fixedUintIncrementOp pre).isPre = pre := by
  cases pre <;> rfl

/-- The selected decrement is the prefix form exactly when asked for.
Mutant: `fixedUintDecrementOp` swaps `--x` and `x--`. -/
theorem fixedUintDecrementOp_isPre (pre : Bool) : (fixedUintDecrementOp pre).isPre = pre := by
  cases pre <;> rfl

/-- The header value keeps the storage cells past its length: different shadows give
different values.  Mutant: `nestedStorageHeaderValue` replaces the shadow by the empty one. -/
theorem nestedStorageHeaderValue_shadow {primitive : PrimTy}
    {rows : List (Backend.MemoryCopies.PrimitiveStorageRow primitive)}
    {bounded : rows.length < Evm.W} {s t : SList (.ref (.array (.prim primitive)))}
    (h : Backend.MemoryCopies.nestedStorageHeaderValue primitive rows bounded s =
      Backend.MemoryCopies.nestedStorageHeaderValue primitive rows bounded t) : s = t := by
  cases h
  rfl

end Solidity.MutationKillsBackendMemory

/-- info: 'Solidity.MutationKillsBackendMemory.calldataBoolPayload_reference' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendMemory.calldataBoolPayload_reference
/-- info: 'Solidity.MutationKillsBackendMemory.calldataUintPayload_reference' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendMemory.calldataUintPayload_reference
/-- info: 'Solidity.MutationKillsBackendMemory.calldataUints_missing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendMemory.calldataUints_missing
/-- info: 'Solidity.MutationKillsBackendMemory.fixedUintIncrementOp_isPre' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendMemory.fixedUintIncrementOp_isPre
/-- info: 'Solidity.MutationKillsBackendMemory.fixedUintDecrementOp_isPre' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendMemory.fixedUintDecrementOp_isPre
/-- info: 'Solidity.MutationKillsBackendMemory.nestedStorageHeaderValue_shadow' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendMemory.nestedStorageHeaderValue_shadow
