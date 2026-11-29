import Solidity.Backend.Passes.Bytes.FullMachine.Transport
import Solidity.Storage.Representation.Transport

/-!
# Numeric storage instruction adapter

Reuse the existing numeric store and update, with intrinsic scalar words at
instruction boundaries. This is an independent instruction component, not a
symbolic-slot realization or compiler agreement theorem. No hash injectivity,
footprint or accepted-entry premise is introduced by executing a numeric key.
Unsupported instructions and underflow are still outer refusal here; the full
machine must classify them before dispatch, not retry another interpreter.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine

abbrev WordStore := Solidity.Storage.Representation.WordStore

/-- Only the stack protocol is new; storage updates use the existing operation. -/
def storageStep (i : Instr) (stack : Scalar.Stack) (store : WordStore) :
    Option (Scalar.Stack × WordStore) :=
  match i, stack with
  | .op .SLOAD, address :: tail =>
      some (Scalar.encodeValue .uint (store address.toNat) :: tail, store)
  | .op .SSTORE, address :: value :: tail =>
      some (tail, Solidity.Storage.Representation.writeWord store address.toNat
        (environmentWord value))
  | _, _ => none

/-- A reached store followed by a load of its numeric key recovers every bit. -/
theorem storage_read_after_write (store : WordStore) (address value : Scalar.Word)
    (tail : Scalar.Stack) :
    (storageStep (.op .SSTORE) (address :: value :: tail) store).bind
      (fun result => storageStep (.op .SLOAD) (address :: result.1) result.2) =
    some (value :: tail, Solidity.Storage.Representation.writeWord store
      address.toNat (environmentWord value)) := by
  simp only [storageStep, Option.bind_some, Solidity.Storage.Representation.writeWord,
    ite_true, encode_environmentWord]

/-- The exact store result changes no other numeric address. -/
theorem storage_write_frame (store next : WordStore) (address value : Scalar.Word)
    (tail result : Scalar.Stack) (key : Nat)
    (run : storageStep (.op .SSTORE) (address :: value :: tail) store =
      some (result, next)) (other : key ≠ address.toNat) : next key = store key := by
  simp only [storageStep, Option.some.injEq, Prod.mk.injEq] at run
  rw [← run.2]
  exact if_neg other

/-- A read retains the entire store, not just a finite selected footprint. -/
theorem storage_read_preserves (store next : WordStore) (stack result : Scalar.Stack)
    (run : storageStep (.op .SLOAD) stack store = some (result, next)) :
    next = store := by
  cases stack with
  | nil => cases run
  | cons address tail =>
      simp only [storageStep, Option.some.injEq, Prod.mk.injEq] at run
      exact run.2.symm

#print axioms storage_read_after_write
#print axioms storage_write_frame
#print axioms storage_read_preserves

end Solidity.Backend.Passes.Bytes.FullMachine
