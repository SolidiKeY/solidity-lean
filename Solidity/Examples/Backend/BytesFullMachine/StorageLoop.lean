import Solidity.Backend.Scalar.Typed
import Solidity.Storage.Representation.Transport
import Solidity.Backend.Environment.Composition
import Solidity.Backend.LabelExec.Fragment
import Solidity.Backend.Failure.Slice
import Solidity.Backend.Scalar.Shifts
import Solidity.Backend.Passes.Bytes.Stage

/-! An actual fetched backward loop that changes numeric persistent storage.
This is a gasless machine control, not a compiler/source loop correspondence
claim. The same original stack tail, byte memory and frame survive each round. -/
namespace Solidity.Examples.Backend.BytesFullMachine.StorageLoop

open Solidity Backend
open Backend.Passes.Bytes.FullMachine
open Backend.Passes.Bytes.FullMachine.V2

def program : Program :=
  [.op .JUMPDEST, .push ⟨0, by decide⟩ #v[], .op .SLOAD,
   .push ⟨1, by decide⟩ #v[1], .op .ADD, .push ⟨0, by decide⟩ #v[],
   .op .SSTORE, .push ⟨0, by decide⟩ #v[], .op .JUMP]

def code : List UInt8 := encode program

/-- Expected numeric storage change, expressed using the existing word/update operations. -/
def increment (store : WordStore) : WordStore :=
  Solidity.Storage.Representation.writeWord store 0
    (environmentWord (1 + Scalar.encodeValue .uint (store 0)))

/-- One round executes all nine instructions, including the validated backedge. -/
theorem iteration (s : V2.State) (capacity : s.data.stack.length + 2 ≤ 1024) :
    checkedAdvance 9 code { s with pc := 0 } =
      some ({ s with pc := 0, storage := increment s.storage }, none) := by
  have h0 : s.data.stack.length ≤ 1024 := by omega
  have h1 : s.data.stack.length + 1 ≤ 1024 := by omega
  have dest : validJumpdest code 0 = true := by
    simpa only [List.append_nil, offset, List.take_zero, size, List.map_nil, List.sum_nil]
      using validJumpdest_encode_append program [] (k := 0) (by rfl)
  change validJumpdest [Op.JUMPDEST.code, pushCode 0, Op.SLOAD.code, pushCode 1,
    1, Op.ADD.code, pushCode 0, Op.SSTORE.code, pushCode 0, Op.JUMP.code] 0 = true at dest
  simp [checkedAdvance, runFor, checkedStep, checkedEffect, checkedResult,
    supported, LabelExec.arity, LabelExec.numericArity, effect, component, liftControl, State.control, State.withControl,
    storageEffect, storageStep, LabelExec.effect, Scalar.step, Scalar.numericStep,
    Scalar.unary, Scalar.binary, Scalar.applyBinary, Scalar.immediate,
    code, program, encode, Instr.encode, Instr.size, Creation.fetch,
    Op.pushWidth_code, Op.ofCode_code, pushWidth_pushCode, ofBytesBE,
    h0, h1, capacity, dest, resume, increment]

/-- The storage sequence describes results, not a second instruction evaluator. -/
def stores (initial : WordStore) : Nat → WordStore
  | 0 => initial
  | n + 1 => increment (stores initial n)

theorem divergent (s : V2.State) (capacity : s.data.stack.length + 2 ≤ 1024) :
    Diverges code { s with pc := 0 } := by
  let states : Nat → V2.State := fun n => { s with pc := 0, storage := stores s.storage n }
  apply diverges_of_blocks code states 9 (by decide)
  intro n
  exact iteration (states n) capacity

/-- The unchanged numeric addresses are framed through every iteration. -/
theorem stores_frame (initial : WordStore) (n key : Nat) (other : key ≠ 0) :
    stores initial n key = initial key := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [stores, increment, Solidity.Storage.Representation.writeWord,
      if_neg other] using ih

/-- An inhabited slot-value control proves the round can change persistent state. -/
theorem increment_changes_zero (store : WordStore)
    (zero : store 0 = environmentWord (0 : Scalar.Word)) : increment store ≠ store := by
  intro same
  have observed := congrArg (fun f : WordStore => f 0) same
  simp only [increment, Solidity.Storage.Representation.writeWord, ite_true,
    zero, encode_environmentWord] at observed
  have words := congrArg (Scalar.encodeValue .uint) observed
  simp only [encode_environmentWord] at words
  exact (by decide : (1 : Scalar.Word) ≠ 0) words

theorem zero_store_changes :
    increment (fun _ => environmentWord (0 : Scalar.Word)) ≠
      (fun _ => environmentWord (0 : Scalar.Word)) := increment_changes_zero _ rfl

#print axioms zero_store_changes
#print axioms increment_changes_zero

#print axioms iteration
#print axioms divergent
#print axioms stores_frame

end Solidity.Examples.Backend.BytesFullMachine.StorageLoop
