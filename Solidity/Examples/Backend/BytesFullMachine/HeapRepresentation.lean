import Solidity.Evm.MachineV3
import Solidity.Backend.MemoryOps.PhysicalByteJournal
import Solidity.Storage.Representation.Transport
import Solidity.Backend.Passes.Bytes.Stage
import Solidity.Yul.World.LoadV2Port
import Solidity.Backend.Passes.ClosedValues
import Solidity.Backend.Payments.CompilerExact

/-!
# Checks for the byte realization of the source-intrinsic heap

Consumers of `Solidity.Backend.Passes.Bytes.FullMachine.V2.HeapRepresentation`:
the existing compiler inputs supply the realization, the relation is not vacuous,
actual byte stores establish images, and accepted runs and `LOGn` sit exactly at
the stated coverage boundary. Nothing here selects a layout or narrows a domain.
-/
namespace Solidity.Examples.Backend.BytesFullMachine.HeapRepresentation

open Solidity.Backend Solidity.Backend.Passes Solidity.Backend.Passes.Bytes.FullMachine.V2
open Solidity.Backend.Passes.Bytes.FullMachine.V2.HeapRepresentation
open Solidity.Evm (Machine W)

/-- The existing `.objects` compiler input yields the complete byte heap image. -/
theorem objects_input_image {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (out : Evm.Memory.Objects.CompiledProg b F P) {base : Nat → Fin W}
    {σ : Solidity.State C Γ} {m : Machine}
    (input : (Evm.Compiler.Compilation.objects out).Input L frame base σ m) :
    HeapImage σ.heap base (EntryRelocation.memory σ (NumericMemory.bytes (numeric m))) :=
  (state_realized input.1).1

/-- A complete allocator places the cursor's bytes at the free-pointer cell. -/
theorem allocator_cursor_image {C : Contract} {Γ : Ctx} (σ : Solidity.State C Γ)
    {base : Nat → Fin W} {frame : Nat} {cursor : Fin W} {m : Machine}
    (allocator : Evm.Memory.Objects.AllocatorRepr σ.heap base frame cursor m) :
    CellImage (EntryRelocation.memory σ (NumericMemory.bytes (numeric m))) 0 cursor :=
  (free_pointer_image allocator.free (entry_realizes σ m fun _ => True)).1 trivial

/-- Control: the relation constrains bytes. All-zero memory does not realize a
machine whose cell 0 holds the word one. -/
theorem zero_not_realizes :
    ¬ Realizes (fun _ => True) { Machine.init with mem := fun _ => .val ⟨1, by decide⟩ }
      (fun _ => 0) := by
  intro realized
  have image := realized 0 trivial ⟨1, by decide⟩ rfl
  have last := congrArg (fun bytes : List UInt8 => bytes[31]?) image
  revert last
  decide

/-- An actual fetched byte store leaves the stored word's exact image. -/
theorem store_image {live : Nat → Prop} {m : Machine} (s : Bytes.FullMachine.V2.State)
    (h : Realizes live m s.data.memory) (before after : List UInt8)
    (address : Scalar.Word) (target : Nat) (w : Fin W) (tail : Scalar.Stack)
    (member : live target) (coordinate : address.toNat = 160 + 32 * target)
    (capacity : tail.length + 2 ≤ 1024) :
    ∃ t : Bytes.FullMachine.V2.State, checkedAdvance 2 (before ++ (encode (WordWrite.code address) ++ after))
        (s.withControl ⟨before.length, BitVec.ofFin w :: tail⟩) = some (t, none) ∧
      CellImage t.data.memory target w := by
  obtain ⟨t, run, _, _, _, realized⟩ :=
    store_realizes s h before after address target w tail coordinate capacity
  exact ⟨t, run, realized target member w
    (by simp only [Evm.Memory.writeMachine, Evm.upd_same])⟩

/-- Intrinsic stack changes never disturb the realization. -/
theorem push_realizes {live : Nat → Prop} {m : Machine} {memory : Environment.Memory}
    (h : Realizes live m memory) (word : Evm.Word) : Realizes live (m.push word) memory :=
  h.mem_eq rfl

/-- A later write through another cell keeps the earlier word, in order. -/
theorem second_write_keeps_first {live : Nat → Prop} {m : Machine}
    {memory : Environment.Memory} (h : Realizes live m memory) (first second : Nat)
    (v w : Fin W) (distinct : first ≠ second) (member : live first) :
    CellImage (Environment.writeBytes
      (Environment.writeBytes memory (160 + 32 * first) (Semantics.wordBytes v.val))
      (160 + 32 * second) (Semantics.wordBytes w.val)) first v :=
  ((h.write first v).write second w) first member v
    (by simp only [Evm.Memory.writeMachine, Evm.upd_other _ _ distinct, Evm.upd_same])

/-- Every accepted byte run hands the heap image on unchanged. -/
theorem accepted_heap_image {ir : List Evm.Instr} {n : Nat}
    (accepted : Bytes.Accepted ir n) (s final : Bytes.FullMachine.V2.State) (input : Scalar.Stack)
    (height : input.length = n) (exit : Exit)
    (observed : ObservesBytes accepted.bytes (s.withControl ⟨0, input⟩)
      (.finite final exit))
    {H : HTy} {hp : Heap H} {base : Nat → Fin W}
    (image : HeapImage hp base s.data.memory) : HeapImage hp base final.data.memory := by
  rw [(accepted_preserves accepted s final input height exit observed).1]
  exact image

/-- Boundary: a program that reaches `LOG0` is observed as a coverage refusal,
so no byte observation in this model carries an emitted log. -/
theorem log_program_refused (s : Bytes.FullMachine.V2.State) (tail : List UInt8) (start : s.pc = 0) :
    ObservesBytes ((Instr.op (.LOG 0)).encode ++ tail) s .refused := by
  refine ⟨1, ?_⟩
  have fetch := LabelExec.fetch_prefix [] (.op (.LOG 0)) tail
  rw [checkedAdvance, runFor_one, checkedStep_fetch _ s (.op (.LOG 0)) tail
    (by rw [start]; simp only [List.length_append, Instr.length_encode, Instr.size]; omega)
    (by simpa only [start, List.nil_append, List.length_nil] using fetch)]
  exact log_refused _ 0 s

#print axioms objects_input_image
#print axioms allocator_cursor_image
#print axioms zero_not_realizes
#print axioms store_image
#print axioms push_realizes
#print axioms second_write_keeps_first
#print axioms accepted_heap_image
#print axioms log_program_refused

end Solidity.Examples.Backend.BytesFullMachine.HeapRepresentation
