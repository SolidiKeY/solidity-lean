import Solidity.Storage.Representation.Transport
import Solidity.Backend.Passes.Bytes.Stage
import Solidity.Yul.World.LoadV2Port
import Solidity.Backend.Passes.ClosedValues
import Solidity.Evm.MachineV3
import Solidity.Backend.MemoryOps.PhysicalByteJournal
import Solidity.Backend.Failure.Correct
import Solidity.Backend.Scalar.Shifts
import Solidity.Backend.Payments.CompilerExact

/-! Kernel controls for terminal local lifetime, with two distinct nonzero images.
These are component executions, not a whole Producer or rollback theorem. -/
namespace Solidity.Examples.Backend.BytesFullMachine.TerminalLifetime
open Solidity.Backend
open Solidity.Backend.Passes.Bytes.FullMachine
open Solidity.Backend.Passes.Bytes.FullMachine.V2
open Solidity.Backend.Passes.Bytes.FullMachine.V2.TerminalLifetime

abbrev locals : Ctx := [.val .uint, .val .uint]
def inner : Idx locals (.val .uint) := .here
def outer : Idx locals (.val .uint) := .there .here

def seven : Fin Evm.W := ⟨7, by decide⟩
def nine : Fin Evm.W := ⟨9, by decide⟩
def memory : Solidity.Backend.Environment.Memory :=
  Solidity.Backend.Environment.writeBytes
    (Solidity.Backend.Environment.writeBytes (fun _ => 0xa5) 160 (Semantics.wordBytes seven.val))
    192 (Semantics.wordBytes nine.val)

/-- The images are inhabited, nonzero and at distinct local coordinates. -/
theorem images :
    HeapRepresentation.CellImage memory (Evm.lvl 0 outer) seven ∧
    HeapRepresentation.CellImage memory (Evm.lvl 0 inner) nine ∧
    (PhysicalFit.Owner.cell outer).start ≠ (PhysicalFit.Owner.cell inner).start ∧
    seven.val ≠ 0 ∧ nine.val ≠ 0 := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · exact (HeapRepresentation.CellImage.written (fun _ => 0xa5) 0 seven).write_other
      nine.val (by decide : (0 : Nat) ≠ 1)
  · exact HeapRepresentation.CellImage.written _ 1 nine

/-- Both empty-revert and panic writes retain both inhabited full-word images. -/
theorem both_images (assertion : Bool) :
    HeapRepresentation.CellImage
      (Solidity.Backend.Failure.Slice.putBytes memory 0 (CheckFragment.input assertion).bytes)
      (Evm.lvl 0 outer) seven ∧
    HeapRepresentation.CellImage
      (Solidity.Backend.Failure.Slice.putBytes memory 0 (CheckFragment.input assertion).bytes)
      (Evm.lvl 0 inner) nine :=
  ⟨local_image assertion outer images.1, local_image assertion inner images.2.1⟩

/-- Controls include both actual failure payloads. -/
theorem payloads :
    (CheckFragment.input false).observation = .revert [] ∧
    (CheckFragment.input true).observation = .revert (Semantics.encodePanic 1) := by
  constructor <;> rfl

/-- The panic overwrites scratch byte zero of the marked initial memory. -/
theorem scratch_changed :
    Solidity.Backend.Failure.Slice.putBytes memory 0 (CheckFragment.input true).bytes 0 ≠ memory 0 := by
  decide +kernel

/-- An arbitrary surrounding program executes from the marked memory, reaching
both preserved nonzero images for either failure payload. -/
theorem executed (assertion : Bool) (suffix : Program) (before after : List UInt8)
    (s : Solidity.Backend.Passes.Bytes.FullMachine.V2.State) (pc : s.pc = before.length) (initial : s.data.memory = memory)
    (capacity : s.data.stack.length + 2 ≤ 1024) :
    ∃ reached : Solidity.Backend.Passes.Bytes.FullMachine.V2.State,
      (∃ n, checkedAdvance n
        (before ++ (encode (Solidity.Backend.Failure.emit 0 (CheckFragment.input assertion) ++ suffix) ++ after))
        s = some (reached, some (.completed (CheckFragment.input assertion).observation))) ∧
      HeapRepresentation.CellImage reached.data.memory (Evm.lvl 0 outer) seven ∧
      HeapRepresentation.CellImage reached.data.memory (Evm.lvl 0 inner) nine := by
  obtain ⟨used, _, actual, _, kept⟩ := emitted_trace assertion suffix before after s pc
    (CheckFragment.input_fits assertion) capacity
  refine ⟨_, ⟨_, actual⟩, kept outer seven ?_, kept inner nine ?_⟩
  · rw [initial]; exact images.1
  · rw [initial]; exact images.2.1

/-- Each Boolean selection instantiates an executed control, not an observation premise. -/
theorem both_executed (suffix : Program) (before after : List UInt8)
    (s : Solidity.Backend.Passes.Bytes.FullMachine.V2.State) (pc : s.pc = before.length) (initial : s.data.memory = memory)
    (capacity : s.data.stack.length + 2 ≤ 1024) :
    ∀ assertion ∈ [false, true], ∃ reached : Solidity.Backend.Passes.Bytes.FullMachine.V2.State,
      (∃ n, checkedAdvance n
        (before ++ (encode (Solidity.Backend.Failure.emit 0 (CheckFragment.input assertion) ++ suffix) ++ after))
        s = some (reached, some (.completed (CheckFragment.input assertion).observation))) ∧
      HeapRepresentation.CellImage reached.data.memory (Evm.lvl 0 outer) seven ∧
      HeapRepresentation.CellImage reached.data.memory (Evm.lvl 0 inner) nine := by
  intro assertion _
  exact executed assertion suffix before after s pc initial capacity

#print axioms images
#print axioms both_images
#print axioms payloads
#print axioms scratch_changed
#print axioms executed
#print axioms both_executed
end Solidity.Examples.Backend.BytesFullMachine.TerminalLifetime
