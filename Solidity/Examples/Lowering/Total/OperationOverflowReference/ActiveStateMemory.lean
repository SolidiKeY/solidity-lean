import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryReads
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.History

/-! Complete-state controls for the active heap write/read. -/
namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.ActiveStateMemory
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
open ActiveMemorySequence

private def env : Env := ⟨[]⟩

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

/-- An overflowed `uint8` value staged as a wide native integer; it has no Source projection. -/
private def pending :
    Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal
      env.layout (.int .u8) :=
  .wideInt false (.int 256 (by decide))

/-- `uint8[1] memory` holding zero. -/
private def array : HeapView env :=
  ((HeapView.ofHeap initial.heap).alloc
    ⟨.array .memory (.int .u8) (some 1),
      .array 1 (by intro m h; cases h; rfl) (fun _ => .val (.original (intWrap .u8 0)))⟩).1

/-- Space 3 is active and space 0 is an inactive space; both hold an array at address 0.
    The active local frame already holds the pending wide value. -/
private def input : StageState env [.int .u8] :=
  let base : StageState env [.int .u8] :=
    ⟨.ofSource (.cons (intWrap (D := env.layout) .u8 0) .nil) initial, 0, .empty⟩
  let withLocal : StageState env [.int .u8] :=
    { base with core := { base.core with active := { base.core.active with
      values := .cons pending .nil } } }
  { withLocal with core := { withLocal.core with
      heaps := [(3, array), (0, array)], activeHeap := 3, nextHeap := 4 } }

private def readZero (spaces : HeapSpaces env) (id : Nat) :=
  (spaces.get id).map fun heap => heap.element 0 0 (.int .u8)

/-- `uint8[1] memory a; a[0] = x; return a[0];` with `x` an unchecked overflow (256)
    still pending: the wide value is stored and read back through the alias, the saved
    space keeps zero, and the complete returned state is the input with only the
    registry replaced; the pending local stays unprojected. -/
theorem pending_wide_aliased_read_after_write :
    let result := writeReadState input 0 0 0 0 pending (.int .u8)
    result.map (·.1) = some (.ok pending) ∧
      result.map (fun r => readZero r.2.core.spaces 3) = some (some (.ok pending)) ∧
      result.map (fun r => readZero r.2.core.spaces 0) =
        some (some (.ok (.original (intWrap .u8 0)))) ∧
      result.map (·.2) = some (withSpaces input ⟨[(3, (array.setElement 0 0 pending).2),
        (3, array), (0, array)], 3, 4⟩) ∧
      result.map (fun r => project (r.2.core.active.values.get .here)) = some none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `a[1] = x` on `uint8[1]` reverts with the index panic before the dangling read of
    address 4; the complete input state is returned unchanged. -/
theorem first_operation_failure_returns_input :
    writeReadState input 0 1 4 0 pending (.int .u8) =
      some (.error (.revert (Source.panicData .index)), input) := rfl

/-- `a[0] = x` succeeds, then reading address 4 is stuck; the exact error is returned
    with the completed write retained in the complete state. -/
theorem read_failure_retains_write :
    writeReadState input 0 0 4 0 pending (.int .u8) =
      some (.error (.stuck "dangling memory reference"),
        withSpaces input ⟨[(3, (array.setElement 0 0 pending).2),
          (3, array), (0, array)], 3, 4⟩) := rfl

/-- With any history of any length and the pending local in place, the general laws give
    the same complete results: failure returns the input, and a read failure keeps the
    write while the history, locals and journal stay those of the input. -/
theorem arbitrary_history_controls (n : Nat) (h : History env n) :
    let s : StageState env [.int .u8] := ⟨input.core, n, h⟩
    writeReadState s 0 1 4 0 pending (.int .u8) =
        some (.error (.revert (Source.panicData .index)), s) ∧
      writeReadState s 0 0 4 0 pending (.int .u8) =
        some (.error (.stuck "dangling memory reference"),
          withSpaces s (s.core.spaces.replaceActive (array.setElement 0 0 pending).2)) ∧
      (withSpaces s (s.core.spaces.replaceActive (array.setElement 0 0 pending).2)).history = h ∧
      (withSpaces s (s.core.spaces.replaceActive (array.setElement 0 0 pending).2)).core.active =
        input.core.active ∧
      (withSpaces s (s.core.spaces.replaceActive (array.setElement 0 0 pending).2)).core.journal =
        input.core.journal := by
  intro s
  have active : s.core.spaces.get s.core.spaces.active = some array := rfl
  have retained := withSpaces_retained s (s.core.spaces.replaceActive (array.setElement 0 0 pending).2)
  exact ⟨writeReadState_write_error s active 0 1 4 0 pending _ rfl,
    writeReadState_write_ok s active 0 0 4 0 pending _ rfl,
    retained.2.2.2.2.2.2.2.2.2.2, retained.2.2.2.1, retained.2.2.2.2.2.2.1⟩

/-- The same write/read with the active space missing stays an outer `none`. -/
theorem absent_active_heap :
    writeReadState { input with core := { input.core with activeHeap := 7 } }
      0 0 0 0 pending (.int .u8) = none :=
  writeReadState_absent _ 0 0 0 0 pending _ rfl

#print axioms withSpaces_retained
#print axioms writeReadState_absent
#print axioms writeReadState_write_error
#print axioms writeReadState_write_ok
#print axioms writeReadState_exact
#print axioms writeReadState_reachable
#print axioms writeReadState_source
#print axioms pending_wide_aliased_read_after_write
#print axioms first_operation_failure_returns_input
#print axioms read_failure_retains_write
#print axioms arbitrary_history_controls
#print axioms absent_active_heap

end Solidity.Examples.Lowering.Total.OperationOverflowReference.ActiveStateMemory
