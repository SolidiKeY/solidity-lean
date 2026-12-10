import Solidity.Backend.Passes.Bytes.FullMachine.PhysicalFit
import Solidity.Backend.Passes.Bytes.FullMachine.TerminalEmission
import Solidity.Backend.Passes.Bytes.FullMachine.HeapRepresentation

/-! Terminal scratch writes preserve assigned local words. This component advances
`Solidity.Goals.compilerTotal`; it does not discharge producer, physical-fit or
capacity obligations. Scratch really is overwritten; environment-prefix lifetime,
rollback and global producer agreement are not claimed. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.TerminalLifetime

/-- A bounded prefix write leaves the complete subsequent read unchanged. -/
theorem prefix_read (memory : Environment.Memory) (a : Nat) (bytes : List UInt8)
    (start count : Nat) (bounded : a + bytes.length ≤ start) :
    Environment.readMemory (Failure.Slice.putBytes memory a bytes) start count =
      Environment.readMemory memory start count := by
  apply MemoryOps.Physical.readMemory_congr
  intro j _
  exact Failure.Slice.putBytes_frame memory a (start + j) bytes (Or.inr (by omega))

/-- Both failure payloads preserve every byte of any assigned typed local. -/
theorem local_read {Γ : Ctx} (assertion : Bool) (memory : Environment.Memory)
    {t : LTy} (i : Idx Γ t) :
    Environment.readMemory
      (Failure.Slice.putBytes memory 0 (CheckFragment.input assertion).bytes)
      (PhysicalFit.Owner.cell i).start 32 =
      Environment.readMemory memory (PhysicalFit.Owner.cell i).start 32 :=
  prefix_read memory 0 _ _ 32 (PhysicalFit.scratch_cell assertion i)

/-- An inhabited numeric image at an assigned coordinate keeps its entire word. -/
theorem local_image {Γ : Ctx} (assertion : Bool) {memory : Environment.Memory}
    {t : LTy} (i : Idx Γ t) {w : Fin Evm.W}
    (image : HeapRepresentation.CellImage memory (Evm.lvl 0 i) w) :
    HeapRepresentation.CellImage
      (Failure.Slice.putBytes memory 0 (CheckFragment.input assertion).bytes)
      (Evm.lvl 0 i) w := by
  unfold HeapRepresentation.CellImage at *
  change Environment.readMemory _ (PhysicalFit.Owner.cell i).start 32 = _
  rw [local_read]
  exact image

/-- The actual checked emitter reaches the exact overwritten state and payload,
while every assigned local read and every existing local image survives. -/
theorem emitted_trace (assertion : Bool) (suffix : Program)
    (before after : List UInt8) (s : State) (pc : s.pc = before.length)
    (fits : Failure.Fits 0 (CheckFragment.input assertion).bytes)
    (capacity : s.data.stack.length + 2 ≤ 1024) :
    ∃ used, used ≤ (Failure.emit 0 (CheckFragment.input assertion) ++ suffix).length ∧
      let reached := s.withData
        (size ((Failure.emit 0 (CheckFragment.input assertion) ++ suffix).take used))
        { s.data with memory := Failure.Slice.putBytes s.data.memory 0 (CheckFragment.input assertion).bytes }
      checkedAdvance (Failure.emit 0 (CheckFragment.input assertion) ++ suffix).length
        (before ++ (encode (Failure.emit 0 (CheckFragment.input assertion) ++ suffix) ++ after))
        s = some (reached, some (.completed (CheckFragment.input assertion).observation)) ∧
      (∀ {Γ : Ctx} {t : LTy} (i : Idx Γ t),
        Environment.readMemory reached.data.memory (PhysicalFit.Owner.cell i).start 32 =
          Environment.readMemory s.data.memory (PhysicalFit.Owner.cell i).start 32) ∧
      (∀ {Γ : Ctx} {t : LTy} (i : Idx Γ t) (w : Fin Evm.W),
        HeapRepresentation.CellImage s.data.memory (Evm.lvl 0 i) w →
        HeapRepresentation.CellImage reached.data.memory (Evm.lvl 0 i) w) := by
  obtain ⟨used, bound, actual⟩ :=
    emitted_checked_trace 0 (CheckFragment.input assertion) suffix before after s pc fits capacity
  exact ⟨used, bound, actual, fun i => local_read assertion s.data.memory i,
    fun i _ image => local_image assertion i image⟩

/-- Bidirectional finite-exit characterization retains the exact reached state;
its local preservation follows from execution, without a supplied observation. -/
theorem emitted_iff (assertion : Bool) (suffix : Program)
    (before after : List UInt8) (s : State) (pc : s.pc = before.length)
    (fits : Failure.Fits 0 (CheckFragment.input assertion).bytes)
    (capacity : s.data.stack.length + 2 ≤ 1024) :
    ∃ used, used ≤ (Failure.emit 0 (CheckFragment.input assertion) ++ suffix).length ∧
      ∀ (reached : State) (outcome : Exit),
        (∃ n, checkedAdvance n
          (before ++ (encode (Failure.emit 0 (CheckFragment.input assertion) ++ suffix) ++ after))
          s = some (reached, some outcome)) ↔
        reached = s.withData
          (size ((Failure.emit 0 (CheckFragment.input assertion) ++ suffix).take used))
          { s.data with memory := Failure.Slice.putBytes s.data.memory 0 (CheckFragment.input assertion).bytes } ∧
        outcome = .completed (CheckFragment.input assertion).observation ∧
        (∀ {Γ : Ctx} {t : LTy} (i : Idx Γ t),
          Environment.readMemory reached.data.memory (PhysicalFit.Owner.cell i).start 32 =
            Environment.readMemory s.data.memory (PhysicalFit.Owner.cell i).start 32) ∧
        (∀ {Γ : Ctx} {t : LTy} (i : Idx Γ t) (w : Fin Evm.W),
          HeapRepresentation.CellImage s.data.memory (Evm.lvl 0 i) w →
          HeapRepresentation.CellImage reached.data.memory (Evm.lvl 0 i) w) := by
  obtain ⟨used, bound, exits⟩ :=
    emitted_checked_iff 0 (CheckFragment.input assertion) suffix before after s pc fits capacity
  refine ⟨used, bound, fun reached outcome => ⟨?_, ?_⟩⟩
  · intro actual
    obtain ⟨rfl, rfl⟩ := (exits reached outcome).mp actual
    exact ⟨rfl, rfl, fun i => local_read assertion s.data.memory i,
      fun i _ image => local_image assertion i image⟩
  · rintro ⟨state, result, _⟩
    exact (exits reached outcome).mpr ⟨state, result⟩

#print axioms prefix_read
#print axioms local_read
#print axioms local_image
#print axioms emitted_trace
#print axioms emitted_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2.TerminalLifetime
