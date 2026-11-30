import Solidity.Backend.Passes.Bytes.FullMachine.LocalCoordinates
import Solidity.Backend.Passes.Bytes.FullMachine.EnvironmentIsolation

/-!
# First default uint local at an arbitrary intrinsic base

A concrete local component: the unchanged intrinsic declaration writes cell b,
while static bytes write the first relative slot after metadata. Reuse existing
source/intrinsic simulation and checked-store composition. No universal frame,
heap-pointer relocation, compiler-wide capacity or full Producer is inferred.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.FirstLocal

/-- Static zero initialization, independent of intrinsic b and runtime state. -/
def code : Program := [Scalar.pushWord 0] ++ WordWrite.code 160

theorem intrinsic (C : Contract) (x : Var) (b : Nat) (machine : Evm.Machine) :
    Evm.run (Evm.compileStmt b (C := C) (Γ := []) (.declLocal .uint x none)) machine =
      .ok { machine with mem := Evm.upd machine.mem b (.val (Evm.wmod 0)) } 0 := rfl

/-- The selected intrinsic write is relative cell zero, without a bound on b. -/
theorem relative_write (b : Nat) (machine : Evm.Machine) :
    LocalCoordinates.view b (Evm.upd machine.mem b (.val (Evm.wmod 0))) =
      Evm.upd (LocalCoordinates.view b machine.mem) 0 (.val (Evm.wmod 0)) := by
  simpa only [Nat.add_zero] using LocalCoordinates.update b 0 machine.mem (.val (Evm.wmod 0))

/-- Actual three-step execution, preserving the complete reached byte state. -/
theorem placed (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (capacity : tail.length + 2 ≤ 1024) :
    checkedAdvance 3 (before ++ (encode code ++ after))
      (s.withControl ⟨before.length, tail⟩) =
      some (WordWrite.result s (before.length + 67) 160 0 tail, none) := by
  have first := WordRead.push before (encode (WordWrite.code 160) ++ after) s 0 tail
    (by omega)
  have second := WordWrite.placed (before ++ (Scalar.pushWord 0).encode) after s 160 0 tail
    capacity
  change checkedAdvance (1 + 2) _ _ = _
  rw [checkedAdvance_add]
  simp only [code, encode_append, encode_cons, encode_nil, List.nil_append,
    List.append_nil, List.append_assoc] at *
  rw [first]
  simp only [Option.bind_some, resume]
  simpa only [List.length_append, Instr.length_encode, Scalar.pushWord, Instr.size,
    Nat.add_assoc] using second

/-- Complete observation equivalence after actual initialization. -/
theorem observes_iff (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (capacity : tail.length + 2 ≤ 1024) (observation : ByteObservation) :
    ObservesBytes (before ++ (encode code ++ after))
      (s.withControl ⟨before.length, tail⟩) observation ↔
    ObservesBytes (before ++ (encode code ++ after))
      (WordWrite.result s (before.length + 67) 160 0 tail) observation :=
  observesBytes_prefix_iff _ _ _ 3 (placed before after s tail capacity) observation

/-- Existing source/intrinsic correctness paired with actual byte initialization.
The local byte capacity condition does not restrict compiler acceptance. -/
theorem source_and_bytes {C : Contract} {F : Evm.Frag []} {b L : Nat}
    {source : Solidity.State C []} {machine : Evm.Machine}
    (sim : Evm.Sim C L b F source machine)
    (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (capacity : tail.length + 2 ≤ 1024) :
    Evm.StmtOut C L b (F.push (.val .uint) .ok) false false false
      (Solidity.TRun.declLocal .uint none source)
      (.ok { machine with mem := Evm.upd machine.mem b (.val (Evm.wmod 0)) } 0) machine ∧
    checkedAdvance 3 (before ++ (encode code ++ after))
      ((EnvironmentIsolation.entry source s).withControl ⟨before.length, tail⟩) =
      some (WordWrite.result (EnvironmentIsolation.entry source s)
        (before.length + 67) 160 0 tail, none) := by
  constructor
  · simpa only [List.length_nil, Nat.add_zero] using Evm.declLocal_sim .uint none sim rfl
  · exact placed before after (EnvironmentIsolation.entry source s) tail capacity

/-- The actual new word occupies the selected relative slot. -/
theorem image {C : Contract} (source : Solidity.State C []) (s : State)
    (pc : Nat) (tail : Scalar.Stack) :
    Environment.readMemory
      (WordWrite.result (EnvironmentIsolation.entry source s) pc 160 0 tail).data.memory
      160 32 = Semantics.wordBytes 0 :=
  WordWrite.image (EnvironmentIsolation.entry source s) pc 160 0 tail

/-- Initializing the first local leaves every installed metadata image intact. -/
theorem metadata {C : Contract} (source : Solidity.State C []) (s : State)
    (pc : Nat) (tail : Scalar.Stack) (key : EnvKey) :
    Environment.readMemory
      (WordWrite.result (EnvironmentIsolation.entry source s) pc 160 0 tail).data.memory
      (EnvironmentEntry.address key).toNat 32 =
      Semantics.wordBytes (Scalar.encodeValue .uint (source.envVal key)).toNat :=
  EnvironmentIsolation.write_image source s.data.memory 160 (Semantics.wordBytes 0)
    (Nat.le_refl 160) key

#print axioms intrinsic
#print axioms relative_write
#print axioms placed
#print axioms observes_iff
#print axioms source_and_bytes
#print axioms image
#print axioms metadata

end Solidity.Backend.Passes.Bytes.FullMachine.V2.FirstLocal
