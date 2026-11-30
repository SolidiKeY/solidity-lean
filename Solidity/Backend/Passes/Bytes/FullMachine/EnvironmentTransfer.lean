import Solidity.Backend.Passes.Bytes.FullMachine.EnvironmentInput
import Solidity.Backend.Passes.Bytes.FullMachine.WordWrite

/-!
# Source/intrinsic environment values through checked byte accesses

Local composition for `Solidity.Goals.compilerTotal` under H3146/H3153. The
intrinsic run determines the full runtime operand; emitted code still depends
only on its static address. Byte entry initialization/provenance, isolation and
compiler-wide capacity are not inferred from these local component theorems.
No physical Frame change, new acceptance premise or global interface is frozen.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentTransfer

/-- An image of the actual intrinsic result reads as the original source value. -/
theorem read {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (key : EnvKey)
    (before after : List UInt8) (s : State) (address : Scalar.Word) (tail : Scalar.Stack)
    (capacity : tail.length + 1 ≤ 1024) :
    ∃ word : Fin Evm.W,
      Evm.run (Evm.compileSimple b (Simple.env (C := C) (Γ := Γ) key rfl)) machine =
        .ok (machine.push (.val word)) 0 ∧
      (Environment.readMemory s.data.memory address.toNat 32 = Semantics.wordBytes word.val →
        checkedAdvance 2 (before ++ (encode (WordRead.code address) ++ after))
          (s.withControl ⟨before.length, tail⟩) =
          some (s.withControl ⟨before.length + 34,
            Scalar.encodeValue .uint (source.envVal key) :: tail⟩, none)) := by
  obtain ⟨word, actual, encoded⟩ := EnvironmentInput.input_word r input key
  refine ⟨word, actual, ?_⟩
  intro image
  apply WordRead.placed before after s address _ tail ?_ capacity
  rw [← encoded]
  simpa only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show word.val < 2^256 from word.isLt)] using image

/-- Readback preserves and reflects every subsequent byte observation. -/
theorem read_observations {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (key : EnvKey)
    (before after : List UInt8) (s : State) (address : Scalar.Word) (tail : Scalar.Stack)
    (capacity : tail.length + 1 ≤ 1024) :
    ∃ word : Fin Evm.W,
      Evm.run (Evm.compileSimple b (Simple.env (C := C) (Γ := Γ) key rfl)) machine =
        .ok (machine.push (.val word)) 0 ∧
      (Environment.readMemory s.data.memory address.toNat 32 = Semantics.wordBytes word.val →
        ∀ observation : ByteObservation,
          ObservesBytes (before ++ (encode (WordRead.code address) ++ after))
            (s.withControl ⟨before.length, tail⟩) observation ↔
          ObservesBytes (before ++ (encode (WordRead.code address) ++ after))
            (s.withControl ⟨before.length + 34,
              Scalar.encodeValue .uint (source.envVal key) :: tail⟩) observation) := by
  obtain ⟨word, actual, reads⟩ := read r input key before after s address tail capacity
  refine ⟨word, actual, ?_⟩
  intro image observation
  exact observesBytes_prefix_iff _ _ _ 2 (reads image) observation

/-- Actual store/read execution establishes its image. The intrinsic result
is supplied as a runtime operand, not embedded into emitted code. -/
theorem initialized {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (key : EnvKey)
    (before after : List UInt8) (s : State) (address : Scalar.Word) (tail : Scalar.Stack)
    (capacity : tail.length + 2 ≤ 1024) :
    ∃ word : Fin Evm.W,
      Evm.run (Evm.compileSimple b (Simple.env (C := C) (Γ := Γ) key rfl)) machine =
        .ok (machine.push (.val word)) 0 ∧
      checkedAdvance 4
        (before ++ (encode (WordWrite.code address ++ WordRead.code address) ++ after))
        (s.withControl ⟨before.length, BitVec.ofNat 256 word.val :: tail⟩) =
        some (WordWrite.result s (before.length + 68) address
          (Scalar.encodeValue .uint (source.envVal key))
          (Scalar.encodeValue .uint (source.envVal key) :: tail), none) := by
  obtain ⟨word, actual, encoded⟩ := EnvironmentInput.input_word r input key
  refine ⟨word, actual, ?_⟩
  rw [encoded]
  exact WordWrite.roundtrip before after s address _ tail capacity

/-- The original source value and exact written memory remain in both directions;
finite exits, payloads, divergence and coverage refusal are all retained. -/
theorem initialized_observations {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (key : EnvKey)
    (before after : List UInt8) (s : State) (address : Scalar.Word) (tail : Scalar.Stack)
    (capacity : tail.length + 2 ≤ 1024) :
    ∃ word : Fin Evm.W,
      Evm.run (Evm.compileSimple b (Simple.env (C := C) (Γ := Γ) key rfl)) machine =
        .ok (machine.push (.val word)) 0 ∧
      ∀ observation : ByteObservation,
        ObservesBytes
          (before ++ (encode (WordWrite.code address ++ WordRead.code address) ++ after))
          (s.withControl ⟨before.length, BitVec.ofNat 256 word.val :: tail⟩) observation ↔
        ObservesBytes
          (before ++ (encode (WordWrite.code address ++ WordRead.code address) ++ after))
          (WordWrite.result s (before.length + 68) address
            (Scalar.encodeValue .uint (source.envVal key))
            (Scalar.encodeValue .uint (source.envVal key) :: tail)) observation := by
  obtain ⟨word, actual, roundtrip⟩ := initialized r input key before after s address tail capacity
  exact ⟨word, actual, fun observation => observesBytes_prefix_iff _ _ _ 4 roundtrip observation⟩

#print axioms read
#print axioms read_observations
#print axioms initialized
#print axioms initialized_observations

end Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentTransfer
