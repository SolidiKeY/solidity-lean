import Solidity.Backend.Passes.Bytes.FullMachine.WordImage
import Solidity.Backend.Passes.Bytes.FullMachine.V1Trace
import Solidity.Backend.Passes.Bytes.FullMachine.Artifact

/-!
# Static full-word reads in actual byte contexts

Advances `Solidity.Goals.compilerTotal` under H3146/H3153. Code depends only
on the static byte address, never on a source state or its desired result.
The local initial-image contract still needs producer initialization/isolation;
this module chooses no reserved metadata layout or global representation.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.WordRead

/-- Static address selection followed by the unchanged physical MLOAD. -/
def code (address : Scalar.Word) : Program :=
  [Scalar.pushWord address, .op .MLOAD]

/-- Reusable static PUSH32 prefix with its actual checked capacity. -/
theorem push (before after : List UInt8) (s : State)
    (address : Scalar.Word) (tail : Scalar.Stack)
    (capacity : tail.length + 1 ≤ 1024) :
    checkedAdvance 1 (before ++ ((Scalar.pushWord address).encode ++ after))
      (s.withControl ⟨before.length, tail⟩) =
      some (s.withControl ⟨before.length + 33, address :: tail⟩, none) := by
  rw [checkedAdvance, runFor_one]
  have actual : LabelExec.step
      (before ++ ((Scalar.pushWord address).encode ++ after))
      ⟨before.length, tail⟩ = some ⟨before.length + 33, address :: tail⟩ := by
    rw [LabelExec.step_prefix]
    change (Scalar.step (Scalar.pushWord address) tail).map
      (fun stack => LabelExec.State.mk (before.length + 33) stack) = _
    rw [Scalar.step_pushWord]
    rfl
  have lifted := checkedStep_of_v1 _ (s.withControl ⟨before.length, tail⟩)
    ⟨before.length + 33, address :: tail⟩ actual (by change tail.length ≤ 1024; omega)
    capacity
  simpa only [State.withControl_withControl] using lifted

/-- Two actual fetched steps, in any byte context, preserve all other fields. -/
theorem placed (before after : List UInt8) (s : State)
    (address value : Scalar.Word) (tail : Scalar.Stack)
    (image : Environment.readMemory s.data.memory address.toNat 32 =
      Semantics.wordBytes value.toNat)
    (capacity : tail.length + 1 ≤ 1024) :
    checkedAdvance 2 (before ++ (encode (code address) ++ after))
      (s.withControl ⟨before.length, tail⟩) =
      some (s.withControl ⟨before.length + 34, value :: tail⟩, none) := by
  have first := push before ((Instr.op .MLOAD).encode ++ after) s address tail capacity
  have second := WordImage.placed (before ++ (Scalar.pushWord address).encode)
    after s address value tail image capacity
  simp only [List.length_append, Instr.length_encode, Scalar.pushWord, Instr.size] at second
  change checkedAdvance (1 + 1) _ _ = _
  rw [checkedAdvance_add]
  simp only [code, encode_cons, encode_nil, List.nil_append, List.append_assoc] at *
  rw [first]
  simp only [Option.bind_some, resume]
  simpa only [Nat.add_assoc] using second

/-- Preserve and reflect the complete observation, including later failures. -/
theorem observes_iff (before after : List UInt8) (s : State)
    (address value : Scalar.Word) (tail : Scalar.Stack)
    (image : Environment.readMemory s.data.memory address.toNat 32 =
      Semantics.wordBytes value.toNat)
    (capacity : tail.length + 1 ≤ 1024) (observation : ByteObservation) :
    ObservesBytes (before ++ (encode (code address) ++ after))
      (s.withControl ⟨before.length, tail⟩) observation ↔
    ObservesBytes (before ++ (encode (code address) ++ after))
      (s.withControl ⟨before.length + 34, value :: tail⟩) observation :=
  observesBytes_prefix_iff _ _ _ 2
    (placed before after s address value tail image capacity) observation

/-- Actual literal assembly retains the read in arbitrary instruction contexts. -/
theorem assembled (before after : Program) (s : State)
    (address value : Scalar.Word) (tail : Scalar.Stack)
    (image : Environment.readMemory s.data.memory address.toNat 32 =
      Semantics.wordBytes value.toNat)
    (capacity : tail.length + 1 ≤ 1024) :
    checkedAdvance 2 (encode (literalArtifact (before ++ code address ++ after)).code)
      (s.withControl ⟨size before, tail⟩) =
      some (s.withControl ⟨size before + 34, value :: tail⟩, none) := by
  rw [literalArtifact_code]
  simpa only [encode_append, length_encode, List.append_assoc] using
    placed (encode before) (encode after) s address value tail image capacity

/-- Read the original source environment value, including all identity bits.
The image hypothesis is local: source/byte global entry agreement is not asserted. -/
theorem source_env {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (key : EnvKey) (before after : List UInt8) (s : State)
    (address : Scalar.Word) (tail : Scalar.Stack)
    (image : Environment.readMemory s.data.memory address.toNat 32 =
      Semantics.wordBytes (source.envVal key).val.toNat)
    (capacity : tail.length + 1 ≤ 1024) :
    checkedAdvance 2 (before ++ (encode (code address) ++ after))
      (s.withControl ⟨before.length, tail⟩) =
      some (s.withControl ⟨before.length + 34,
        Scalar.encodeValue .uint ((Simple.env key rfl).evalT source) :: tail⟩, none) := by
  apply placed before after s address (Scalar.encodeValue .uint (source.envVal key)) tail
  · simpa only [Scalar.encode_uint_toNat] using image
  · exact capacity

#print axioms push
#print axioms placed
#print axioms observes_iff
#print axioms assembled
#print axioms source_env

end Solidity.Backend.Passes.Bytes.FullMachine.V2.WordRead
