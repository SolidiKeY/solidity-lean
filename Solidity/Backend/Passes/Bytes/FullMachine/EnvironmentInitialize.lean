import Solidity.Backend.Passes.Bytes.FullMachine.EnvironmentPacket
import Solidity.Backend.Passes.Bytes.FullMachine.WordSequenceImage

/-!
# Intrinsic environment packets and checked byte initialization

The original compiler Input determines the actual intrinsic packet. Existing
checked stores consume the corresponding runtime words; readback derives their
images. Byte entry still supplies that numeric stack explicitly. No physical
frame identity bound, global layout or accepted-domain premise is introduced.
The auxiliary intrinsic packet is not asserted to be the compiled program.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentInitialize

/-- Both actual runs, with no assumed intrinsic result or desired memory image.
The byte operand packet remains an explicit part of the initial state. -/
theorem initialized {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (keys : List EnvKey)
    (addresses : List Scalar.Word) (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (length : keys.length = addresses.length)
    (capacity : keys.length + tail.length + 1 ≤ 1024) :
    Evm.run (EnvironmentPacket.code keys) machine =
      .ok { machine with stack := Selection.irStack (EnvironmentPacket.values source keys) ++
        machine.stack } 0 ∧
    checkedAdvance (2 * addresses.length)
      (before ++ (encode (WordSequence.code addresses) ++ after))
      (s.withControl ⟨before.length, EnvironmentPacket.values source keys ++ tail⟩) =
      some (WordSequence.result s (before.length + 34 * addresses.length)
        addresses (EnvironmentPacket.values source keys) tail, none) := by
  refine ⟨EnvironmentPacket.input_run r input keys, ?_⟩
  exact WordSequence.placed before after s addresses (EnvironmentPacket.values source keys) tail
    (by rw [EnvironmentPacket.length]; exact length)
    (by rw [EnvironmentPacket.length]; exact capacity)

/-- An observed intrinsic packet uniquely fixes the runtime words consumed by
actual byte stores; no separate source-value equality premise is required. -/
theorem from_run {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (keys : List EnvKey)
    (words : Scalar.Stack)
    (actual : Evm.run (EnvironmentPacket.code keys) machine =
      .ok { machine with stack := Selection.irStack words ++ machine.stack } 0)
    (addresses : List Scalar.Word) (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (length : keys.length = addresses.length)
    (capacity : words.length + tail.length + 1 ≤ 1024) :
    checkedAdvance (2 * addresses.length)
      (before ++ (encode (WordSequence.code addresses) ++ after))
      (s.withControl ⟨before.length, words ++ tail⟩) =
      some (WordSequence.result s (before.length + 34 * addresses.length)
        addresses (EnvironmentPacket.values source keys) tail, none) := by
  have same := (EnvironmentPacket.run_iff (EnvironmentInput.input_sim r input) keys words).mp actual
  subst words
  exact WordSequence.placed before after s addresses (EnvironmentPacket.values source keys) tail
    (by rw [EnvironmentPacket.length]; exact length) capacity

/-- Preserve and reflect all observations through the actual packet initialization. -/
theorem observes_iff {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (keys : List EnvKey)
    (words : Scalar.Stack)
    (actual : Evm.run (EnvironmentPacket.code keys) machine =
      .ok { machine with stack := Selection.irStack words ++ machine.stack } 0)
    (addresses : List Scalar.Word) (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (length : keys.length = addresses.length)
    (capacity : words.length + tail.length + 1 ≤ 1024) (observation : ByteObservation) :
    ObservesBytes (before ++ (encode (WordSequence.code addresses) ++ after))
      (s.withControl ⟨before.length, words ++ tail⟩) observation ↔
    ObservesBytes (before ++ (encode (WordSequence.code addresses) ++ after))
      (WordSequence.result s (before.length + 34 * addresses.length)
        addresses (EnvironmentPacket.values source keys) tail) observation :=
  observesBytes_prefix_iff _ _ _ _
    (from_run r input keys words actual addresses before after s tail length capacity) observation

/-- Read back an arbitrary source environment key from actual packet writes.
Only later writes must be disjoint; earlier aliases and repeated keys are allowed. -/
theorem readback {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (front back : List EnvKey) (key : EnvKey)
    (words : Scalar.Stack)
    (actual : Evm.run (EnvironmentPacket.code (front ++ key :: back)) machine =
      .ok { machine with stack := Selection.irStack words ++ machine.stack } 0)
    (left right : List Scalar.Word) (address : Scalar.Word)
    (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (frontLength : front.length = left.length) (backLength : back.length = right.length)
    (capacity : words.length + tail.length + 1 ≤ 1024)
    (separate : ∀ destination ∈ right,
      address.toNat + 32 ≤ destination.toNat ∨ destination.toNat + 32 ≤ address.toNat) :
    checkedAdvance (2 * (left ++ address :: right).length + 2)
      (before ++ (encode (WordSequence.code (left ++ address :: right) ++ WordRead.code address) ++ after))
      (s.withControl ⟨before.length, words ++ tail⟩) =
      some (WordSequence.result s (before.length + 34 * (left ++ address :: right).length + 34)
        (left ++ address :: right) (EnvironmentPacket.values source (front ++ key :: back))
        (Scalar.encodeValue .uint (source.envVal key) :: tail), none) := by
  have same := (EnvironmentPacket.run_iff (EnvironmentInput.input_sim r input) _ words).mp actual
  subst words
  simpa only [EnvironmentPacket.values, List.map_append, List.map_cons] using
    WordSequence.readback before after s left right
      (EnvironmentPacket.values source front) (EnvironmentPacket.values source back) tail
      address (Scalar.encodeValue .uint (source.envVal key))
      (by rw [EnvironmentPacket.length]; exact frontLength)
      (by rw [EnvironmentPacket.length]; exact backLength)
      (by simpa only [EnvironmentPacket.values, List.map_append, List.map_cons] using capacity)
      separate

/-- Both directions retain every observation after actual source-key readback. -/
theorem readback_observes_iff {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (front back : List EnvKey) (key : EnvKey)
    (words : Scalar.Stack)
    (actual : Evm.run (EnvironmentPacket.code (front ++ key :: back)) machine =
      .ok { machine with stack := Selection.irStack words ++ machine.stack } 0)
    (left right : List Scalar.Word) (address : Scalar.Word)
    (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (frontLength : front.length = left.length) (backLength : back.length = right.length)
    (capacity : words.length + tail.length + 1 ≤ 1024)
    (separate : ∀ destination ∈ right,
      address.toNat + 32 ≤ destination.toNat ∨ destination.toNat + 32 ≤ address.toNat)
    (observation : ByteObservation) :
    ObservesBytes
      (before ++ (encode (WordSequence.code (left ++ address :: right) ++ WordRead.code address) ++ after))
      (s.withControl ⟨before.length, words ++ tail⟩) observation ↔
    ObservesBytes
      (before ++ (encode (WordSequence.code (left ++ address :: right) ++ WordRead.code address) ++ after))
      (WordSequence.result s (before.length + 34 * (left ++ address :: right).length + 34)
        (left ++ address :: right) (EnvironmentPacket.values source (front ++ key :: back))
        (Scalar.encodeValue .uint (source.envVal key) :: tail)) observation :=
  observesBytes_prefix_iff _ _ _ _
    (readback r input front back key words actual left right address before after s tail
      frontLength backLength capacity separate) observation

#print axioms readback_observes_iff
#print axioms initialized
#print axioms from_run
#print axioms observes_iff
#print axioms readback

end Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentInitialize
