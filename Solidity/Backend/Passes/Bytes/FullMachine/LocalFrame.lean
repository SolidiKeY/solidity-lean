import Solidity.Backend.Passes.Bytes.FullMachine.LocalFrameBase

/-! Typed local recovery from reached bytes and the fixed initial snapshot.
The numeric footprint lemmas are imported unchanged from LocalFrameBase. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.LocalFrame
open MemoryOps.Physical (WordFrame)

/-- Reuse the existing primitive ABI decoder, including signed words and canonical Booleans. -/
private theorem primitive_word_roundtrip (p : PrimTy) (value : p.Denote) :
    PrimTy.ofWord? p (PrimTy.toWord value) = some value := by
  cases p with
  | bool => cases value <;> rfl
  | uint => rfl
  | int =>
    have bounds := value.property
    simp only [PrimTy.inRange, decide_eq_true_eq, Int.natCast_pow] at bounds
    by_cases nonnegative : 0 ≤ value.val
    · have low : value.val < 2 ^ 255 := bounds.2
      simp only [PrimTy.toWord, nonnegative, dite_true, PrimTy.ofWord?, low, if_true,
        PrimTy.ofInt?, value.property, dite_true]
      rfl
    · have high : ¬value.val + 2 ^ 256 < 2 ^ 255 := by omega
      have back : value.val + 2 ^ 256 - 2 ^ 256 = value.val := by omega
      simp only [PrimTy.toWord, nonnegative, dite_false, PrimTy.ofWord?, high, if_false,
        back, PrimTy.ofInt?, value.property, dite_true]
      rfl

/-- H4528 local recovery reads reached bytes through the existing MLOAD/ABI
word decoder and changes only the selected local of the fixed initial snapshot.
It neither evaluates source code nor chooses a global address layout. The
existing primitive decoder retains its rejection of noncanonical Boolean words. -/
def recoverLocal {C : Contract} {Γ : Ctx} {p : PrimTy}
    (snapshot : Solidity.State C Γ) (i : Idx Γ (.val p))
    (address : Scalar.Word) (reached : State) : Option (Solidity.State C Γ) :=
  (PrimTy.ofWord? p (uintOfNat (Backend.ofBytesBE
    (Environment.readMemory reached.data.memory address.toNat 32)))).map
      (fun value => snapshot.setLocal i value)

/-- An actual full-word image determines recovery for every original primitive type. -/
theorem recoverLocal_image {C : Contract} {Γ : Ctx} {p : PrimTy}
    (snapshot : Solidity.State C Γ) (i : Idx Γ (.val p))
    (address : Scalar.Word) (reached : State) (value : p.Denote)
    (image : Environment.readMemory reached.data.memory address.toNat 32 =
      Semantics.wordBytes (Scalar.encodeValue p value).toNat) :
    recoverLocal snapshot i address reached = some (snapshot.setLocal i value) := by
  have decoded : uintOfNat (Backend.ofBytesBE
      (Semantics.wordBytes (Scalar.encodeValue p value).toNat)) = PrimTy.toWord value := by
    rw [Yul.World.LoadV2Port.word_image
      ⟨(Scalar.encodeValue p value).toNat, (Scalar.encodeValue p value).isLt⟩,
      uintOfNat_eq_lenU (Scalar.encodeValue p value).isLt]
    change environmentWord (Scalar.encodeValue p value) = PrimTy.toWord value
    rw [Scalar.encodeValue_toWord]
    exact environmentWord_encode (PrimTy.toWord value)
  simp only [recoverLocal, image, decoded, primitive_word_roundtrip, Option.map_some]

/-- The actual checked store justifies the recovered local mutation. Every byte
observation is preserved and reflected through that prefix. Address association,
runtime operand correctness, and global fit/isolation remain compiler obligations;
this prefix recovery does not define transaction completion or rollback. -/
theorem recoverLocal_store {C : Contract} {Γ : Ctx} {p : PrimTy}
    (snapshot : Solidity.State C Γ) (i : Idx Γ (.val p)) (value : p.Denote)
    (before after : List UInt8) (s : State) (address : Scalar.Word) (tail : Scalar.Stack)
    (capacity : tail.length + 2 ≤ 1024) :
    let code := before ++ (encode (WordWrite.code address) ++ after)
    let initial := s.withControl ⟨before.length, Scalar.encodeValue p value :: tail⟩
    let final := WordWrite.result s (before.length + 34) address (Scalar.encodeValue p value) tail
    checkedAdvance 2 code initial = some (final, none) ∧
      recoverLocal snapshot i address final = some (snapshot.setLocal i value) ∧
      ∀ observation : ByteObservation,
        ObservesBytes code initial observation ↔ ObservesBytes code final observation := by
  intro code initial final
  refine ⟨WordWrite.placed before after s address (Scalar.encodeValue p value) tail capacity,
    ?_, ?_⟩
  · exact recoverLocal_image snapshot i address final value
      (WordWrite.image s (before.length + 34) address (Scalar.encodeValue p value) tail)
  · intro observation
    exact WordWrite.observes_iff before after s address
      (Scalar.encodeValue p value) tail capacity observation

#print axioms primitive_word_roundtrip
#print axioms recoverLocal_image
#print axioms recoverLocal_store


/-- Two local updates are recovered from the same reached memory, threading the
first recovered state into the second decode. Coincident locals are updated in
order, so the second value wins. The locals may have different primitive
types. Disjoint byte images are a local layout obligation, not a restriction on
accepted source programs; no global layout or operand provenance is supplied. -/
theorem recoverLocal_pair {C : Contract} {Γ : Ctx} {p q : PrimTy}
    (snapshot : Solidity.State C Γ) (i : Idx Γ (.val p)) (j : Idx Γ (.val q))
    (value : p.Denote) (other : q.Denote)
    (before after : List UInt8) (s : State) (address destination : Scalar.Word)
    (tail : Scalar.Stack) (capacity : tail.length + 3 ≤ 1024)
    (separate : address.toNat + 32 ≤ destination.toNat ∨
      destination.toNat + 32 ≤ address.toNat) :
    let addresses := [address, destination]
    let values := [Scalar.encodeValue p value, Scalar.encodeValue q other]
    let code := before ++ (encode (WordSequence.code addresses) ++ after)
    let initial := s.withControl ⟨before.length, values ++ tail⟩
    let final := WordSequence.result s (before.length + 68) addresses values tail
    checkedAdvance 4 code initial = some (final, none) ∧
      ((recoverLocal snapshot i address final).bind fun updated =>
        recoverLocal updated j destination final) =
          some ((snapshot.setLocal i value).setLocal j other) ∧
      ∀ observation : ByteObservation,
        ObservesBytes code initial observation ↔ ObservesBytes code final observation := by
  intro addresses values code initial final
  have length : values.length = addresses.length := rfl
  have room : values.length + tail.length + 1 ≤ 1024 := by
    change 2 + tail.length + 1 ≤ 1024
    omega
  have first : Environment.readMemory final.data.memory address.toNat 32 =
      Semantics.wordBytes (Scalar.encodeValue p value).toNat := by
    apply WordSequence.image_at s.data.memory [] [destination]
      [] [Scalar.encodeValue q other] address (Scalar.encodeValue p value) rfl
    intro d member
    have same : d = destination := by simpa only [List.mem_singleton] using member
    subst d
    exact separate
  have second : Environment.readMemory final.data.memory destination.toNat 32 =
      Semantics.wordBytes (Scalar.encodeValue q other).toNat := by
    apply WordSequence.image_at s.data.memory [address] []
      [Scalar.encodeValue p value] [] destination (Scalar.encodeValue q other) rfl
    intro d member
    cases member
  refine ⟨WordSequence.placed before after s addresses values tail length room, ?_, ?_⟩
  · rw [recoverLocal_image snapshot i address final value first, Option.bind_some]
    exact recoverLocal_image (snapshot.setLocal i value) j destination final other second
  · intro observation
    exact WordSequence.observes_iff before after s addresses values tail length room observation

#print axioms recoverLocal_pair

/-- A uniformly certified successful source expression supplies the operand of
an actual assembled assignment prefix. Recovery reads only reached bytes and
the fixed snapshot. This covers the existing closed-expression certificates,
not general reads, failing expressions, global layout, or a full producer. -/
theorem recoverLocal_closed {C : Contract} {Γ : Ctx} {p : PrimTy}
    {e : Val C Γ p} (certificate : Scalar.ClosedCertificate e)
    (snapshot : Solidity.State C Γ) (i : Idx Γ (.val p))
    (s : State) (address : Scalar.Word) (tail : Scalar.Stack)
    (expressionCapacity : Scalar.stackBound certificate.code (tail.length : Int) = true)
    (storeCapacity : tail.length + 2 ≤ 1024) :
    let program := certificate.code ++ WordWrite.code address
    let artifact := literalArtifact program
    let initial := s.withControl ⟨0, tail⟩
    let final := WordWrite.result s (size certificate.code + 34) address
      (Scalar.encodeValue p certificate.value) tail
    TRun.assignLocal i e snapshot =
        .ok ⟨snapshot.setLocal i certificate.value, List.prefix_refl _⟩ ∧
      checkedAdvance (certificate.code.length + 2) (encode artifact.code) initial =
        some (final, none) ∧
      recoverLocal snapshot i address final = some (snapshot.setLocal i certificate.value) ∧
      ∀ observation : ByteObservation,
        ObservesBytes (encode artifact.code) initial observation ↔
          ObservesBytes (encode artifact.code) final observation := by
  intro program artifact initial final
  have assembly : assemble 0 LabelExec.emptyLink
      (certificate.code.map (Item.instr (L := Nat) (Lib := Empty)) ++
        (WordWrite.code address).map Item.instr) =
        some artifact := by
    simpa only [program, artifact, List.map_append] using literalArtifact_assembly program
  have first := checked_scalar_prefix certificate.code
    ((WordWrite.code address).map Item.instr) artifact assembly tail
    (Scalar.encodeValue p certificate.value :: tail) (certificate.target tail)
    expressionCapacity s
  rw [literalArtifact_code] at first
  have second := WordWrite.placed (encode certificate.code) [] s address
    (Scalar.encodeValue p certificate.value) tail storeCapacity
  rw [List.append_nil, ← encode_append, length_encode] at second
  have executed : checkedAdvance (certificate.code.length + 2) (encode artifact.code)
      initial = some (final, none) := by
    rw [literalArtifact_code, checkedAdvance_add, first]
    exact second
  refine ⟨?_, executed, ?_, ?_⟩
  · simp only [TRun.assignLocal, certificate.source snapshot]
    rfl
  · exact recoverLocal_image snapshot i address final certificate.value
      (WordWrite.image s (size certificate.code + 34) address
        (Scalar.encodeValue p certificate.value) tail)
  · intro observation
    exact observesBytes_prefix_iff _ _ _ _ executed observation

#print axioms recoverLocal_closed

/-- Copy a primitive source local through an actual assembled load/store prefix.
The original Input constructs the numeric images; it need not compile this copy
and does not establish equality with its code. Physical coordinates are local
obligations, not accepted-domain restrictions. Symbolic/heap representation,
global fit and producer agreement remain open. No distinct-local premise is needed. -/
theorem recoverLocal_copy {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {snapshot : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base snapshot machine) {p : PrimTy}
    (i j : Idx Γ (.val p)) (s : State) (address destination : Scalar.Word)
    (tail : Scalar.Stack) (capacity : tail.length + 2 ≤ 1024)
    (readCoordinate : address.toNat = 160 + 32 * Evm.lvl 0 j)
    (writeCoordinate : destination.toNat = 160 + 32 * Evm.lvl 0 i) :
    ∃ words : Nat → Fin Evm.W,
    let entered : State := { s with data := ⟨s.data.stack,
      EntryRelocation.memory snapshot (NumericMemory.bytes words)⟩ }
    let code := encode (literalArtifact (WordRead.code address ++ WordWrite.code destination)).code
    let initial := entered.withControl ⟨0, tail⟩
    let final := WordWrite.result entered 68 destination
      (Scalar.encodeValue p (snapshot.env.get j)) tail
    TRun.assignLocal i (.simple (.local j)) snapshot =
        .ok ⟨snapshot.setLocal i (snapshot.env.get j), List.prefix_refl _⟩ ∧
      checkedAdvance 4 code initial = some (final, none) ∧
      Environment.readMemory final.data.memory (160 + 32 * Evm.lvl 0 i) 32 =
        Semantics.wordBytes (Scalar.encodeValue p (snapshot.env.get j)).toNat ∧
      recoverLocal snapshot i destination final = some (snapshot.setLocal i (snapshot.env.get j)) ∧
      ∀ observation : ByteObservation,
        ObservesBytes code initial observation ↔ ObservesBytes code final observation := by
  obtain ⟨words, images⟩ := NumericMemory.input_images r input
  refine ⟨words, ?_⟩
  intro entered code initial final
  have image : Environment.readMemory entered.data.memory address.toNat 32 =
      Semantics.wordBytes (Scalar.encodeValue p (snapshot.env.get j)).toNat := by
    rw [readCoordinate]
    exact (images j).2
  have executed : checkedAdvance 4 code initial = some (final, none) := by
    dsimp only [code]
    rw [literalArtifact_code]
    simpa only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] using
      WordWrite.copy [] [] entered address destination
        (Scalar.encodeValue p (snapshot.env.get j)) tail image capacity
  have written := WordWrite.image entered 68 destination
    (Scalar.encodeValue p (snapshot.env.get j)) tail
  refine ⟨rfl, executed, ?_, ?_, ?_⟩
  · rw [← writeCoordinate]
    exact written
  · exact recoverLocal_image snapshot i destination final (snapshot.env.get j) written
  · intro observation
    exact observesBytes_prefix_iff _ _ _ _ executed observation

#print axioms recoverLocal_copy

/-- Assign any approved full-width environment word through reached bytes,
retaining all five metadata images. The destination coordinate is a local layout
obligation; global fit, physical identity conversion and producer agreement remain open. -/
theorem recoverLocal_environment {C : Contract} {Γ : Ctx}
    (snapshot : Solidity.State C Γ) (i : Idx Γ (.val .uint)) (key : EnvKey)
    (s : State) (destination : Scalar.Word) (tail : Scalar.Stack)
    (capacity : tail.length + 2 ≤ 1024)
    (coordinate : destination.toNat = 160 + 32 * Evm.lvl 0 i) :
    let entered := EnvironmentIsolation.entry snapshot s
    let code := encode (literalArtifact
      (WordRead.code (EnvironmentEntry.address key) ++ WordWrite.code destination)).code
    let initial := entered.withControl ⟨0, tail⟩
    let final := WordWrite.result entered 68 destination
      (Scalar.encodeValue .uint (snapshot.envVal key)) tail
    TRun.assignLocal i (.simple (.env key rfl)) snapshot =
        .ok ⟨snapshot.setLocal i (snapshot.envVal key), List.prefix_refl _⟩ ∧
      checkedAdvance 4 code initial = some (final, none) ∧
      recoverLocal snapshot i destination final = some (snapshot.setLocal i (snapshot.envVal key)) ∧
      (∀ other : EnvKey, Environment.readMemory final.data.memory
        (EnvironmentEntry.address other).toNat 32 =
          Semantics.wordBytes (Scalar.encodeValue .uint (snapshot.envVal other)).toNat) ∧
      ∀ observation : ByteObservation,
        ObservesBytes code initial observation ↔ ObservesBytes code final observation := by
  intro entered code initial final
  have executed : checkedAdvance 4 code initial = some (final, none) := by
    dsimp only [code]
    rw [literalArtifact_code]
    simpa only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] using
      WordWrite.copy [] [] entered (EnvironmentEntry.address key) destination
        (Scalar.encodeValue .uint (snapshot.envVal key)) tail
        (EntryRelocation.image snapshot s.data.memory key) capacity
  refine ⟨rfl, executed, ?_, ?_, ?_⟩
  · exact recoverLocal_image snapshot i destination final (snapshot.envVal key)
      (WordWrite.image entered 68 destination
        (Scalar.encodeValue .uint (snapshot.envVal key)) tail)
  · intro other
    exact EnvironmentIsolation.write_image snapshot s.data.memory destination.toNat
      (Semantics.wordBytes (Scalar.encodeValue .uint (snapshot.envVal key)).toNat)
      (by omega) other
  · intro observation
    exact observesBytes_prefix_iff _ _ _ _ executed observation

#print axioms recoverLocal_environment

/-- A reached local store preserves the simultaneous images needed by subsequent
primitive reads. Only its destination must have a physical coordinate; the other
images remain Nat-indexed, with no global fit or compiler-entry claim. -/
theorem recoverLocal_store_images {C : Contract} {Γ : Ctx} {p : PrimTy}
    (snapshot : Solidity.State C Γ) (i : Idx Γ (.val p)) (value : p.Denote)
    (before after : List UInt8) (s : State) (address : Scalar.Word) (tail : Scalar.Stack)
    (images : ∀ {q : PrimTy} (j : Idx Γ (.val q)),
      Environment.readMemory s.data.memory (160 + 32 * Evm.lvl 0 j) 32 =
        Semantics.wordBytes (Scalar.encodeValue q (snapshot.env.get j)).toNat)
    (coordinate : address.toNat = 160 + 32 * Evm.lvl 0 i)
    (capacity : tail.length + 2 ≤ 1024) :
    let code := before ++ (encode (WordWrite.code address) ++ after)
    let initial := s.withControl ⟨before.length, Scalar.encodeValue p value :: tail⟩
    let final := WordWrite.result s (before.length + 34) address (Scalar.encodeValue p value) tail
    checkedAdvance 2 code initial = some (final, none) ∧
      (∀ {q : PrimTy} (j : Idx Γ (.val q)),
        Environment.readMemory final.data.memory (160 + 32 * Evm.lvl 0 j) 32 =
          Semantics.wordBytes (Scalar.encodeValue q ((snapshot.setLocal i value).env.get j)).toNat) ∧
      recoverLocal snapshot i address final = some (snapshot.setLocal i value) ∧
      ∀ observation : ByteObservation,
        ObservesBytes code initial observation ↔ ObservesBytes code final observation := by
  intro code initial final
  obtain ⟨executed, recovered, observed⟩ :=
    recoverLocal_store snapshot i value before after s address tail capacity
  refine ⟨executed, ?_, recovered, observed⟩
  intro q j
  by_cases same : j.toNat = i.toNat
  · cases Evm.Idx.ty_eq j i same
    cases Idx.toNat_inj j i same
    simpa only [Solidity.State.setLocal, Solidity.State.withEnv, TEnv.get_set, coordinate] using
      WordWrite.image s (before.length + 34) address (Scalar.encodeValue p value) tail
  · have different : Evm.lvl 0 j ≠ Evm.lvl 0 i :=
      fun equal => same ((LocalCoordinates.positions j i).mp equal)
    have separate : 160 + 32 * Evm.lvl 0 j + 32 ≤ address.toNat ∨
        address.toNat + (Semantics.wordBytes (Scalar.encodeValue p value).toNat).length ≤
          160 + 32 * Evm.lvl 0 j := by
      rw [coordinate, Environment.wordBytes_length]
      omega
    dsimp only [final, WordWrite.result]
    rw [MemoryOps.Physical.readMemory_write_frame _ _ _ _ _ separate]
    simpa only [Solidity.State.setLocal, Solidity.State.withEnv,
      TEnv.get_set_ne i j value snapshot.env (Ne.symm same)] using images j

#print axioms recoverLocal_store_images

/-- A subsequent arbitrary primitive read observes the updated source local
frame, including the overwritten local. Reuse the simultaneous image invariant;
no disjoint-local premise or new source/byte evaluator is introduced. -/
theorem recoverLocal_store_read {C : Contract} {Γ : Ctx} {p q : PrimTy}
    (snapshot : Solidity.State C Γ) (i : Idx Γ (.val p)) (j : Idx Γ (.val q))
    (value : p.Denote) (before after : List UInt8) (s : State)
    (destination selected : Scalar.Word) (tail : Scalar.Stack)
    (images : ∀ {r : PrimTy} (k : Idx Γ (.val r)),
      Environment.readMemory s.data.memory (160 + 32 * Evm.lvl 0 k) 32 =
        Semantics.wordBytes (Scalar.encodeValue r (snapshot.env.get k)).toNat)
    (writeCoordinate : destination.toNat = 160 + 32 * Evm.lvl 0 i)
    (readCoordinate : selected.toNat = 160 + 32 * Evm.lvl 0 j)
    (capacity : tail.length + 2 ≤ 1024) :
    let code := before ++ (encode (WordWrite.code destination ++ WordRead.code selected) ++ after)
    let initial := s.withControl ⟨before.length, Scalar.encodeValue p value :: tail⟩
    let stored := WordWrite.result s (before.length + 34) destination (Scalar.encodeValue p value) tail
    let final := stored.withControl ⟨before.length + 68,
      Scalar.encodeValue q ((snapshot.setLocal i value).env.get j) :: tail⟩
    checkedAdvance 4 code initial = some (final, none) ∧
      recoverLocal snapshot i destination final = some (snapshot.setLocal i value) ∧
      ∀ observation : ByteObservation,
        ObservesBytes code initial observation ↔ ObservesBytes code final observation := by
  intro code initial stored final
  obtain ⟨first, updated, recovered, _⟩ := recoverLocal_store_images snapshot i value before
    (encode (WordRead.code selected) ++ after) s destination tail images writeCoordinate capacity
  have second := WordRead.placed (before ++ encode (WordWrite.code destination)) after stored
    selected (Scalar.encodeValue q ((snapshot.setLocal i value).env.get j)) tail
    (by simpa only [readCoordinate] using updated j) (by omega)
  have width : size (WordWrite.code destination) = 34 := rfl
  simp only [List.length_append, length_encode, width] at second
  have executed : checkedAdvance 4 code initial = some (final, none) := by
    change checkedAdvance (2 + 2) _ _ = _
    rw [checkedAdvance_add]
    dsimp only [code, initial]
    simp only [encode_append, List.append_assoc] at *
    rw [first]
    simp only [Option.bind_some, resume]
    simpa only [stored, final, State.withControl_withControl, WordWrite.result,
      State.withControl, Nat.add_assoc] using second
  refine ⟨executed, ?_, ?_⟩
  · exact recovered
  · intro observation
    exact observesBytes_prefix_iff _ _ _ 4 executed observation

#print axioms recoverLocal_store_read

end Solidity.Backend.Passes.Bytes.FullMachine.V2.LocalFrame
