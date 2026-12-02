import Solidity.Backend.Passes.Bytes.FullMachine.EntryWrite
import Solidity.Backend.Passes.Bytes.FullMachine.LocalCoordinates
import Solidity.Backend.Passes.Bytes.FullMachine.AssembledScalar
import Solidity.Backend.Passes.Bytes.FullMachine.NumericMemory

/-!
# Numeric local footprints across relocated byte execution

Compose the existing numeric WordFrame with local-coordinate projection and
the total entry encoder. Bounds and initial representation are local component
conditions, not compiler acceptance premises. Symbolic slots, pointer scaling,
global frame sizing and construction from Compilation.Input remain obligations.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.LocalFrame
open MemoryOps.Physical (WordFrame)

/-- Projecting an arbitrary-base indexed update is the existing relative update. -/
theorem project_write (machine : Evm.Machine) (b cell : Nat) (word : Evm.Word) :
    { Evm.Memory.writeMachine machine (b + cell) word with
      mem := LocalCoordinates.view b
        (Evm.Memory.writeMachine machine (b + cell) word).mem } =
    Evm.Memory.writeMachine
      { machine with mem := LocalCoordinates.view b machine.mem } cell word := by
  simp only [Evm.Memory.writeMachine, LocalCoordinates.update]

/-- Reuse the original footprint preservation theorem, retaining arbitrary b. -/
theorem write {machine : Evm.Machine} {bytes : Environment.Memory}
    {live : Nat → Prop} (b : Nat)
    (frame : WordFrame { machine with mem := LocalCoordinates.view b machine.mem } bytes live)
    (cell : Nat) (word : Fin Evm.W) (fits : 32 * cell + 32 ≤ 2 ^ 256) :
    WordFrame
      { Evm.Memory.writeMachine machine (b + cell) (.val word) with
        mem := LocalCoordinates.view b
          (Evm.Memory.writeMachine machine (b + cell) (.val word)).mem }
      (Environment.writeBytes bytes (32 * cell) (Semantics.wordBytes word.val))
      (fun selected => live selected ∨ selected = cell) := by
  rw [project_write]
  exact frame.write cell word fits

/-- Each represented numeric cell has the same full word after metadata entry. -/
theorem image {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    {machine : Evm.Machine} {bytes : Environment.Memory} {live : Nat → Prop}
    (b : Nat)
    (frame : WordFrame { machine with mem := LocalCoordinates.view b machine.mem } bytes live)
    (cell : Nat) (member : live cell) :
    ∃ word : Fin Evm.W, machine.mem (b + cell) = .val word ∧
      Environment.readMemory (EntryRelocation.memory source bytes) (160 + 32 * cell) 32 =
        Semantics.wordBytes word.val := by
  obtain ⟨word, value, bytes⟩ := frame.cells cell member
  refine ⟨word, value, ?_⟩
  rw [EntryRelocation.read_recover]
  exact bytes

/-- Both actual stores execute and the updated relative footprint follows.
The translated span bound is stronger than the unshifted WordFrame bound. -/
theorem store {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (machine : Evm.Machine) (s : State) (b cell : Nat) (word : Fin Evm.W)
    (live : Nat → Prop)
    (frame : WordFrame { machine with mem := LocalCoordinates.view b machine.mem }
      s.data.memory live)
    (before after : List UInt8) (address : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : address.toNat = 160 + 32 * cell)
    (fits : 160 + 32 * cell + 32 ≤ 2 ^ 256) (capacity : tail.length + 2 ≤ 1024) :
    Evm.run [.mstore (b + cell)] (machine.push (.val word)) =
      .ok (Evm.Memory.writeMachine machine (b + cell) (.val word)) 0 ∧
    checkedAdvance 2 (before ++ (encode (WordWrite.code address) ++ after))
      ((EnvironmentIsolation.entry source s).withControl
        ⟨before.length, BitVec.ofFin word :: tail⟩) =
      some ({ s with pc := before.length + 34, data := ⟨tail,
        EntryRelocation.memory source
          (Environment.writeBytes s.data.memory (32 * cell) (Semantics.wordBytes word.val))⟩ },
        none) ∧
    WordFrame
      { Evm.Memory.writeMachine machine (b + cell) (.val word) with
        mem := LocalCoordinates.view b
          (Evm.Memory.writeMachine machine (b + cell) (.val word)).mem }
      (Environment.writeBytes s.data.memory (32 * cell) (Semantics.wordBytes word.val))
      (fun selected => live selected ∨ selected = cell) := by
  have unshifted : 32 * cell + 32 ≤ 2 ^ 256 :=
    Nat.le_trans (by omega : 32 * cell + 32 ≤ 160 + 32 * cell + 32) fits
  refine ⟨rfl, ?_, write b frame cell word unshifted⟩
  exact EntryWrite.placed source before after s (32 * cell) address (BitVec.ofFin word)
    tail coordinate capacity

/-- A represented cell determines matching intrinsic and actual byte reads.
All later observations are preserved and reflected by the checked prefix. -/
theorem load {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (machine : Evm.Machine) (s : State) (b cell : Nat) (live : Nat → Prop)
    (frame : WordFrame { machine with mem := LocalCoordinates.view b machine.mem }
      s.data.memory live) (member : live cell)
    (before after : List UInt8) (address : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : address.toNat = 160 + 32 * cell) (capacity : tail.length + 1 ≤ 1024) :
    ∃ word : Fin Evm.W,
      Evm.run [.mload (b + cell)] machine = .ok (machine.push (.val word)) 0 ∧
      checkedAdvance 2 (before ++ (encode (WordRead.code address) ++ after))
        ((EnvironmentIsolation.entry source s).withControl ⟨before.length, tail⟩) =
        some ((EnvironmentIsolation.entry source s).withControl
          ⟨before.length + 34, BitVec.ofFin word :: tail⟩, none) ∧
      ∀ observation : ByteObservation,
        ObservesBytes (before ++ (encode (WordRead.code address) ++ after))
          ((EnvironmentIsolation.entry source s).withControl ⟨before.length, tail⟩) observation ↔
        ObservesBytes (before ++ (encode (WordRead.code address) ++ after))
          ((EnvironmentIsolation.entry source s).withControl
            ⟨before.length + 34, BitVec.ofFin word :: tail⟩) observation := by
  obtain ⟨word, value, bytes⟩ := image source b frame cell member
  have represented : Environment.readMemory (EnvironmentIsolation.entry source s).data.memory
      address.toNat 32 = Semantics.wordBytes (BitVec.ofFin word).toNat := by
    simpa only [EnvironmentIsolation.entry, coordinate] using bytes
  refine ⟨word, ?_, WordRead.placed before after (EnvironmentIsolation.entry source s)
    address (BitVec.ofFin word) tail represented capacity, ?_⟩
  · change Evm.Out.ok (machine.push (machine.mem (b + cell))) 0 = _
    rw [value]
  · intro observation
    exact WordRead.observes_iff before after (EnvironmentIsolation.entry source s)
      address (BitVec.ofFin word) tail represented capacity observation


/-- The actual indexed store/load trace reads the word just written. -/
theorem intrinsic_store_load (machine : Evm.Machine) (cell : Nat) (word : Evm.Word) :
    Evm.run [.mstore cell, .mload cell] (machine.push word) =
      .ok ((Evm.Memory.writeMachine machine cell word).push word) 0 := by
  change Evm.Out.ok ((Evm.Memory.writeMachine machine cell word).push
    ((Evm.Memory.writeMachine machine cell word).mem cell)) 0 = _
  simp only [Evm.Memory.writeMachine, Evm.upd_same]

/-- Actual roundtrip execution on both sides derives the updated local footprint.
Only the existing component address/span/stack conditions are used. -/
theorem store_load_frame {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (machine : Evm.Machine) (s : State) (b cell : Nat) (word : Fin Evm.W)
    (live : Nat → Prop)
    (frame : WordFrame { machine with mem := LocalCoordinates.view b machine.mem }
      s.data.memory live)
    (before after : List UInt8) (address : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : address.toNat = 160 + 32 * cell)
    (fits : 160 + 32 * cell + 32 ≤ 2 ^ 256) (capacity : tail.length + 2 ≤ 1024) :
    Evm.run [.mstore (b + cell), .mload (b + cell)] (machine.push (.val word)) =
      .ok ((Evm.Memory.writeMachine machine (b + cell) (.val word)).push (.val word)) 0 ∧
    checkedAdvance 4
      (before ++ (encode (WordWrite.code address ++ WordRead.code address) ++ after))
      ((EnvironmentIsolation.entry source s).withControl
        ⟨before.length, BitVec.ofFin word :: tail⟩) =
      some ({ s with pc := before.length + 68, data := ⟨BitVec.ofFin word :: tail,
        EntryRelocation.memory source
          (Environment.writeBytes s.data.memory (32 * cell) (Semantics.wordBytes word.val))⟩ },
        none) ∧
    WordFrame
      { Evm.Memory.writeMachine machine (b + cell) (.val word) with
        mem := LocalCoordinates.view b
          (Evm.Memory.writeMachine machine (b + cell) (.val word)).mem }
      (Environment.writeBytes s.data.memory (32 * cell) (Semantics.wordBytes word.val))
      (fun selected => live selected ∨ selected = cell) := by
  refine ⟨intrinsic_store_load machine (b + cell) (.val word), ?_,
    write b frame cell word (Nat.le_trans (by omega) fits)⟩
  simpa only [WordWrite.result, EnvironmentIsolation.entry, coordinate, EntryWrite.commutes]
    using WordWrite.roundtrip before after (EnvironmentIsolation.entry source s)
      address (BitVec.ofFin word) tail capacity

/-- A selected primitive local obtains its byte image from the original Input.
Preparation replaces payload bytes 0..31 before the existing metadata relocation;
this is not a simultaneous all-local layout or lossless source-memory encoding.
The static read code is independent of the source state and represented word. -/
theorem input_read {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) {p : PrimTy} (i : Idx Γ (.val p))
    (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (capacity : tail.length + 1 ≤ 1024) :
    let value := Scalar.encodeValue p (source.env.get i)
    let prepared : State := { s with data := ⟨s.data.stack,
      Environment.writeBytes s.data.memory 0 (Semantics.wordBytes value.toNat)⟩ }
    let entered := EnvironmentIsolation.entry source prepared
    ∃ word : Fin Evm.W, value = BitVec.ofNat 256 word.val ∧
      Evm.run (Evm.compileSimple b (Solidity.Simple.local (C := C) i)) machine =
        .ok (machine.push (.val word)) 0 ∧
      checkedAdvance 2 (before ++ (encode (WordRead.code 160) ++ after))
        (entered.withControl ⟨before.length, tail⟩) =
        some (entered.withControl ⟨before.length + 34, value :: tail⟩, none) ∧
      ∀ observation : ByteObservation,
        ObservesBytes (before ++ (encode (WordRead.code 160) ++ after))
          (entered.withControl ⟨before.length, tail⟩) observation ↔
        ObservesBytes (before ++ (encode (WordRead.code 160) ++ after))
          (entered.withControl ⟨before.length + 34, value :: tail⟩) observation := by
  intro value prepared entered
  have image : Environment.readMemory
      entered.data.memory (160 : Scalar.Word).toNat 32 =
      Semantics.wordBytes value.toNat := by
    change Environment.readMemory (EntryRelocation.memory source
      (Environment.writeBytes s.data.memory 0 (Semantics.wordBytes value.toNat)))
      (160 + 0) 32 = _
    rw [EntryRelocation.read_recover]
    simpa only [Environment.wordBytes_length] using
      Environment.read_written (Semantics.wordBytes value.toNat) 0 s.data.memory
  obtain ⟨word, loaded, encoded⟩ := LocalCoordinates.input_word r input i
  refine ⟨word, encoded, ?_, ?_, ?_⟩
  · change Evm.Out.ok (machine.push (machine.mem (Evm.lvl b i))) 0 = _
    rw [← LocalCoordinates.read b machine.mem i, loaded]
  · exact WordRead.placed before after entered
      160 value tail image capacity
  · intro observation
    exact WordRead.observes_iff before after entered
      160 value tail image capacity observation

#print axioms input_read

#print axioms intrinsic_store_load
#print axioms store_load_frame

#print axioms project_write
#print axioms write
#print axioms image
#print axioms store
#print axioms load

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

end Solidity.Backend.Passes.Bytes.FullMachine.V2.LocalFrame
