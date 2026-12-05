import Solidity.Backend.Passes.Bytes.FullMachine.Producer
import Solidity.Backend.Passes.Bytes.FullMachine.Artifact
import Solidity.Backend.Passes.Bytes.FullMachine.EnvironmentInitialize
import Solidity.Backend.Passes.Bytes.FullMachine.LocalInputStoreRead

/-!
# Static Producer, actual assembly and the runtime entry state

Unfrozen draft (bxa-fm-producer-entry-linkage) of the entry linkage for
`Solidity.Goals.compilerTotal`'s full-machine model. The Producer family
`producer body` emits the fixed environment prologue followed by an arbitrary
static body selection. Its items go through the actual assembler, and the
produced bytes are executed by the existing checked byte semantics from PC 0 up
to the entry state the component modules use: `EnvironmentEntry.enter`,
`EntryRelocation.memory`, `EnvironmentIsolation.entry` and the
`160 + 32 * Evm.lvl 0 i` local coordinates of `NumericMemory.input_images`.

The theorems hold for all compilations `r`; no accepted-domain premise is added.
What is assumed of the raw byte entry state, not emitted: the environment packet
`EnvironmentPacket.values source` on the stack, and for the frame theorems the
intrinsic machine's numeric cells at byte 160 (`framed`). `Compilation.Input` is
used only to relate those cells to the source locals. No theorem connects `body`
to the compiled program; byte storage and frame are preserved but not related to
the source; physical 256-bit fit, symbolic/heap cells and output linkage stay open.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.ProducerEntry
open EnvironmentImageLossless (allKeys)

/-- A static body selection: exactly the Producer's emission inputs, returning
literal opcodes. No source state or runtime outcome is available to it. -/
abbrev Body :=
  ∀ {C : Contract} {Γ Δ : Ctx} (b _L _frame _height : Nat)
    (F : Evm.Frag Γ) (P : Solidity.Prog C Γ Δ),
    Evm.Compiler.Compilation b F P → Program

/-- The static entry prologue: store the five environment words at the canonical
metadata prefix. It depends on no program, bound or runtime value. -/
def prologue : Program := WordSequence.code (allKeys.map EnvironmentEntry.address)

/-- The selected items handed to the assembler: prologue, then the body. -/
def items (body : Body) {C : Contract} {Γ Δ : Ctx} (b L frame height : Nat)
    (F : Evm.Frag Γ) (P : Solidity.Prog C Γ Δ)
    (r : Evm.Compiler.Compilation b F P) : List (Item Nat Empty) :=
  (prologue ++ body b L frame height F P r).map Item.instr

/-- A concrete static Producer for every body selection. -/
def producer (body : Body) : Producer := fun b L frame height F P r =>
  literalArtifact (prologue ++ body b L frame height F P r)

section Static
variable (body : Body) {C : Contract} {Γ Δ : Ctx} (b L frame height : Nat)
  (F : Evm.Frag Γ) (P : Solidity.Prog C Γ Δ) (r : Evm.Compiler.Compilation b F P)

/-- The Producer's artifact is the actual assembler's result on the selected items. -/
theorem assembly :
    assemble 0 LabelExec.emptyLink (items body b L frame height F P r) =
      some (producer body b L frame height F P r) :=
  literalArtifact_assembly _

/-- Assembly keeps the prologue first and the selected body unchanged. -/
theorem code :
    (producer body b L frame height F P r).code =
      prologue ++ body b L frame height F P r :=
  literalArtifact_code _

theorem linkRefs : (producer body b L frame height F P r).linkRefs = [] :=
  literalArtifact_linkRefs _

/-- The emitted program: prologue bytes at offset 0, then the body bytes. -/
theorem bytes :
    producedBytes (producer body) b L frame height F P r =
      encode prologue ++ encode (body b L frame height F P r) := by
  rw [producedBytes, code, encode_append]

end Static

/-- Entry coordinate of the body: the prologue is exactly 170 bytes. -/
theorem width : (encode prologue).length = 170 := by
  rw [prologue, WordSequence.width]
  rfl

/-- The raw byte state at PC 0: the environment packet on top of the stack. -/
def initial {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ) (s : State)
    (tail : Scalar.Stack) : State :=
  s.withControl ⟨0, EnvironmentPacket.values source allKeys ++ tail⟩

/-- The runtime entry state of the body, in the existing entry constructor. -/
def entered {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ) (s : State)
    (tail : Scalar.Stack) : State :=
  (EnvironmentEntry.enter source s).withControl ⟨(encode prologue).length, tail⟩

/-- Entry coordinates: PC, stack, storage and frame of the entry state. -/
theorem entered_fields {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (s : State) (tail : Scalar.Stack) :
    (entered source s tail).pc = 170 ∧ (entered source s tail).data.stack = tail ∧
      (entered source s tail).storage = s.storage ∧
      (entered source s tail).frame = s.frame :=
  ⟨width, rfl, rfl, rfl⟩

/-- Environment initialization: every source environment value has its image. -/
theorem entered_image {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (s : State) (tail : Scalar.Stack) (key : EnvKey) :
    Environment.readMemory (entered source s tail).data.memory
      (EnvironmentEntry.address key).toNat 32 =
      Semantics.wordBytes (Scalar.encodeValue .uint (source.envVal key)).toNat :=
  EnvironmentEntry.enter_image source s key

/-- The prologue changes no byte at or above the frame base 160. -/
theorem entered_exterior {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (s : State) (tail : Scalar.Stack) (i : Nat) (beyond : 160 ≤ i) :
    (entered source s tail).data.memory i = s.data.memory i :=
  EnvironmentEntry.exterior source s.data.memory i beyond

section Runtime
variable (body : Body) {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
  {P : Solidity.Prog C Γ Δ} {b L frame : Nat} (height : Nat)
  (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
  {source : Solidity.State C Γ} {machine : Evm.Machine}

/-- The emitted program runs from PC 0 to the entry state, for every compilation.
The byte stack is assumed to hold `EnvironmentPacket.values source`; separately,
under the original Input, the intrinsic packet code computes those same words.
The stack bound is the local capacity of five stores, not an acceptance premise. -/
theorem entry (input : r.Input L frame base source machine) (s : State)
    (tail : Scalar.Stack) (capacity : tail.length + 6 ≤ 1024) :
    Evm.run (EnvironmentPacket.code allKeys) machine =
      .ok { machine with stack :=
        Selection.irStack (EnvironmentPacket.values source allKeys) ++ machine.stack } 0 ∧
    checkedAdvance 10 (producedBytes (producer body) b L frame height F P r)
      (initial source s tail) = some (entered source s tail, none) := by
  have run := EnvironmentInitialize.initialized r input allKeys
    (allKeys.map EnvironmentEntry.address) [] (encode (body b L frame height F P r))
    s tail rfl (by change 5 + tail.length + 1 ≤ 1024; omega)
  refine ⟨run.1, ?_⟩
  rw [bytes]
  have target : entered source s tail = WordSequence.result s
      (([] : List UInt8).length + 34 * (allKeys.map EnvironmentEntry.address).length)
      (allKeys.map EnvironmentEntry.address) (EnvironmentPacket.values source allKeys)
      tail := by
    rw [entered, width]
    rfl
  rw [target]
  exact run.2

/-- Any checked body trace from the entry state extends to the whole emitted
program from PC 0. This is the composition point for body agreement proofs. -/
theorem entry_then (input : r.Input L frame base source machine) (s : State)
    (tail : Scalar.Stack) (capacity : tail.length + 6 ≤ 1024) (count : Nat)
    (result : State × Option Exit)
    (next : checkedAdvance count
      (encode prologue ++ encode (body b L frame height F P r))
      (entered source s tail) = some result) :
    checkedAdvance (10 + count) (producedBytes (producer body) b L frame height F P r)
      (initial source s tail) = some result := by
  rw [checkedAdvance_add, (entry body height r input s tail capacity).2]
  rw [bytes]
  simpa only [Option.bind_some, resume] using next

/-- Every observation of the emitted program is exactly one of its entry state. -/
theorem entry_observes_iff (input : r.Input L frame base source machine) (s : State)
    (tail : Scalar.Stack) (capacity : tail.length + 6 ≤ 1024)
    (observation : ByteObservation) :
    ObservesBytes (producedBytes (producer body) b L frame height F P r)
      (initial source s tail) observation ↔
    ObservesBytes (producedBytes (producer body) b L frame height F P r)
      (entered source s tail) observation :=
  observesBytes_prefix_iff _ _ _ 10 (entry body height r input s tail capacity).2
    observation

/-- The intrinsic machine's numeric cells relative to its base `b`; a symbolic
cell reads as zero and is not claimed to be represented. -/
def frameWords (b : Nat) (machine : Evm.Machine) : Nat → Fin Evm.W := fun cell =>
  match LocalCoordinates.view b machine.mem cell with
  | .val word => word
  | .slot _ => Evm.wmod 0

/-- Under the original Input every primitive local is a numeric cell of
`frameWords` holding exactly the encoding of its source value. -/
theorem frameWords_local (input : r.Input L frame base source machine)
    {p : PrimTy} (i : Idx Γ (.val p)) :
    LocalCoordinates.view b machine.mem (Evm.lvl 0 i) =
      .val (frameWords b machine (Evm.lvl 0 i)) ∧
    (Scalar.encodeValue p (source.env.get i)).toNat =
      (frameWords b machine (Evm.lvl 0 i)).val := by
  obtain ⟨word, represented, encoded⟩ := LocalCoordinates.input_word r input i
  have selected : frameWords b machine (Evm.lvl 0 i) = word := by
    simp only [frameWords, represented]
  rw [selected, encoded, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show word.val < 2 ^ 256 from word.isLt)]
  exact ⟨represented, rfl⟩

/-- A raw byte state whose memory holds the given frame words from byte 160.
This memory is assumed of the entry state; no emitted code installs it. -/
def framed (words : Nat → Fin Evm.W) (s : State) : State :=
  { s with data := ⟨s.data.stack, EntryRelocation.shift 160 (NumericMemory.bytes words)⟩ }

/-- Over a framed raw memory the entry state is the relocated entry of the
component modules, definitionally. -/
theorem entered_framed (source : Solidity.State C Γ) (words : Nat → Fin Evm.W)
    (s : State) (tail : Scalar.Stack) :
    entered source (framed words s) tail =
      (EnvironmentIsolation.entry source
        { s with data := ⟨s.data.stack, NumericMemory.bytes words⟩ }).withControl
        ⟨(encode prologue).length, tail⟩ := rfl

/-- The first local frame. If the raw entry memory holds the intrinsic machine's
numeric cells at byte 160 (assumed, see `framed`), then after the emitted prologue
has run from PC 0 every primitive local of the entry context has its source value
at its static coordinate, next to every environment image. Symbolic cells are
not claimed. -/
theorem entry_frame (input : r.Input L frame base source machine) (s : State)
    (tail : Scalar.Stack) (capacity : tail.length + 6 ≤ 1024) :
    let raw := framed (frameWords b machine) s
    checkedAdvance 10 (producedBytes (producer body) b L frame height F P r)
      (initial source raw tail) = some (entered source raw tail, none) ∧
    (∀ key : EnvKey,
      Environment.readMemory (entered source raw tail).data.memory
        (EnvironmentEntry.address key).toNat 32 =
        Semantics.wordBytes (Scalar.encodeValue .uint (source.envVal key)).toNat) ∧
    ∀ {p : PrimTy} (i : Idx Γ (.val p)),
      Environment.readMemory (entered source raw tail).data.memory
        (160 + 32 * Evm.lvl 0 i) 32 =
        Semantics.wordBytes (Scalar.encodeValue p (source.env.get i)).toNat := by
  refine ⟨(entry body height r input _ tail capacity).2, entered_image source _ tail,
    fun i => ?_⟩
  rw [(frameWords_local r input i).2]
  exact NumericMemory.entry_read source (frameWords b machine) (Evm.lvl 0 i)

/-- The linkage reaches the body: when the selection starts with a static read of
a primitive local's coordinate, the intrinsic local read and the whole emitted
program run from PC 0 over the machine's own frame cells push the same word, the
encoding of that local's source value. `coordinate` fixes the pushed constant;
that it fits 256 bits for every local is the open physical-fit obligation. -/
theorem entry_local_read (input : r.Input L frame base source machine)
    {p : PrimTy} (i : Idx Γ (.val p)) (selected : Scalar.Word) (rest : Program)
    (select : body b L frame height F P r = WordRead.code selected ++ rest)
    (coordinate : selected.toNat = 160 + 32 * Evm.lvl 0 i)
    (s : State) (tail : Scalar.Stack) (capacity : tail.length + 6 ≤ 1024) :
    let raw := framed (frameWords b machine) s
    Evm.run (Evm.compileSimple b (Solidity.Simple.local (C := C) i)) machine =
      .ok (machine.push (.val (frameWords b machine (Evm.lvl 0 i)))) 0 ∧
    Scalar.encodeValue p (source.env.get i) =
      BitVec.ofNat 256 (frameWords b machine (Evm.lvl 0 i)).val ∧
    checkedAdvance 12 (producedBytes (producer body) b L frame height F P r)
      (initial source raw tail) =
      some ((entered source raw tail).withControl
        ⟨(encode prologue).length + 34,
          Scalar.encodeValue p (source.env.get i) :: tail⟩, none) := by
  intro raw
  obtain ⟨represented, numeric⟩ := frameWords_local r input i
  refine ⟨?_, ?_, ?_⟩
  · change Evm.Out.ok (machine.push (machine.mem (Evm.lvl b i))) 0 = _
    rw [← LocalCoordinates.read b machine.mem i, represented]
  · rw [← numeric, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · apply entry_then body height r input raw tail capacity 2
    rw [select, encode_append]
    exact WordRead.placed (encode prologue) (encode rest)
      (EnvironmentEntry.enter source raw) selected _ tail
      (by rw [coordinate]; exact ((entry_frame body height r input s tail capacity).2.2 i))
      (by omega)

end Runtime

/-! ## Consumer drafts M1 and M2 (Q-FM1, unfrozen)

Deviations from the proposal in `Examples/Backend/BytesEndpointConsumer.lean`:
the code is the prologue followed by the selection; master selects only the
scalar stage, so unselected code gets a fail-closed `INVALID` body and no
agreement is claimed for it; the entry stack carries the five packet words above
the `height` operands. Storage and non-primitive locals are not yet in `Entry`. -/

/-- The existing scalar selection of `r.code`; anything else fails closed. -/
def select : Body := fun _ _ _ _ _ _ r =>
  (Selection.compileScalar r.code).getD [.op .INVALID]

/-- M1: the concrete static Producer. -/
def produce : Producer := producer select

/-- M2: the raw byte state at PC 0 realizing an original Input: the environment
packet above `height` operands, the machine's numeric cells at byte 160. -/
def Entry {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ} {P : Solidity.Prog C Γ Δ}
    {b : Nat} (r : Evm.Compiler.Compilation b F P) (L frame height : Nat)
    (base : Nat → Fin Evm.W) (σ : Solidity.State C Γ) (m : Evm.Machine)
    (s : State) : Prop :=
  r.Input L frame base σ m ∧ ∃ (raw : State) (tail : Scalar.Stack),
    tail.length = height ∧ s = initial σ (framed (frameWords b m) raw) tail

section Consumer
variable {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ} {P : Solidity.Prog C Γ Δ}
  {b L frame : Nat} (height : Nat) (r : Evm.Compiler.Compilation b F P)
  {base : Nat → Fin Evm.W} {σ : Solidity.State C Γ} {m : Evm.Machine}

theorem produce_code : (produce b L frame height F P r).code =
    prologue ++ select b L frame height F P r := code select b L frame height F P r

theorem produce_assembly :
    assemble 0 LabelExec.emptyLink (items select b L frame height F P r) =
      some (produce b L frame height F P r) := assembly select b L frame height F P r

/-- On the selected stage the body is exactly the existing selection of `r.code`. -/
theorem select_scalar (program : Program)
    (selected : Selection.compileScalar r.code = some program) :
    select b L frame height F P r = program := by
  rw [select, selected]
  rfl

/-- Every raw state and operand tail give an entry for the original Input. -/
theorem entry_of_input (input : r.Input L frame base σ m) (raw : State)
    (tail : Scalar.Stack) :
    Entry r L frame tail.length base σ m (initial σ (framed (frameWords b m) raw) tail) :=
  ⟨input, raw, tail, rfl, rfl⟩

theorem entry_control {s : State} (entry : Entry r L frame height base σ m s) :
    s.pc = 0 ∧ s.data.stack.length = 5 + height := by
  obtain ⟨_, raw, tail, rfl, rfl⟩ := entry
  refine ⟨rfl, ?_⟩
  change (EnvironmentPacket.values σ allKeys ++ tail).length = _
  rw [List.length_append, EnvironmentPacket.length]
  rfl

/-- The emitted program takes every entry to the body's entry state: PC 170,
`height` operands, all environment and primitive-local images installed. -/
theorem entry_run {s : State} (entry : Entry r L frame height base σ m s)
    (capacity : height + 6 ≤ 1024) :
    ∃ t : State, checkedAdvance 10 (producedBytes produce b L frame height F P r) s =
        some (t, none) ∧ t.pc = 170 ∧ t.data.stack.length = height ∧
      (∀ key : EnvKey, Environment.readMemory t.data.memory
        (EnvironmentEntry.address key).toNat 32 =
        Semantics.wordBytes (Scalar.encodeValue .uint (σ.envVal key)).toNat) ∧
      ∀ {p : PrimTy} (i : Idx Γ (.val p)), Environment.readMemory t.data.memory
        (160 + 32 * Evm.lvl 0 i) 32 =
        Semantics.wordBytes (Scalar.encodeValue p (σ.env.get i)).toNat := by
  obtain ⟨input, raw, tail, rfl, rfl⟩ := entry
  obtain ⟨run, environment, locals⟩ := entry_frame select tail.length r input raw tail capacity
  exact ⟨_, run, width, rfl, environment, locals⟩

end Consumer

#print axioms assembly
#print axioms code
#print axioms linkRefs
#print axioms bytes
#print axioms width
#print axioms entered_fields
#print axioms entered_image
#print axioms entered_exterior
#print axioms entry
#print axioms entry_then
#print axioms entry_observes_iff
#print axioms frameWords_local
#print axioms entered_framed
#print axioms entry_frame
#print axioms entry_local_read
#print axioms produce_code
#print axioms produce_assembly
#print axioms select_scalar
#print axioms entry_of_input
#print axioms entry_control
#print axioms entry_run

end Solidity.Backend.Passes.Bytes.FullMachine.V2.ProducerEntry
