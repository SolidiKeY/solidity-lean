import Solidity.Backend.Passes.Bytes.FullMachine.Producer
import Solidity.Backend.Passes.Bytes.FullMachine.Artifact
import Solidity.Backend.Passes.Bytes.FullMachine.EnvironmentInitialize
import Solidity.Backend.Passes.Bytes.FullMachine.LocalInputStoreRead

/-!
# Static Producer, actual assembly and the runtime entry state

Unfrozen draft (bxa-fm-producer-entry-linkage) of the entry linkage for
`Solidity.Goals.compilerTotal`'s full-machine model. A static `Producer` emits the
fixed environment prologue followed by any static body selection. Its items go
through the actual assembler, and the produced bytes are executed by the existing
checked byte semantics from PC 0 up to the entry state the component modules use:
`EnvironmentEntry.enter`, `EntryRelocation.memory`, `EnvironmentIsolation.entry`
and the `160 + 32 * Evm.lvl 0 i` local coordinates of `NumericMemory.input_images`.

Every theorem ranges over all compilations `r` and their original
`Compilation.Input`; no accepted-domain premise is added. The byte entry state
still supplies the environment packet on the stack and the caller's frame words in
memory, as in the component modules. The body selection, physical 256-bit fit of
the frame, symbolic/heap cells and output linkage remain open obligations.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.ProducerEntry
open EnvironmentImageLossless (allKeys)

/-- A static body selection: exactly the Producer's emission inputs, returning
literal opcodes. No source state or runtime outcome is available to it. -/
abbrev Body :=
  ∀ {C : Contract} {Γ Δ : Ctx} (b L frame height : Nat)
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

/-- The emitted program runs from PC 0 to the entry state, for every compilation
and original Input. The intrinsic packet run fixes the words the bytes consume;
the stack bound is the local capacity of five stores, not an acceptance premise. -/
theorem entry (input : r.Input L frame base source machine) (s : State)
    (tail : Scalar.Stack) (capacity : tail.length + 6 ≤ 1024) :
    Evm.run (EnvironmentPacket.code allKeys) machine =
      .ok { machine with stack := Selection.irStack
        (EnvironmentPacket.values source allKeys) ++ machine.stack } 0 ∧
    checkedAdvance 10 (producedBytes (producer body) b L frame height F P r)
      (initial source s tail) = some (entered source s tail, none) := by
  have run := EnvironmentInitialize.initialized r input allKeys
    (allKeys.map EnvironmentEntry.address) [] (encode (body b L frame height F P r))
    s tail rfl (by simpa only [allKeys, List.length_cons, List.length_nil] using capacity)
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

/-- The caller's frame placed at byte 160: the raw memory the entry state supplies. -/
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

/-- The first local frame: Input determines frame words such that, once the
emitted prologue has run over them, every primitive local of the entry context
has its source value at its static coordinate, next to every environment image.
The words are the intrinsic machine's own cells; symbolic cells are not claimed. -/
theorem entry_frame (input : r.Input L frame base source machine) :
    ∃ words : Nat → Fin Evm.W, ∀ (s : State) (tail : Scalar.Stack),
      tail.length + 6 ≤ 1024 →
      checkedAdvance 10 (producedBytes (producer body) b L frame height F P r)
        (initial source (framed words s) tail) =
        some (entered source (framed words s) tail, none) ∧
      (∀ key : EnvKey,
        Environment.readMemory (entered source (framed words s) tail).data.memory
          (EnvironmentEntry.address key).toNat 32 =
          Semantics.wordBytes (Scalar.encodeValue .uint (source.envVal key)).toNat) ∧
      ∀ {p : PrimTy} (i : Idx Γ (.val p)),
        LocalCoordinates.view b machine.mem (Evm.lvl 0 i) = .val (words (Evm.lvl 0 i)) ∧
        Environment.readMemory (entered source (framed words s) tail).data.memory
          (160 + 32 * Evm.lvl 0 i) 32 =
          Semantics.wordBytes (Scalar.encodeValue p (source.env.get i)).toNat := by
  obtain ⟨words, images⟩ := NumericMemory.input_images r input
  refine ⟨words, fun s tail capacity => ⟨?_, ?_, fun i => images i⟩⟩
  · exact (entry body height r input (framed words s) tail capacity).2
  · exact entered_image source (framed words s) tail

/-- The linkage is usable by the body: when the selection starts with a static
read of a primitive local's coordinate, the whole emitted program run from PC 0
pushes that local's source value. The coordinate equation is the component's
physical-fit obligation, not a restriction on accepted programs. -/
theorem entry_local_read (input : r.Input L frame base source machine)
    {p : PrimTy} (i : Idx Γ (.val p)) (selected : Scalar.Word) (rest : Program)
    (select : body b L frame height F P r = WordRead.code selected ++ rest)
    (coordinate : selected.toNat = 160 + 32 * Evm.lvl 0 i) :
    ∃ words : Nat → Fin Evm.W, ∀ (s : State) (tail : Scalar.Stack),
      tail.length + 6 ≤ 1024 →
      checkedAdvance 12 (producedBytes (producer body) b L frame height F P r)
        (initial source (framed words s) tail) =
        some ((entered source (framed words s) tail).withControl
          ⟨(encode prologue).length + 34,
            Scalar.encodeValue p (source.env.get i) :: tail⟩, none) := by
  obtain ⟨words, images⟩ := NumericMemory.input_images r input
  refine ⟨words, fun s tail capacity => ?_⟩
  apply entry_then body height r input (framed words s) tail capacity 2
  rw [select, encode_append]
  exact WordRead.placed (encode prologue) (encode rest)
    (EnvironmentEntry.enter source (framed words s)) selected _ tail
    (by rw [coordinate]; exact (images i).2) (by omega)

end Runtime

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
#print axioms entered_framed
#print axioms entry_frame
#print axioms entry_local_read

end Solidity.Backend.Passes.Bytes.FullMachine.V2.ProducerEntry
