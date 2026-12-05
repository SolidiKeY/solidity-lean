import Solidity.Backend.Passes.Bytes.FullMachine.ProducerEntry
import Solidity.Examples.Backend.BytesFullMachine.DenseLocals

/-! Concrete checks of the static Producer's entry linkage. The original compiler
Input is inhabited, the selected bodies are static, and the emitted bytes come
from the actual assembler. No byte-image or entry-state premise is supplied. -/
namespace Solidity.Examples.Backend.BytesFullMachine.ProducerEntry
open Solidity.Backend
open Backend.Passes.Bytes.FullMachine
open Backend.Passes.Bytes.FullMachine.V2
open Backend.Passes.Bytes.FullMachine.V2.ProducerEntry
open Backend.Passes.Bytes.FullMachine.V2.EnvironmentImageLossless (allKeys)

/-- A body selecting nothing: the emitted program is the prologue alone. -/
def empty : Body := fun _ _ _ _ _ _ _ => []

/-- A static body reading the innermost local's coordinate, for any program. -/
def readInner : Body := fun _ _ _ _ _ _ _ => WordRead.code 192

/-- The prologue stores five words at 0, 32, 64, 96 and 128, in packet order. -/
theorem prologue_code : prologue =
    WordWrite.code 0 ++ WordWrite.code 32 ++ WordWrite.code 64 ++
      WordWrite.code 96 ++ WordWrite.code 128 := rfl

/-- The inhabited accepted compilation the checks below are instantiated at. -/
theorem input_available (C : Contract) :
    ∃ (r : Evm.Compiler.Compilation 0 (Evm.Frag.init [.val .uint, .val .uint])
        (Solidity.Prog.nil (C := C)))
      (source : Solidity.State C [.val .uint, .val .uint]) (machine : Evm.Machine),
      Evm.Compiler.compile 0 (Evm.Frag.init _) .nil = some r ∧
      r.Input 1 0 (fun _ => ⟨0, Evm.W_pos⟩) source machine :=
  DenseLocals.input C 2

/-- The actual assembler accepts the selected items and emits exactly 170 bytes
for the empty body, at an inhabited accepted compilation. -/
theorem empty_emitted (C : Contract) :
    ∃ (r : Evm.Compiler.Compilation 0 (Evm.Frag.init [.val .uint, .val .uint])
        (Solidity.Prog.nil (C := C))),
      assemble 0 LabelExec.emptyLink (items empty 0 1 0 0 _ _ r) =
        some (producer empty 0 1 0 0 _ _ r) ∧
      (producedBytes (producer empty) 0 1 0 0 _ _ r).length = 170 := by
  obtain ⟨r, _, _, _, _⟩ := input_available C
  refine ⟨r, assembly empty 0 1 0 0 _ _ r, ?_⟩
  rw [bytes, List.length_append, width]
  rfl

/-- From PC 0 the emitted program reaches PC 170 with the packet consumed, every
environment image installed and storage and frame untouched. -/
theorem empty_entry {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (s : V2.State) :
    ∃ final : V2.State,
      checkedAdvance 10 (producedBytes (producer empty) b L frame 0 F P r)
        (s.withControl ⟨0, EnvironmentPacket.values source allKeys⟩) =
        some (final, none) ∧
      final.pc = 170 ∧ final.data.stack = [] ∧ final.storage = s.storage ∧
      final.frame = s.frame ∧
      ∀ key : EnvKey, Environment.readMemory final.data.memory
        (EnvironmentEntry.address key).toNat 32 =
        Semantics.wordBytes (Scalar.encodeValue .uint (source.envVal key)).toNat := by
  refine ⟨entered source s [], ?_, ?_⟩
  · simpa only [initial, List.append_nil] using
      (entry empty 0 r input s [] (by decide)).2
  · obtain ⟨pc, stack, storage, frame⟩ := entered_fields source s []
    exact ⟨pc, stack, storage, frame, entered_image source s []⟩

/-- Two uint locals: the whole emitted program, run from PC 0 over the framed
entry memory, pushes the innermost local's source value after twelve steps. -/
theorem read_inner {C : Contract} {Δ : Ctx}
    {F : Evm.Frag [.val .uint, .val .uint]}
    {P : Solidity.Prog C [.val .uint, .val .uint] Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C [.val .uint, .val .uint]} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) :
    ∃ words : Nat → Fin Evm.W, ∀ s : V2.State,
      ∃ final : V2.State,
        checkedAdvance 12 (producedBytes (producer readInner) b L frame 0 F P r)
          (initial source (framed words s) []) = some (final, none) ∧
        final.pc = 204 ∧
        final.data.stack = [Scalar.encodeValue .uint (source.env.get .here)] := by
  obtain ⟨words, run⟩ := entry_local_read readInner 0 r input .here 192 []
    (List.append_nil _).symm (by decide)
  refine ⟨words, fun s => ⟨_, run s [] (by decide), ?_, rfl⟩⟩
  change (encode prologue).length + 34 = 204
  rw [width]

/-- The check is inhabited: the unchanged compiler's own Input gives the run. -/
theorem read_inner_available (C : Contract) :
    ∃ (r : Evm.Compiler.Compilation 0 (Evm.Frag.init [.val .uint, .val .uint])
        (Solidity.Prog.nil (C := C)))
      (source : Solidity.State C [.val .uint, .val .uint])
      (words : Nat → Fin Evm.W), ∀ s : V2.State, ∃ final : V2.State,
        checkedAdvance 12 (producedBytes (producer readInner) 0 1 0 0 _ _ r)
          (initial source (framed words s) []) = some (final, none) ∧
        final.data.stack = [Scalar.encodeValue .uint (source.env.get .here)] := by
  obtain ⟨r, source, machine, _, input⟩ := input_available C
  obtain ⟨words, run⟩ := read_inner r input
  refine ⟨r, source, words, fun s => ?_⟩
  obtain ⟨final, advanced, _, stack⟩ := run s
  exact ⟨final, advanced, stack⟩

#print axioms prologue_code
#print axioms input_available
#print axioms empty_emitted
#print axioms empty_entry
#print axioms read_inner
#print axioms read_inner_available

end Solidity.Examples.Backend.BytesFullMachine.ProducerEntry
