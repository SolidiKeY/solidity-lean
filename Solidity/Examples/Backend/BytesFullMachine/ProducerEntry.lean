import Solidity.Backend.Passes.Bytes.FullMachine.ProducerEntry
import Solidity.Examples.Backend.BytesFullMachine.DenseLocals

/-! Concrete checks of the static Producer's entry linkage. The original compiler
Input is inhabited, the selected bodies are static, and the emitted bytes come
from the actual assembler. The raw entry state is the one the module assumes:
the environment packet on the stack and, for local reads, the machine's cells. -/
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

/-- The inhabited accepted compilation the checks below are instantiated at. -/
theorem input_available (C : Contract) :
    ∃ (r : Evm.Compiler.Compilation 0 (Evm.Frag.init [.val .uint, .val .uint])
        (Solidity.Prog.nil (C := C)))
      (source : Solidity.State C [.val .uint, .val .uint]) (machine : Evm.Machine),
      Evm.Compiler.compile 0 (Evm.Frag.init _) .nil = some r ∧
      r.Input 1 0 (fun _ => ⟨0, Evm.W_pos⟩) source machine :=
  DenseLocals.input C 2

/-- The actual assembler accepts the selected items and emits exactly 170 bytes
for the empty body, at a compilation the unchanged compiler returns. -/
theorem empty_emitted (C : Contract) :
    ∃ (r : Evm.Compiler.Compilation 0 (Evm.Frag.init [.val .uint, .val .uint])
        (Solidity.Prog.nil (C := C))),
      Evm.Compiler.compile 0 (Evm.Frag.init _) .nil = some r ∧
      assemble 0 LabelExec.emptyLink (items empty 0 1 0 0 _ _ r) =
        some (producer empty 0 1 0 0 _ _ r) ∧
      (producedBytes (producer empty) 0 1 0 0 _ _ r).length = 170 := by
  obtain ⟨r, _, _, compiled, _⟩ := input_available C
  refine ⟨r, compiled, assembly empty 0 1 0 0 _ _ r, ?_⟩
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

/-- Two uint locals: the intrinsic read of the innermost local and the whole
emitted program, run from PC 0 over the machine's own frame cells, push the same
word; the byte run takes twelve steps and stops at PC 204. -/
theorem read_inner {C : Contract} {Δ : Ctx}
    {F : Evm.Frag [.val .uint, .val .uint]}
    {P : Solidity.Prog C [.val .uint, .val .uint] Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C [.val .uint, .val .uint]} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (s : V2.State) :
    ∃ (word : Fin Evm.W) (final : V2.State),
      Evm.run (Evm.compileSimple b (Solidity.Simple.local (C := C)
        (Idx.here (Γ := [.val .uint]) (t := .val .uint)))) machine =
        .ok (machine.push (.val word)) 0 ∧
      checkedAdvance 12 (producedBytes (producer readInner) b L frame 0 F P r)
        (initial source (framed (frameWords b machine) s) []) = some (final, none) ∧
      final.pc = 204 ∧ final.data.stack = [BitVec.ofNat 256 word.val] ∧
      BitVec.ofNat 256 word.val = Scalar.encodeValue .uint (source.env.get .here) := by
  obtain ⟨intrinsic, encoded, run⟩ := entry_local_read readInner 0 r input .here 192 []
    (List.append_nil _).symm (by decide) s [] (by decide)
  refine ⟨_, _, intrinsic, run, ?_, ?_, encoded.symm⟩
  · change (encode prologue).length + 34 = 204
    rw [width]
  · rw [← encoded]
    rfl

/-- The check is inhabited: the unchanged compiler returns `r` with an original
Input, and both runs then push the innermost local's word. -/
theorem read_inner_available (C : Contract) (s : V2.State) :
    ∃ (r : Evm.Compiler.Compilation 0 (Evm.Frag.init [.val .uint, .val .uint])
        (Solidity.Prog.nil (C := C)))
      (source : Solidity.State C [.val .uint, .val .uint]) (machine : Evm.Machine)
      (word : Fin Evm.W) (final : V2.State),
      Evm.Compiler.compile 0 (Evm.Frag.init _) .nil = some r ∧
      r.Input 1 0 (fun _ => ⟨0, Evm.W_pos⟩) source machine ∧
      Evm.run (Evm.compileSimple 0 (Solidity.Simple.local (C := C)
        (Idx.here (Γ := [.val .uint]) (t := .val .uint)))) machine =
        .ok (machine.push (.val word)) 0 ∧
      checkedAdvance 12 (producedBytes (producer readInner) 0 1 0 0 _ _ r)
        (initial source (framed (frameWords 0 machine) s) []) = some (final, none) ∧
      final.data.stack = [BitVec.ofNat 256 word.val] := by
  obtain ⟨r, source, machine, compiled, input⟩ := input_available C
  obtain ⟨word, final, intrinsic, advanced, _, stack, _⟩ := read_inner r input s
  exact ⟨r, source, machine, word, final, compiled, input, intrinsic, advanced, stack⟩

/-- M1/M2 are inhabited at a compilation the unchanged compiler returns: the
concrete producer emits the prologue then the scalar selection of `r.code`, and
an entry exists whose emitted run reaches PC 170 with the operands kept. -/
theorem produce_available (C : Contract) (raw : V2.State) :
    ∃ (r : Evm.Compiler.Compilation 0 (Evm.Frag.init [.val .uint, .val .uint])
        (Solidity.Prog.nil (C := C)))
      (source : Solidity.State C [.val .uint, .val .uint]) (machine : Evm.Machine)
      (s t : V2.State),
      Evm.Compiler.compile 0 (Evm.Frag.init _) .nil = some r ∧
      (produce 0 1 0 2 _ _ r).code = prologue ∧
      Entry r 1 0 2 (fun _ => ⟨0, Evm.W_pos⟩) source machine s ∧
      checkedAdvance 10 (producedBytes produce 0 1 0 2 _ _ r) s = some (t, none) ∧
      t.pc = 170 ∧ t.data.stack.length = 2 := by
  obtain ⟨r, source, machine, compiled, input⟩ := input_available C
  cases Option.some.inj compiled
  have entry := entry_of_input _ input raw [7, 9]
  obtain ⟨t, run, pc, stack, _⟩ := entry_run 2 _ entry (by decide)
  exact ⟨_, source, machine, _, t, rfl, rfl, entry, run, pc, stack⟩

#print axioms input_available
#print axioms empty_emitted
#print axioms empty_entry
#print axioms read_inner
#print axioms read_inner_available
#print axioms produce_available

end Solidity.Examples.Backend.BytesFullMachine.ProducerEntry
