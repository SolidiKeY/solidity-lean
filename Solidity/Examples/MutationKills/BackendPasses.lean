import Solidity.Backend.Passes.Bytes.Coverage
import Solidity.Backend.Passes.Bytes.FullMachine.HeapRepresentation
import Solidity.Backend.Passes.Bytes.FullMachine.OperandFailure
import Solidity.Backend.Passes.Bytes.FullMachine.ProducerEntry
import Solidity.Backend.Passes.Cert.Langs
import Solidity.Backend.Passes.CompilerV2
import Solidity.Backend.Passes.EntryReception
import Solidity.Backend.Passes.SourceCallProducerV2
import Solidity.Backend.Passes.WholeProgram.Refusal

/-!
# Mutation kills: backend passes

Each theorem is a law of a definition under `Backend/Passes` that each named small change of
the definition breaks, where the modules mentioning the definition still checked. The
docstrings name the changes.
-/

namespace Solidity.MutationKillsBackendPasses

open Solidity.Evm Solidity.Evm.Compiler Solidity.Backend
open Solidity.Backend.InternalFlow.RuntimeFrame

variable {C : Contract} {Γ Δ : Ctx}

/-- The v2 entry keeps every statement the structural selector takes.
Mutant: `CompilerV2.statement` skips the structural selector. -/
theorem statement_structural {b : Nat} {F : Frag Γ} {s : Stmt C Γ Δ}
    {selected : Composition.Statement b F s}
    (structural : Composition.compileStatement b F s = some selected) :
    Passes.CompilerV2.statement b F s = some selected := by
  simp only [Passes.CompilerV2.statement, structural]

/-- The v2 call selector is `Composition.compileCall` at every return form.
Mutant: calls with a return value are refused. -/
theorem callStatement_call {ps rs Γf : Ctx} (b : Nat) (F : Frag Γ) (f : Name)
    (args : Args C Γ ps) (ret : CallRet Γ rs Δ) (body : Prog C (rs ++ ps) Γf) :
    Passes.CompilerV2.callStatement b F (.call f args ret body) =
      Composition.compileCall b F f args ret body := rfl

/-- A core world is lifted with the machine `MachineV2.ofBase` gives.
Mutant: `World.ofBase` sets the return buffer to `[0]`. -/
theorem ofBase_machine (e : Passes.Cert.World C Γ Machine) :
    e.ofBase.machine = MachineV2.ofBase e.machine := rfl

/-- Only the core, reference-array and fixed-array branches reserve no frame.
Mutants: the memory branch, or the copy-construction branch, is said to reserve none. -/
theorem reservesFrame_false {b : Nat} {F : Frag Γ} {P : Solidity.Prog C Γ Δ}
    (result : Compilation b F P) (h : Passes.WholeProgram.reservesFrame result = false) :
    result.usesMemory = false ∨ (∃ r, result = .referenceArrays r) ∨
      ∃ r, result = .fixedMemory r := by
  cases result with
  | core => exact .inl rfl
  | referenceArrays r => exact .inr (.inl ⟨r, rfl⟩)
  | fixedMemory r => exact .inr (.inr ⟨r, rfl⟩)
  | _ => cases h

open Passes.Bytes in
/-- The family of eleven instructions. This checks the classification only, not which programs are
refused.
Mutants: `CALL` counted as environment, `SELFBALANCE` as call, `EXP` as comparison, the signed operations as arithmetic,
hashing and storage swapped. -/
theorem family_unmeasured :
    [Evm.Instr.call, .selfbalance, .exp, .keccakMap, .keccakArr, .sload, .sstore].map family =
      [.call, .environment, .arithmetic, .hashing, .hashing, .storage, .storage] ∧
    [Evm.Instr.slt, .sgt, .sdiv, .smod].map family = List.replicate 4 .signed := by
  decide

/-- The input given to the entry model has its free pointer at 128.
Mutant: the free pointer is 0. -/
theorem input_free (n : Nat) : (Passes.EntryReception.input n).free = 128 := rfl

section Call

open Solidity.Source Solidity.Backend.Passes Solidity.Lowering.Readonly

/-- The payload of a source call is exactly its success data, or its revert data with the
flag down; a halt has none. Mutants: a revert counts as success, a revert loses its data, a
halt counts as an empty revert. -/
theorem payload_eq_some (result : Except Halt Roadmap.Outcome) (ok : Bool) (d : List UInt8) :
    SourceCallProducerV2.payload result = some (ok, d) ↔
      result = .ok (if ok then .success d else .revert d) := by
  rcases result with _ | _ | _ <;> cases ok <;> simp [SourceCallProducerV2.payload]

/-- The agreeing oracle's reply to any other input has no bytes; whether it accepts depends on `ok`.
Mutant: it answers `d` to every input. -/
theorem oracle_other {E : Env} {Γ : RCtx} {dn : DeclName} {ps rs : List STy}
    (i : InvocationFrame.Invocation E Γ dn ps rs) (m : MachineV2) (ok : Bool)
    (d x : List UInt8) (callee value : Fin W) (other : x ≠ SourceCallProducerV2.input i) :
    (SourceCallProducerV2.oracle i m ok d).reply callee value x = [] :=
  if_neg other

end Call

section Bytes

open Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- `SELFBALANCE` runs in the memory and environment component.
Mutant: `component` leaves it to the control component. -/
theorem effect_selfbalance (code : List UInt8) (s : Passes.Bytes.FullMachine.V2.State) :
    effect code (.op .SELFBALANCE) s = (memoryStep (.op .SELFBALANCE) s).map (·, none) := rfl

/-- `STOP` needs no operand. Mutant: it needs one. -/
theorem operands_stop : operands (.op .STOP) = 0 := rfl

/-- A symbolic cell reads as zero in the entry frame. Mutant: it reads as one. -/
theorem frameWords_slot {b cell : Nat} {m : Machine} {slot : Slot}
    (symbolic : LocalCoordinates.view b m.mem cell = .slot slot) :
    ProducerEntry.frameWords b m cell = wmod 0 := by
  simp only [ProducerEntry.frameWords, symbolic]

/-- A symbolic cell reads as zero in the heap image. Mutant: it reads as one. -/
theorem numeric_slot {cell : Nat} {m : Machine} {slot : Slot}
    (symbolic : m.mem cell = .slot slot) :
    (HeapRepresentation.numeric m cell).val = 0 := by
  simp only [HeapRepresentation.numeric, symbolic]

end Bytes

end Solidity.MutationKillsBackendPasses

/-- info: 'Solidity.MutationKillsBackendPasses.statement_structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendPasses.statement_structural
/-- info: 'Solidity.MutationKillsBackendPasses.callStatement_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendPasses.callStatement_call
/-- info: 'Solidity.MutationKillsBackendPasses.ofBase_machine' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendPasses.ofBase_machine
/-- info: 'Solidity.MutationKillsBackendPasses.reservesFrame_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendPasses.reservesFrame_false
/-- info: 'Solidity.MutationKillsBackendPasses.family_unmeasured' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendPasses.family_unmeasured
/-- info: 'Solidity.MutationKillsBackendPasses.input_free' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendPasses.input_free
/-- info: 'Solidity.MutationKillsBackendPasses.payload_eq_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendPasses.payload_eq_some
/-- info: 'Solidity.MutationKillsBackendPasses.oracle_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendPasses.oracle_other
/-- info: 'Solidity.MutationKillsBackendPasses.effect_selfbalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendPasses.effect_selfbalance
/-- info: 'Solidity.MutationKillsBackendPasses.operands_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendPasses.operands_stop
/-- info: 'Solidity.MutationKillsBackendPasses.frameWords_slot' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendPasses.frameWords_slot
/-- info: 'Solidity.MutationKillsBackendPasses.numeric_slot' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendPasses.numeric_slot
