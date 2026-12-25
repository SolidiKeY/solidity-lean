import Solidity.Backend.Environment.Crypto
import Solidity.Backend.Failure.Slice
import Solidity.Yul.Compilation.Allocation
import Solidity.Yul.Compilation.CaseCompilation
import Solidity.Yul.Compilation.ModularExpressions
import Solidity.Yul.Compilation.OpenStatements
import Solidity.Yul.Compilation.PhysicalCombination
import Solidity.Yul.Compilation.TraceFrameCapacity
import Solidity.Yul.Compilation.WordControl

/-!
# Mutation kills: Yul compilation

Each named mutant is one small change of a definition under `Yul/Compilation/` with which
every library module (`Solidity/`) using the definition still checked, and which the
theorem below it refutes.  `Bridge/` and `tests/` were not part of that check.
Theorems without a named mutant are steps of the next one.
-/

namespace Solidity.MutationKillsYulCompilation
open Solidity.Yul Solidity.Yul.Compilation Backend

/-- Arguments are placed in index order.  Mutant: `Frame.arg` counts from the last one. -/
theorem frame_arg_lt {a r l : Nat} (f : Frame a r l) (i j : Fin a) :
    f.arg i < f.arg j ↔ i < j := by
  simp only [Frame.arg, Fin.lt_def]
  omega

/-- The limit is the slot after the last local.  Mutant: `Frame.limit` is one larger. -/
theorem frame_limit_tight {a r l : Nat} (f : Frame a r (l + 1)) :
    f.limit = f.local (Fin.last l) + 1 := by
  simp only [Frame.limit, Frame.local, Fin.val_last]
  omega

/-- Consecutive labels are adjacent.  Mutant: `label` takes every second number. -/
theorem label_succ {n : Nat} (base : Nat) (i : Fin n) :
    label base i.succ = label base i.castSucc + 1 := by
  simp only [label, Fin.val_succ, Fin.coe_castSucc]
  omega

/-- Mutant: `selectUnaryOpcode` exchanges `ISZERO` and `NOT`. -/
theorem selectUnaryOpcode_opcode (opcode : Op) (selected : UnarySelection)
    (accepts : selectUnaryOpcode opcode = some selected) : selected.opcode = opcode := by
  cases opcode <;> cases accepts <;> rfl

/-- Mutant: `selectTernaryOpcode` exchanges `ADDMOD` and `MULMOD`. -/
theorem selectTernaryOpcode_opcode (opcode : Op) (selected : TernarySelection)
    (accepts : selectTernaryOpcode opcode = some selected) : selected.opcode = opcode := by
  cases opcode <;> cases accepts <;> rfl

/-- The stack words go to memory from address 0 up, the top one first.
Mutant: `observeWords` starts at address 32. -/
theorem observeWords_two (a b : Environment.Word) (tail : List Environment.Word)
    (m : Environment.Memory) :
    Environment.runCrypto (observeWords 2) ⟨a :: b :: tail, m⟩ =
      some ⟨tail, Environment.writeBytes (Environment.writeBytes m 0
        (Semantics.wordBytes a.1.toNat)) 32 (Semantics.wordBytes b.1.toNat)⟩ := rfl

/-- `MCOPY` finds destination 128, source 31 and size 32, top first.
Mutant: `physicalSuffix` exchanges destination and source. -/
theorem physicalSuffix_copy :
    physicalSuffix[23]? = some (.op .MCOPY) ∧
      Scalar.run (physicalSuffix.extract 20 23) [] = some [128, 31, 32] := by
  decide +kernel

/-- The code after `observeWords 8` returns the first 256 bytes of memory, the room of eight
words.  Mutant: `physicalProgram` returns 224 bytes. -/
theorem physicalProgram_returns (a b : Scalar.Word) (s : Failure.Slice.Machine) :
    ∃ p q, physicalProgram a b = p ++ observeWords 8 ++ q ∧
      Failure.Slice.run q s =
        some (s, some (.success (Failure.Slice.getBytes s.memory 0 (32 * 8)))) :=
  ⟨_, [Scalar.pushWord 256, Scalar.pushWord 0, .op .RETURN], rfl, rfl⟩

theorem selectInstr_word (i : Backend.Instr) (j : Evm.Instr)
    (selected : NumericMachine.selectInstr i = some j) : WordMachine.selectInstr i = some j := by
  cases i with
  | push => exact selected
  | op o => cases o <;> first | exact selected | cases selected

theorem selectCode_word (p : Program) (q : List Evm.Instr)
    (selected : NumericMachine.selectCode p = some q) : WordMachine.selectCode p = some q := by
  induction p generalizing q with
  | nil => exact selected
  | cons i p ih =>
    obtain ⟨j, hi, rest⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨r, hp, rfl⟩ := Option.map_eq_some_iff.mp rest
    simp only [WordMachine.selectCode, selectInstr_word i j hi, ih r hp, Option.bind_some,
      Option.map_some]

/-- When the numeric selection accepts a block, the word selection gives the same code.
Mutant: `MachineControl.blockCode` exchanges the condition and the body of a loop. -/
theorem blockCode_word (b : Block) (q : List Evm.Instr)
    (selected : MachineControl.blockCode b = some q) : WordControl.blockCode b = some q := by
  induction b generalizing q with
  | code p => exact selectCode_word p q selected
  | seq a b iha ihb =>
    obtain ⟨x, ha, rest⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨y, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
    simp only [WordControl.blockCode, iha x ha, ihb y hb, Option.bind_some, Option.map_some]
  | ite c a b iha ihb =>
    obtain ⟨x, hc, rest⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨y, ha, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨z, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
    simp only [WordControl.blockCode, selectCode_word c x hc, iha y ha, ihb z hb,
      Option.bind_some, Option.map_some]
  | loop c b ih =>
    obtain ⟨x, hc, rest⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨y, hb, rfl⟩ := Option.map_eq_some_iff.mp rest
    simp only [WordControl.blockCode, selectCode_word c x hc, ih y hb, Option.bind_some,
      Option.map_some]

/-- The capacity check alone decides `frame?`.  Mutant: it also refuses a program that
reaches exactly 1024 words. -/
theorem frame?_isSome (p : Program) (input output : Scalar.Stack)
    (ran : Scalar.run p input = some output) :
    (TraceFrameCapacity.frame? p input output ran).isSome =
      Scalar.stackBound p (input.length : Int) := by
  unfold TraceFrameCapacity.frame?
  split
  next bounded => exact bounded.symm
  next refused => exact (Bool.not_eq_true _ ▸ refused : _ = false).symm

/-- The empty case list compiles with any fuel.  Mutant: it is refused at fuel 0. -/
theorem caseCompile_nil {c : Control} {n : Nat} (fuel : Nat) :
    CaseCompilation.compile fuel (.nil : Cases [] [] c n) = some (.nil fuel) := by
  cases fuel <;> rfl

/-- Mutant: `SignedExpressions.compile` without `sar`. -/
theorem signedCompile_sar {n : Nat} (fuel : Nat) (w : Fin 2 → Word) :
    (SignedExpressions.compile (n := n) (fuel + 2)
      (.builtin (.pure .sar) fun i => .literal (w i))).isSome = true := rfl

/-- Mutant: `BitExpressions.compile` without `shr`. -/
theorem bitCompile_shr {n : Nat} (fuel : Nat) (w : Fin 2 → Word) :
    (BitExpressions.compile (n := n) (fuel + 2)
      (.builtin (.pure .shr) fun i => .literal (w i))).isSome = true := rfl

/-- Mutant: `ModularExpressions.compile` without `mulmod`. -/
theorem modularCompile_mulmod {n : Nat} (fuel : Nat) (w : Fin 3 → Word) :
    (ModularExpressions.compile (n := n) (fuel + 2)
      (.builtin (.pure .mulmod) fun i => .literal (w i))).isSome = true := rfl

/-- `skip` is supported at any positive fuel.  Mutant: `OpenStatements.supported` refuses it. -/
theorem supported_skip {X : List ExternalType} {c : Control} {n : Nat} (fuel : Nat) :
    (OpenStatements.supported (fuel + 1) (.skip : Yul.Stmt [] X c n)).isSome = true := rfl

end Solidity.MutationKillsYulCompilation

/-- info: 'Solidity.MutationKillsYulCompilation.frame_arg_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.frame_arg_lt
/-- info: 'Solidity.MutationKillsYulCompilation.frame_limit_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.frame_limit_tight
/-- info: 'Solidity.MutationKillsYulCompilation.label_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.label_succ
/-- info: 'Solidity.MutationKillsYulCompilation.selectUnaryOpcode_opcode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.selectUnaryOpcode_opcode
/-- info: 'Solidity.MutationKillsYulCompilation.selectTernaryOpcode_opcode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.selectTernaryOpcode_opcode
/-- info: 'Solidity.MutationKillsYulCompilation.observeWords_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.observeWords_two
/-- info: 'Solidity.MutationKillsYulCompilation.physicalSuffix_copy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.physicalSuffix_copy
/-- info: 'Solidity.MutationKillsYulCompilation.physicalProgram_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.physicalProgram_returns
/-- info: 'Solidity.MutationKillsYulCompilation.selectInstr_word' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.selectInstr_word
/-- info: 'Solidity.MutationKillsYulCompilation.selectCode_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.selectCode_word
/-- info: 'Solidity.MutationKillsYulCompilation.blockCode_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.blockCode_word
/-- info: 'Solidity.MutationKillsYulCompilation.frame?_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.frame?_isSome
/-- info: 'Solidity.MutationKillsYulCompilation.caseCompile_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.caseCompile_nil
/-- info: 'Solidity.MutationKillsYulCompilation.signedCompile_sar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.signedCompile_sar
/-- info: 'Solidity.MutationKillsYulCompilation.bitCompile_shr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.bitCompile_shr
/-- info: 'Solidity.MutationKillsYulCompilation.modularCompile_mulmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.modularCompile_mulmod
/-- info: 'Solidity.MutationKillsYulCompilation.supported_skip' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsYulCompilation.supported_skip
