import Solidity.Backend.Selection.StackSelection

/-!
# Mutation kills: instruction selection

Each theorem is a law of a definition of `Backend/Selection/` that one small change of
the definition breaks, where the modules under `Solidity/` using the definition still
checked.  `Bridge/` was not rebuilt; its `InstructionSelectionAgreement` states the four
selector cases one by one.  The docstrings name the change.
-/

namespace Solidity.MutationKillsBackendSelection

open Solidity.Backend Solidity.Backend.Selection

/-- Off `PUSH`, the numeric selector chooses exactly what the arithmetic, bitwise, unsigned
and signed component selectors choose.  Mutants: `selectArithmetic` without `EXP`,
`selectBitwiseComparison` without `XOR`, `selectUnsigned` without `SHR`,
`selectSigned` without `SMOD`. -/
theorem selectNumeric_components (i : Evm.Instr) (h : ∀ w, i ≠ .push w) :
    selectNumeric i = ((selectArithmetic i).or (selectBitwiseComparison i)).or
      ((selectUnsigned i).or (selectSigned i)) := by
  cases i <;> first | rfl | exact absurd rfl (h _)

/-- The duplication that fills the stack to its limit copies the top word: `DUP1`.
Mutant: it is `DUP2`, which gives the same stack because all words are equal. -/
theorem nearFullDup_code : StackControls.nearFullDup.code = [.op (.DUP 0)] := rfl

/-- The exchange on a full stack takes the word next to the top: `SWAP1`.
Mutant: it is `SWAP2`, which gives the same stack because all words are equal. -/
theorem fullSwap_code : StackControls.fullSwap.code = [.op (.SWAP 0)] := rfl

end Solidity.MutationKillsBackendSelection

/-- info: 'Solidity.MutationKillsBackendSelection.selectNumeric_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendSelection.selectNumeric_components
/-- info: 'Solidity.MutationKillsBackendSelection.nearFullDup_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendSelection.nearFullDup_code
/-- info: 'Solidity.MutationKillsBackendSelection.fullSwap_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendSelection.fullSwap_code
