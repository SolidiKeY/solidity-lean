import Solidity.Yul.Compilation.MultiSwitchCompilation
/-! Sequences whose leaves are scoped control or finite-case switches. -/
namespace Solidity.Yul.Compilation.SequenceCompilation

/-- Sequence recursion; a leaf is scoped control first, then a switch. -/
def lower {c : Control} {n : Nat} (fuel : Nat) (stmt : Stmt [] [] c n) : Option (Artifact 0 stmt) :=
 match fuel with
 | 0 => none
 | fuel+1 => Artifact.Forms.visit {
  leaf := fun stmt => ScopedControlCompilation.lower (fuel+1) stmt <|> MultiSwitchCompilation.lower (fuel+1) stmt
  seq := fun a b => return .seq (← lower fuel a) (← lower fuel b) } stmt
termination_by structural fuel

end Solidity.Yul.Compilation.SequenceCompilation

/-- info: 'Solidity.Yul.Compilation.SequenceCompilation.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.SequenceCompilation.lower
