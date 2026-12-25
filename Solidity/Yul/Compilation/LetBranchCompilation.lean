import Solidity.Yul.Compilation.LetSequenceCompilation
/-! One `if` around a `let` sequence. -/
namespace Solidity.Yul.Compilation.LetBranchCompilation

/-- Only an original `if` is accepted. -/
def lower {c : Control} {n : Nat} (fuel : Nat) (stmt : Stmt [] [] c n) : Option (Artifact 0 stmt) :=
 Artifact.Forms.visit {
  if_ := fun test body => ConditionalCompilation.lower fuel test (LetSequenceCompilation.lower fuel body) } stmt

end Solidity.Yul.Compilation.LetBranchCompilation

/-- info: 'Solidity.Yul.Compilation.LetBranchCompilation.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.LetBranchCompilation.lower
