import Solidity.Yul.Compilation.LetScopeCompilation
/-! Sequences whose leaves are single-word `let` scopes. -/
namespace Solidity.Yul.Compilation.LetSequenceCompilation

/-- Sequence recursion over `let` leaves. -/
def lower {c : Control} {n : Nat} (fuel : Nat) (stmt : Stmt [] [] c n) : Option (Artifact 0 stmt) :=
 match fuel with
 | 0 => none
 | fuel+1 => Artifact.Forms.visit {
  leaf := fun stmt => LetScopeCompilation.lower (fuel+1) stmt
  seq := fun a b => return .seq (← lower fuel a) (← lower fuel b) } stmt
termination_by structural fuel

end Solidity.Yul.Compilation.LetSequenceCompilation

/-- info: 'Solidity.Yul.Compilation.LetSequenceCompilation.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.LetSequenceCompilation.lower
