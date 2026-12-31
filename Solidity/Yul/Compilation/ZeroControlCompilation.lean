import Solidity.Yul.Compilation.LetControlCompilation
/-! The `zero` binder around recursive `let` control. -/
namespace Solidity.Yul.Compilation.ZeroControlCompilation

/-- Only an original `zero` is accepted. -/
def lower {c : Control} {n : Nat} (fuel : Nat) (stmt : Stmt [] [] c n) : Option (Artifact 0 stmt) :=
 Artifact.Forms.visit {
  zero := fun fresh body => (LetControlCompilation.lower fuel body).bind (ZeroLoopScope.lower fresh) } stmt

end Solidity.Yul.Compilation.ZeroControlCompilation

/-- info: 'Solidity.Yul.Compilation.ZeroControlCompilation.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ZeroControlCompilation.lower
