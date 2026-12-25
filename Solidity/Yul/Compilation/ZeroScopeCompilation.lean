import Solidity.Yul.Compilation.LoopControlCompilation
import Solidity.Yul.Compilation.ZeroLoopScope
/-! The `zero` binder around a structured-loop body, at depth zero. -/
namespace Solidity.Yul.Compilation.ZeroScopeCompilation

/-- Only an original `zero` is accepted. -/
def lower {c : Control} {n : Nat} (fuel : Nat) (stmt : Stmt [] [] c n) : Option (Artifact 0 stmt) :=
 Artifact.Forms.visit {
  zero := fun fresh body => (LoopControlCompilation.lower fuel body 0).bind (ZeroLoopScope.lower fresh) } stmt

end Solidity.Yul.Compilation.ZeroScopeCompilation

/-- info: 'Solidity.Yul.Compilation.ZeroScopeCompilation.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ZeroScopeCompilation.lower
