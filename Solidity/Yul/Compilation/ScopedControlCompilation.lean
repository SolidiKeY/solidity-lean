import Solidity.Yul.Compilation.LetScopeCompilation
/-! Recursive seq/if/zero/single-word let nodes over structured-loop leaves, with
the local context varying under binders. -/
namespace Solidity.Yul.Compilation.ScopedControlCompilation

/-- Every other form goes to the leaf visitor. -/
def lower {c : Control} {n : Nat} (fuel : Nat) (stmt : Stmt [] [] c n) : Option (Artifact 0 stmt) :=
 match fuel with
 | 0 => none
 | fuel+1 => Artifact.Forms.visit {
  leaf := fun stmt => LoopControlCompilation.lower (fuel+1) stmt 0
  seq := fun a b => return .seq (← lower fuel a) (← lower fuel b)
  if_ := fun test body => ConditionalCompilation.lower fuel test (lower fuel body)
  zero := fun fresh body => (lower fuel body).bind (ZeroLoopScope.lower fresh)
  letOne := fun rhs body => LetScopeCompilation.scope fuel rhs (lower fuel body) } stmt
termination_by structural fuel

end Solidity.Yul.Compilation.ScopedControlCompilation

/-- info: 'Solidity.Yul.Compilation.ScopedControlCompilation.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ScopedControlCompilation.lower
