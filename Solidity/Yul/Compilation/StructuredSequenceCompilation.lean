import Solidity.Yul.Compilation.SequenceCompilation
/-! Recursive seq/if/zero/single-word let nodes over switch-sequence leaves. -/
namespace Solidity.Yul.Compilation.StructuredSequenceCompilation

/-- Every other form goes to the leaf visitor. -/
def lower {c : Control} {n : Nat} (fuel : Nat) (stmt : Stmt [] [] c n) : Option (Artifact 0 stmt) :=
 match fuel with
 | 0 => none
 | fuel+1 => Artifact.Forms.visit {
  leaf := fun stmt => SequenceCompilation.lower (fuel+1) stmt
  seq := fun a b => return .seq (← lower fuel a) (← lower fuel b)
  if_ := fun test body => ConditionalCompilation.lower fuel test (lower fuel body)
  zero := fun fresh body => (lower fuel body).bind (ZeroLoopScope.lower fresh)
  letOne := fun rhs body => LetScopeCompilation.scope fuel rhs (lower fuel body) } stmt
termination_by structural fuel

end Solidity.Yul.Compilation.StructuredSequenceCompilation

/-- info: 'Solidity.Yul.Compilation.StructuredSequenceCompilation.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.StructuredSequenceCompilation.lower
