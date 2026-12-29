import Solidity.Yul.Compilation.ConditionalCompilation
import Solidity.Yul.Compilation.ForCompilation
import Solidity.Yul.Compilation.NormalWordTransport
/-! Sequences and branches over normal statements and `for` leaves. No
early-control or nested for-body extension. -/
namespace Solidity.Yul.Compilation.LoopControlCompilation
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions

/-- Leaf constructor from an existing normal-control derivation. -/
def leaf {c : Control} {n fuel : Nat} {stmt : Stmt [] [] c n}
 (compiled : NormalControl.Derivation fuel stmt) (depth : Nat) : Option (Artifact depth stmt) :=
 Artifact.ofBlock (compiled.emit depth) fun block code emitted selected =>
  ⟨.ofTotalRun compiled.profile code _ compiled.update compiled.source
   (NormalWordTransport.machine compiled depth block code emitted selected),rfl⟩

/-- Compiler recursion fuel is not a source execution horizon for `for`. -/
def lower {c : Control} {n : Nat} (fuel : Nat) (stmt : Stmt [] [] c n) (depth : Nat) : Option (Artifact depth stmt) :=
 match fuel with
 | 0 => none
 | fuel+1 => Artifact.Forms.visit {
  leaf := fun stmt => (NormalControl.compile (fuel+1) stmt).bind (leaf · depth)
  seq := fun a b => return .seq (← lower fuel a depth) (← lower fuel b depth)
  if_ := fun test body => ConditionalCompilation.lower fuel test (lower fuel body depth)
  for_ := fun _ _ _ _ => ForCompilation.lower (fuel+1) _ depth } stmt
termination_by structural fuel

end Solidity.Yul.Compilation.LoopControlCompilation

/-- info: 'Solidity.Yul.Compilation.LoopControlCompilation.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.LoopControlCompilation.lower

/-- info: 'Solidity.Yul.Compilation.LoopControlCompilation.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.LoopControlCompilation.leaf
