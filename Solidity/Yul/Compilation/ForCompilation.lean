import Solidity.Yul.Compilation.Artifact
import Solidity.Yul.Compilation.InitializedLoopCompletion
import Solidity.Yul.Compilation.ScopedStatements
/-! The `for` constructor whose components are normal statement certificates,
at every newer-prefix depth. The fuel bounds component certificates, not whole
loop execution; early control, Source/G24 and native adequacy remain open. -/
namespace Solidity.Yul.Compilation.ForCompilation
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions

/-- `for` from its four compiled components; missing emission or selection refuses. -/
def artifact {c : Control} {n fuel : Nat} {pre : Stmt [] [] ⟨c.function,false⟩ n} {test : Expr [] [] n 1}
 {post : Stmt [] [] ⟨c.function,false⟩ n} {body : Stmt [] [] ⟨c.function,true⟩ n}
 (initializer : ProducerStatements.Compiled fuel pre) (condition : ProducerExpressions.Compiled fuel test)
 (step : ProducerStatements.Compiled fuel post) (work : ProducerStatements.Compiled fuel body) (depth : Nat) :
 Option (Artifact depth (.for_ (c := c) pre test post body)) :=
 Artifact.ofBlock (SourceLoopInitializer.emit initializer condition step work depth) fun block code emitted selected =>
  ⟨{ profile := ⟨initializer.profile,condition.profile,step.profile,work.profile⟩
     code := code
     source_to_model := SourceLoopInitializer.source_to_model initializer condition step work depth block code emitted selected
     model_to_source := InitializedLoopCompletion.model_to_source initializer condition step work depth block code emitted selected },rfl⟩

/-- Only an original `for` with normal components is accepted. -/
def lower {c : Control} {n : Nat} (fuel : Nat) (stmt : Stmt [] [] c n) (depth : Nat) : Option (Artifact depth stmt) :=
 Artifact.Forms.visit {
  for_ := fun pre test post body => do
   let initializer ← ScopedStatements.compile fuel pre
   let condition ← PureExpressions.compile fuel test
   let step ← ScopedStatements.compile fuel post
   let work ← ScopedStatements.compile fuel body
   artifact initializer condition step work depth } stmt

end Solidity.Yul.Compilation.ForCompilation

/-- info: 'Solidity.Yul.Compilation.ForCompilation.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ForCompilation.lower

/-- info: 'Solidity.Yul.Compilation.ForCompilation.artifact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ForCompilation.artifact
