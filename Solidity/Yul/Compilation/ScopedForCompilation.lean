import Solidity.Yul.Compilation.ScopedControlCompilation
import Solidity.Yul.Compilation.ScopedLoopCompletion
/-! The `for` constructor of the generic artifact from its component
artifacts, at depth zero. Successful target phases derive genuine original
source completions; this is not logical Source/G24/native closure. -/
namespace Solidity.Yul.Compilation.ScopedForCompilation
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions

/-- Compose genuine original initializer and phase source completions. The
arbitrary source components prevent concrete evaluator reduction from hiding
the bind; no compiler/target run or new calling convention is assumed. -/
theorem source_for {c : Control} {n : Nat}
 {pre : Stmt [] [] ⟨c.function,false⟩ n} {test : Expr [] [] n 1}
 {post : Stmt [] [] ⟨c.function,false⟩ n} {body : Stmt [] [] ⟨c.function,true⟩ n}
 (hp : StmtWordP pre) (ht : ExprWordP test) (hs : StmtWordP post) (hb : StmtWordP body)
 (horizon : Nat) (locals mid out : Vector Scalar.Word n)
 (started : evalStmt horizon .nil True.intro pre hp (sourceLocals locals) = some ⟨sourceLocals mid,.normal⟩)
 (completed : evalLoop horizon .nil True.intro test ht post hs body hb (sourceLocals mid) =
   some (⟨sourceLocals out,.normal⟩ : Outcome c n)) :
 evalStmt (horizon+1) .nil True.intro (.for_ pre test post body) ⟨hp,ht,hs,hb⟩ (sourceLocals locals) =
 some (⟨sourceLocals out,.normal⟩ : Outcome c n) := by
 change Option.bind (evalStmt horizon .nil True.intro pre hp (sourceLocals locals)) _ = _
 rw [started]
 exact completed

/-- `for` from its compiled test, the test's selected code and the three
component artifacts. The loop code is `body` then `post`. -/
def artifact {c : Control} {n fc : Nat} {pre : Stmt [] [] ⟨c.function,false⟩ n} {test : Expr [] [] n 1}
 {post : Stmt [] [] ⟨c.function,false⟩ n} {body : Stmt [] [] ⟨c.function,true⟩ n}
 (initializer : Artifact 0 pre) (condition : ProducerExpressions.Compiled fc test)
 (guard : Artifact.Operand condition.lowered 0) (step : Artifact 0 post) (work : Artifact 0 body) :
 Artifact 0 (.for_ (c := c) pre test post body) :=
 .ofZero ⟨initializer.profile,condition.profile,step.profile,work.profile⟩
  (initializer.code++[.loop guard.code (work.code++step.code)])
  (by
   intro horizon locals result ran m caller
   cases horizon with
   | zero => cases ran
   | succ horizon =>
     change Option.bind (evalStmt horizon .nil True.intro pre initializer.profile (sourceLocals locals)) _ = some result at ran
     obtain ⟨middle,started,remaining⟩ := Option.bind_eq_some_iff.mp ran
     obtain ⟨mid,same,entering⟩ := initializer.forward m caller horizon locals middle started
     subst middle
     obtain ⟨out,same,looping⟩ := ScopedLoopExecution.model condition step work guard horizon mid result remaining m caller
     exact ⟨out,same,(Evm.run_append_ok entering).trans looping⟩)
  (by
   intro locals m final caller skip ran
   obtain ⟨middle,pending,entering,looping⟩ := Artifact.run_split ran
   obtain ⟨hi,mid,started,done,frame⟩ := initializer.reflected locals m middle caller pending entering
   subst done frame
   obtain ⟨hl,out,completed,done,frame⟩ :=
     ScopedLoopCompletion.model_to_source (c := c) condition step work guard mid m final caller skip looping
   exact ⟨max hi hl+1,out,source_for (c := c) initializer.profile condition.profile step.profile work.profile
     (max hi hl) locals mid out (evalStmt_stable (Nat.le_max_left hi hl) .nil True.intro pre initializer.profile _ started)
     (CompletionControls.completed_horizon
       (fun fuel => evalLoop fuel .nil True.intro test condition.profile post step.profile body work.profile (sourceLocals mid))
       (fun fuel extra => evalLoop_refines_add fuel extra .nil True.intro test condition.profile
         post step.profile body work.profile (sourceLocals mid))
       (Nat.le_max_right hi hl) completed),done,frame⟩)

/-- Only an original `for` with scoped-control components is accepted. -/
def lower {c : Control} {n : Nat} (fuel : Nat) (stmt : Stmt [] [] c n) : Option (Artifact 0 stmt) :=
 Artifact.Forms.visit {
  for_ := fun pre test post body => do
   let initializer ← ScopedControlCompilation.lower fuel pre
   let condition ← PureExpressions.compile fuel test
   let guard ← Artifact.Operand.select condition.lowered 0
   let step ← ScopedControlCompilation.lower fuel post
   let work ← ScopedControlCompilation.lower fuel body
   return artifact initializer condition guard step work } stmt

end Solidity.Yul.Compilation.ScopedForCompilation

/-- info: 'Solidity.Yul.Compilation.ScopedForCompilation.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ScopedForCompilation.lower

/-- info: 'Solidity.Yul.Compilation.ScopedForCompilation.source_for' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ScopedForCompilation.source_for

/-- info: 'Solidity.Yul.Compilation.ScopedForCompilation.artifact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ScopedForCompilation.artifact
