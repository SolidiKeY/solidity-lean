import Solidity.Yul.Compilation.Artifact
/-! Actual finite original loop-phase completion through generic body/post
artifacts. Existing source and model loop executors are
unchanged; no native/divergence/capacity/G24 adequacy is inferred. -/
namespace Solidity.Yul.Compilation.ScopedLoopExecution
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions
variable {c : Control} {n fc : Nat} {test : Expr [] [] n 1}
 {step : Stmt [] [] ⟨c.function,false⟩ n} {work : Stmt [] [] ⟨c.function,true⟩ n}

theorem finite (condition : ProducerExpressions.Compiled fc test)
 (post : Artifact 0 step) (body : Artifact 0 work) (guard : Artifact.Operand condition.lowered 0)
 (horizon : Nat) (locals : Vector Scalar.Word n) (result : Outcome c n)
 (ran : evalLoop horizon .nil True.intro test condition.profile step post.profile
   work body.profile (sourceLocals locals) = some result)
 (m : Evm.Machine) (caller : List Evm.Word) :
 ∃ out : Vector Scalar.Word n, result = ⟨sourceLocals out,.normal⟩ ∧
 Evm.loopIterN (Evm.run guard.code) (Evm.run (body.code++post.code)) horizon
   {m with stack := locals.toList.map coreWord++caller} =
 .inr (.ok {m with stack := out.toList.map coreWord++caller} 0) := by
 exact SourceLoop.finite_components condition post.profile body.profile
   post.code body.code _ _ guard.emitted guard.selected m caller
   (post.forward m caller) (body.forward m caller)
   horizon locals result ran

theorem model (condition : ProducerExpressions.Compiled fc test)
 (post : Artifact 0 step) (body : Artifact 0 work) (guard : Artifact.Operand condition.lowered 0)
 (horizon : Nat) (locals : Vector Scalar.Word n) (result : Outcome c n)
 (ran : evalLoop horizon .nil True.intro test condition.profile step post.profile
   work body.profile (sourceLocals locals) = some result)
 (m : Evm.Machine) (caller : List Evm.Word) :
 ∃ out : Vector Scalar.Word n, result = ⟨sourceLocals out,.normal⟩ ∧
 Evm.run [.loop guard.code (body.code++post.code)] {m with stack := locals.toList.map coreWord++caller} =
 .ok {m with stack := out.toList.map coreWord++caller} 0 := by
 obtain ⟨out,same,completed⟩ := finite condition post body guard horizon locals result ran m caller
 refine ⟨out,same,?_⟩
 have ended := Evm.loopRun_of_iterN completed
 change (Evm.loopRun (Evm.run guard.code) (Evm.run (body.code++post.code)) _).bind
   (fun next pending => Evm.exec [] pending next) = _
 rw [ended]
 rfl

end Solidity.Yul.Compilation.ScopedLoopExecution

/-- info: 'Solidity.Yul.Compilation.ScopedLoopExecution.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ScopedLoopExecution.finite

/-- info: 'Solidity.Yul.Compilation.ScopedLoopExecution.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ScopedLoopExecution.model
