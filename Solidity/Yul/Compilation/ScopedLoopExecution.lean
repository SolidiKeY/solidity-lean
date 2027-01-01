import Solidity.Yul.Compilation.Artifact
/-! Actual finite original loop-phase completion through generic body/post
artifacts. Existing source and model loop executors are
unchanged; no native/divergence/capacity/G24 adequacy is inferred. -/
namespace Solidity.Yul.Compilation.ScopedLoopExecution
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions
variable {c : Control} {n fc : Nat} {test : Expr [] [] n 1}
 {step : Stmt [] [] ⟨c.function,false⟩ n} {work : Stmt [] [] ⟨c.function,true⟩ n}

/-- Finite source-loop completion runs the selected guard and body-before-post
code at the same horizon. -/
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
 induction horizon generalizing locals result with
 | zero => cases ran
 | succ horizon ih =>
   change Option.bind (evalExpr horizon .nil True.intro test condition.profile (sourceLocals locals)) _ = some result at ran
   obtain ⟨values,tested,remaining⟩ := Option.bind_eq_some_iff.mp ran
   have same := evalExpr_completed_unique .nil True.intro test condition.profile (sourceLocals locals)
     tested (condition.source locals)
   subst values
   change (if (condition.value locals).toNat = 0 then
     some (⟨sourceLocals locals,.normal⟩ : Outcome c n) else _) = some result at remaining
   have testedTarget : Evm.run guard.code {m with stack := locals.toList.map coreWord++caller} =
     .ok {m with stack := coreWord (condition.value locals)::(locals.toList.map coreWord++caller)} 0 := by
     simpa only [Vector.toList_empty,List.nil_append] using
       guard.run locals #v[] m caller
   by_cases zero : condition.value locals = 0
   · have zn : (condition.value locals).toNat = 0 := congrArg BitVec.toNat zero
     rw [if_pos zn] at remaining
     refine ⟨locals,(Option.some.inj remaining).symm,?_⟩
     rw [Evm.loopIterN,Evm.loopTurn,testedTarget,zero]
     rfl
   · have nz : (condition.value locals).toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
     rw [if_neg nz] at remaining
     change Option.bind (evalStmt horizon .nil True.intro work body.profile (sourceLocals locals)) _ = some result at remaining
     obtain ⟨afterBody,bodySource,remaining⟩ := Option.bind_eq_some_iff.mp remaining
     obtain ⟨mid,same,bodyTarget⟩ := body.forward m caller horizon locals afterBody bodySource
     subst afterBody
     change Option.bind (evalStmt horizon .nil True.intro step post.profile (sourceLocals mid)) _ = some result at remaining
     obtain ⟨afterPost,postSource,remaining⟩ := Option.bind_eq_some_iff.mp remaining
     obtain ⟨next,same,postTarget⟩ := post.forward m caller horizon mid afterPost postSource
     subst afterPost
     change evalLoop horizon .nil True.intro test condition.profile step post.profile
       work body.profile (sourceLocals next) = some result at remaining
     obtain ⟨out,same,completed⟩ := ih next result remaining
     have iteration : Evm.run (body.code++post.code) {m with stack := locals.toList.map coreWord++caller} =
       .ok {m with stack := next.toList.map coreWord++caller} 0 := by
       rw [Evm.run_append_ok bodyTarget]
       exact postTarget
     refine ⟨out,same,?_⟩
     have turn : Evm.loopTurn (Evm.run guard.code) (Evm.run (body.code++post.code))
         {m with stack := locals.toList.map coreWord++caller} =
       .inl {m with stack := next.toList.map coreWord++caller} := by
       rw [Evm.loopTurn,testedTarget]
       exact (if_neg nz).trans (by rw [iteration])
     rw [Evm.loopIterN,turn]
     exact completed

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

/-- The emitted loop block selects exactly the instruction `model` executes,
for any blocks whose selections are the component codes. -/
theorem selection {condition : ProducerExpressions.Compiled fc test}
 (post : Artifact 0 step) (body : Artifact 0 work) (guard : Artifact.Operand condition.lowered 0)
 {postBlock bodyBlock : Backend.Block} (posted : WordControl.blockCode postBlock = some post.code)
 (worked : WordControl.blockCode bodyBlock = some body.code) :
 (condition.lowered.code 0).map (fun p => Backend.Block.loop p (.seq bodyBlock postBlock)) =
  some (.loop guard.program (.seq bodyBlock postBlock)) ∧
 WordControl.blockCode (.loop guard.program (.seq bodyBlock postBlock)) =
  some [.loop guard.code (body.code++post.code)] := by
 refine ⟨by rw [guard.emitted]; rfl,?_⟩
 change (WordMachine.selectCode guard.program).bind (fun q =>
   ((WordControl.blockCode bodyBlock).bind (fun b => (WordControl.blockCode postBlock).map (fun p => b++p))).map
     (fun b => [Evm.Instr.loop q b])) = _
 rw [guard.selected,worked,posted]
 rfl

end Solidity.Yul.Compilation.ScopedLoopExecution

/-- info: 'Solidity.Yul.Compilation.ScopedLoopExecution.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ScopedLoopExecution.finite

/-- info: 'Solidity.Yul.Compilation.ScopedLoopExecution.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ScopedLoopExecution.model

/-- info: 'Solidity.Yul.Compilation.ScopedLoopExecution.selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ScopedLoopExecution.selection
