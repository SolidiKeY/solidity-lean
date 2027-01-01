import Solidity.Yul.Compilation.Artifact
import Solidity.Yul.Compilation.FramedBranch
import Solidity.Yul.Compilation.PureExpressions
/-! The `if` constructor of the generic artifact, at every newer-prefix depth.
Only the selected arm must complete. This adds no source AST, state or native
calling convention; Source/G24 and capacity stay separate. -/
namespace Solidity.Yul.Compilation.ConditionalCompilation
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions
variable {c : Control} {n fuel depth : Nat} {test : Expr [] [] n 1} {body : Stmt [] [] c n}

/-- A completed guard selects the original arm at the same horizon. -/
theorem source_step (condition : ProducerExpressions.Compiled fuel test) (hb : StmtWordP body)
 (horizon : Nat) (bound : fuel ≤ horizon) (locals : Vector Scalar.Word n) :
 evalStmt (horizon+1) .nil True.intro (.if_ test body) ⟨condition.profile,hb⟩ (sourceLocals locals) =
 if condition.value locals = 0 then some ⟨sourceLocals locals,.normal⟩
 else evalStmt horizon .nil True.intro body hb (sourceLocals locals) := by
 change Option.bind (evalExpr horizon .nil True.intro test condition.profile (sourceLocals locals)) _ = _
 rw [evalExpr_stable bound .nil True.intro test condition.profile (sourceLocals locals) (condition.source locals)]
 change (if (condition.value locals).toNat = 0 then _ else _) = _
 by_cases zero : condition.value locals = 0
 · rw [if_pos zero,if_pos (show (condition.value locals).toNat = 0 from congrArg BitVec.toNat zero)]
   rfl
 · rw [if_neg zero,if_neg (show ¬(condition.value locals).toNat = 0 from fun h => zero (BitVec.eq_of_toNat_eq h))]
   rfl

/-- False source guard completes without a body-run premise. -/
theorem source_false (condition : ProducerExpressions.Compiled fuel test) (hb : StmtWordP body)
 (locals : Vector Scalar.Word n) (zero : condition.value locals = 0) :
 evalStmt (fuel+1) .nil True.intro (.if_ test body) ⟨condition.profile,hb⟩ (sourceLocals locals) =
 some ⟨sourceLocals locals,.normal⟩ :=
 (source_step condition hb fuel (Nat.le_refl _) locals).trans (if_pos zero)

/-- Taken-body completion gives a sufficient source horizon. -/
theorem source_true (condition : ProducerExpressions.Compiled fuel test) (hb : StmtWordP body)
 (horizon : Nat) (locals out : Vector Scalar.Word n) (nonzero : condition.value locals ≠ 0)
 (ran : evalStmt horizon .nil True.intro body hb (sourceLocals locals) = some ⟨sourceLocals out,.normal⟩) :
 evalStmt (max fuel horizon+1) .nil True.intro (.if_ test body) ⟨condition.profile,hb⟩ (sourceLocals locals) =
 some ⟨sourceLocals out,.normal⟩ :=
 (source_step condition hb _ (Nat.le_max_left _ _) locals).trans ((if_neg nonzero).trans
   (evalStmt_stable (Nat.le_max_right _ _) .nil True.intro body hb _ ran))

/-- Exact conditional driver for any arm code, even if the arm fails. -/
theorem machine {value : Vector Scalar.Word n → Scalar.Word} {expr : LoweredExpr n value}
 (guard : Artifact.Operand expr depth) (arm : List Evm.Instr)
 (locals : Vector Scalar.Word n) (newer : Vector Scalar.Word depth) (m : Evm.Machine) (caller : List Evm.Word) :
 Evm.run (MachineControl.branchCode guard.code arm [])
   {m with stack := (newer.toList++locals.toList).map coreWord++caller} =
 if value locals = 0 then .ok {m with stack := (newer.toList++locals.toList).map coreWord++caller} 0
 else Evm.run arm {m with stack := (newer.toList++locals.toList).map coreWord++caller} := by
 rw [MachineControl.branchCode,Evm.run_append_ok (guard.run locals newer m caller)]
 by_cases zero : value locals = 0
 · rw [if_pos zero,zero]
   exact Evm.exec_length arm _
 · rw [if_neg zero]
   exact FramedBranch.nonzero_tail (value locals) arm []
     {m with stack := (newer.toList++locals.toList).map coreWord++caller} zero

/-- `if` from its compiled test, the test's selected code and the arm's artifact. -/
def artifact (condition : ProducerExpressions.Compiled fuel test)
 (guard : Artifact.Operand condition.lowered depth) (arm : Artifact depth body) :
 Artifact depth (.if_ test body) where
 profile := ⟨condition.profile,arm.profile⟩
 code := MachineControl.branchCode guard.code arm.code []
 source_to_model := by
  intro horizon locals result ran newer m caller
  have source := (source_step condition arm.profile _ (Nat.le_max_left fuel horizon) locals).symm.trans
    (evalStmt_stable (Nat.le_succ_of_le (Nat.le_max_right fuel horizon)) .nil True.intro _ _ _ ran)
  rw [machine guard arm.code locals newer m caller]
  by_cases zero : condition.value locals = 0
  · rw [if_pos zero] at source ⊢
    exact ⟨locals,(Option.some.inj source).symm,rfl⟩
  · rw [if_neg zero] at source ⊢
    exact arm.source_to_model _ locals result source newer m caller
 model_to_source := by
  intro locals newer m final caller skip ran
  rw [machine guard arm.code locals newer m caller] at ran
  by_cases zero : condition.value locals = 0
  · rw [if_pos zero] at ran
    have parts := Evm.Out.ok.inj ran
    exact ⟨_,locals,source_false condition arm.profile locals zero,parts.2.symm,parts.1.symm⟩
  · rw [if_neg zero] at ran
    obtain ⟨horizon,out,source,done,frame⟩ := arm.model_to_source locals newer m final caller skip ran
    exact ⟨_,out,source_true condition arm.profile horizon locals out zero source,done,frame⟩

/-- Compile the test and take the lowered arm; refusal of either is refusal. -/
def lower (fuel : Nat) (test : Expr [] [] n 1) (arm : Option (Artifact depth body)) :
 Option (Artifact depth (.if_ test body)) := do
 let condition ← PureExpressions.compile fuel test
 let guard ← Artifact.Operand.select condition.lowered depth
 return artifact condition guard (← arm)

end Solidity.Yul.Compilation.ConditionalCompilation

/-- info: 'Solidity.Yul.Compilation.ConditionalCompilation.source_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ConditionalCompilation.source_false

/-- info: 'Solidity.Yul.Compilation.ConditionalCompilation.source_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ConditionalCompilation.source_true

/-- info: 'Solidity.Yul.Compilation.ConditionalCompilation.machine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ConditionalCompilation.machine

/-- info: 'Solidity.Yul.Compilation.ConditionalCompilation.artifact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ConditionalCompilation.artifact
