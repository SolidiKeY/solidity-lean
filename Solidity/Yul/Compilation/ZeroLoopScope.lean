import Solidity.Yul.Compilation.ArtifactPreparation
import Solidity.Yul.Compilation.ScopedStatements
/-! Lexical scopes over the generic artifact: `scope` runs an entry that puts
the fresh words in front, then the body, then retires exactly the fresh prefix.
`zero` is its first instance. Body depth is explicitly zero: no invented frame
convention or memory view. Source/G24/native/capacity adequacy stays separate. -/
namespace Solidity.Yul.Compilation.ZeroLoopScope
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions
variable {c : Control} {n fresh : Nat} {body : Stmt [] [] c (fresh+n)}

/-- A scope whose source step opens the body on `front locals ++ locals` from
horizon `bound` on, and whose entry code has that run. -/
def scope {stmt : Stmt [] [] c n} (profile : StmtWordP stmt) (inner : Artifact 0 body)
 (front : Vector Scalar.Word n → Vector Scalar.Word fresh) (bound : Nat)
 (source : ∀ horizon, bound ≤ horizon → ∀ locals,
   evalStmt (horizon+1) .nil True.intro stmt profile (sourceLocals locals) =
   (evalStmt horizon .nil True.intro body inner.profile (sourceLocals (front locals ++ locals))).bind
     (fun mid => some ⟨dropValues fresh mid.vars,mid.flow⟩))
 (entry : List Evm.Instr)
 (enter : ∀ (locals : Vector Scalar.Word n) (m : Evm.Machine) (caller : List Evm.Word),
   Evm.run entry {m with stack := locals.toList.map coreWord++caller} =
   .ok {m with stack := (front locals ++ locals).toList.map coreWord++caller} 0) : Option (Artifact 0 stmt) :=
 match selected : WordMachine.selectCode (popPrefix fresh) with
 | none => none
 | some finish =>
  have leave (out : Vector Scalar.Word (fresh+n)) (m : Evm.Machine) (caller : List Evm.Word) :
    Evm.run finish {m with stack := out.toList.map coreWord++caller} =
    .ok {m with stack := (outerLocals out).toList.map coreWord++caller} 0 :=
   WordExecution.run _ finish selected _ _
    (by simpa only [List.append_nil] using popFresh_run out []) m caller
  some (.ofZero profile (entry++(inner.code++finish))
   (by
    intro horizon locals result ran m caller
    have opened := (source _ (Nat.le_max_left bound horizon) locals).symm.trans
      (evalStmt_stable (Nat.le_succ_of_le (Nat.le_max_right bound horizon)) .nil True.intro _ _ _ ran)
    obtain ⟨mid,inside,closed⟩ := Option.bind_eq_some_iff.mp opened
    obtain ⟨out,same,bodyRun⟩ := inner.forward m caller _ _ mid inside
    subst mid
    refine ⟨outerLocals out,(Option.some.inj closed).symm.trans ?_,?_⟩
    · rw [ScopedStatements.locals_outer]
    · rw [Evm.run_append_ok (enter locals m caller),Evm.run_append_ok bodyRun]
      exact leave out m caller)
   (by
    intro locals m final caller skip ran
    rw [Evm.run_append_ok (enter locals m caller)] at ran
    obtain ⟨middle,pending,bodyRun,last⟩ := Artifact.run_split ran
    obtain ⟨horizon,out,inside,done,frame⟩ := inner.reflected _ m middle caller pending bodyRun
    subst done frame
    have parts := Evm.Out.ok.inj ((leave out m caller).symm.trans last)
    refine ⟨max bound horizon+1,outerLocals out,?_,parts.2.symm,parts.1.symm⟩
    rw [source _ (Nat.le_max_left bound horizon) locals,
      evalStmt_stable (Nat.le_max_right bound horizon) .nil True.intro body inner.profile _ inside,
      ScopedStatements.locals_outer]
    rfl))

def entry (fresh : Nat) : Backend.Program :=
 pushPrefix (Vector.replicate fresh (0 : Scalar.Word)).toList

/-- Reuse the original producer context extension; no alternate layout. -/
theorem initial_values (locals : Vector Scalar.Word n) :
 sourceLocals (Vector.replicate fresh (0 : Scalar.Word) ++ locals) =
 extendValues (fun _ : Fin fresh => word 0) (sourceLocals locals) := by
 have zeros : sourceLocals (Vector.replicate fresh (0 : Scalar.Word)) = (fun _ : Fin fresh => word 0) := by
   funext i
   simp only [sourceLocals,Vector.getElem_replicate]
   rfl
 rw [ScopedStatements.locals_append,zeros]

theorem source_step (profile : StmtWordP body) (horizon : Nat) (locals : Vector Scalar.Word n) :
 evalStmt (horizon+1) .nil True.intro (.zero fresh body) profile (sourceLocals locals) =
 (evalStmt horizon .nil True.intro body profile
   (sourceLocals (Vector.replicate fresh (0 : Scalar.Word) ++ locals))).bind
   (fun mid => some ⟨dropValues fresh mid.vars,mid.flow⟩) := by
 rw [initial_values]
 rfl

/-- Body completion closes the original zero binder at one more source
horizon, dropping exactly its fresh prefix. -/
theorem source_zero (profile : StmtWordP body) (horizon : Nat)
 (locals : Vector Scalar.Word n) (out : Vector Scalar.Word (fresh+n))
 (ran : evalStmt horizon .nil True.intro body profile
   (sourceLocals (Vector.replicate fresh (0 : Scalar.Word) ++ locals)) = some ⟨sourceLocals out,.normal⟩) :
 evalStmt (horizon+1) .nil True.intro (.zero fresh body) profile (sourceLocals locals) =
 some ⟨sourceLocals (outerLocals out),.normal⟩ := by
 rw [source_step,ran,ScopedStatements.locals_outer]
 rfl

/-- `zero` from its body's artifact, with selected entry and exit code. -/
def lower (fresh : Nat) {body : Stmt [] [] c (fresh+n)} (inner : Artifact 0 body) :
 Option (Artifact 0 (.zero fresh body)) :=
 match selected : WordMachine.selectCode (entry fresh) with
 | none => none
 | some begin => scope inner.profile inner (fun _ => Vector.replicate fresh 0) 0
   (fun horizon _ => source_step inner.profile horizon) begin
   (fun locals m caller => WordExecution.run _ begin selected _ _
     (by simpa only [Vector.toList_append] using pushPrefix_run (Vector.replicate fresh (0 : Scalar.Word)).toList locals.toList) m caller)

/-- The scope itself never refuses: its entry and exit always select code, so
only the body's own lowering can. -/
theorem lower_total (fresh : Nat) {body : Stmt [] [] c (fresh+n)} (inner : Artifact 0 body) :
 (lower fresh inner).isSome := by
 obtain ⟨_,entering⟩ := Artifact.pushPrefix_selection_total (Vector.replicate fresh (0 : Scalar.Word)).toList
 unfold lower
 split
 next refused => cases refused.symm.trans entering
 next =>
  unfold scope
  split
  next refused => cases refused.symm.trans (Artifact.popPrefix_selected fresh)
  next => rfl

/-- Entry capacity is a SEPARATE actual trace obligation. Scalar or model
execution success alone supplies no such 1024-word bound. -/
theorem entry_capacity (locals : Vector Scalar.Word n) (tail : Stack)
 (bounded : Scalar.stackBound (entry fresh) ((n+tail.length : Nat) : Int) = true) :
 fresh+n+tail.length ≤ 1024 := by
 have executed := pushPrefix_run (Vector.replicate fresh (0 : Scalar.Word)).toList (locals.toList++tail)
 have height := run_capacity executed (by simpa only [List.length_append,Vector.length_toList] using bounded)
 simpa only [List.length_append,Vector.length_toList,Nat.add_assoc] using height

end Solidity.Yul.Compilation.ZeroLoopScope

/-- info: 'Solidity.Yul.Compilation.ZeroLoopScope.entry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ZeroLoopScope.entry

/-- info: 'Solidity.Yul.Compilation.ZeroLoopScope.entry_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ZeroLoopScope.entry_capacity

/-- info: 'Solidity.Yul.Compilation.ZeroLoopScope.initial_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ZeroLoopScope.initial_values

/-- info: 'Solidity.Yul.Compilation.ZeroLoopScope.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ZeroLoopScope.lower

/-- info: 'Solidity.Yul.Compilation.ZeroLoopScope.scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ZeroLoopScope.scope

/-- info: 'Solidity.Yul.Compilation.ZeroLoopScope.source_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ZeroLoopScope.source_zero

/-- info: 'Solidity.Yul.Compilation.ZeroLoopScope.lower_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ZeroLoopScope.lower_total
