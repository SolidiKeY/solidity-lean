import Solidity.Yul.Compilation.LoopControlCompilation
import Solidity.Yul.Compilation.ZeroLoopScope
/-! The single-word `let` constructor of the generic artifact. Original
syntax/profiles/contexts and scalar/model execution are reused; this is not a
new source representation, calling convention or admission rule. -/
namespace Solidity.Yul.Compilation.LetScopeCompilation
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions
variable {c : Control} {n fuel : Nat} {rhs : Expr [] [] n 1} {body : Stmt [] [] c (1+n)}

/-- A real single-result expression value extends the original source frame
in exactly the same top-first order as the target result push. -/
theorem initial_values (value : Scalar.Word) (locals : Vector Scalar.Word n) :
 extendValues (fun _ : Fin 1 => value.toFin) (sourceLocals locals) = sourceLocals (#v[value] ++ locals) := by
 have one : (fun _ : Fin 1 => value.toFin) = sourceLocals #v[value] := by
   funext i
   have equal : i = 0 := by omega
   subst i
   rfl
 rw [one,ScopedStatements.locals_append]

theorem source_step (initializer : ProducerExpressions.Compiled fuel rhs) (profile : StmtWordP body)
 (horizon : Nat) (bound : fuel ≤ horizon) (locals : Vector Scalar.Word n) :
 evalStmt (horizon+1) .nil True.intro (.let_ 1 rhs body) ⟨initializer.profile,profile⟩ (sourceLocals locals) =
 (evalStmt horizon .nil True.intro body profile (sourceLocals (#v[initializer.value locals] ++ locals))).bind
   (fun mid => some (⟨dropValues 1 mid.vars,mid.flow⟩ : Outcome c n)) := by
 change (evalExpr horizon .nil True.intro rhs initializer.profile (sourceLocals locals)).bind _ = _
 rw [evalExpr_stable bound .nil True.intro rhs initializer.profile (sourceLocals locals) (initializer.source locals),
   ←initial_values]
 rfl

theorem source_let (initializer : ProducerExpressions.Compiled fuel rhs)
 (profile : StmtWordP body) (horizon : Nat)
 (locals : Vector Scalar.Word n) (out : Vector Scalar.Word (1+n))
 (ran : evalStmt horizon .nil True.intro body profile
   (sourceLocals (#v[initializer.value locals] ++ locals)) = some ⟨sourceLocals out,.normal⟩) :
 evalStmt (max fuel horizon+1) .nil True.intro (.let_ 1 rhs body)
   (⟨initializer.profile,profile⟩ : StmtWordP (.let_ 1 rhs body)) (sourceLocals locals) =
 some ⟨sourceLocals (outerLocals out),.normal⟩ := by
 rw [source_step initializer profile _ (Nat.le_max_left _ _),
   evalStmt_stable (Nat.le_max_right _ _) .nil True.intro body profile _ ran,ScopedStatements.locals_outer]
 rfl

/-- `let` from its compiled initializer, the initializer's code and the body's artifact. -/
def artifact (initializer : ProducerExpressions.Compiled fuel rhs)
 (operand : Artifact.Operand initializer.lowered 0) (inner : Artifact 0 body) : Option (Artifact 0 (.let_ 1 rhs body)) :=
 ZeroLoopScope.scope ⟨initializer.profile,inner.profile⟩ inner (fun locals => #v[initializer.value locals]) fuel
   (source_step initializer inner.profile) operand.code
   (fun locals m caller => by
     simpa only [Vector.toList_append,Vector.toList_singleton,Vector.toList_empty,List.nil_append,List.singleton_append,
       List.map_cons,List.cons_append] using operand.run locals #v[] m caller)

/-- Compile the initializer and take the lowered body. -/
def scope (fuel : Nat) (rhs : Expr [] [] n 1) (inner : Option (Artifact 0 body)) : Option (Artifact 0 (.let_ 1 rhs body)) := do
 let initializer ← PureExpressions.compile fuel rhs
 let operand ← Artifact.Operand.select initializer.lowered 0
 artifact initializer operand (← inner)

/-- Only an original single-word `let` around a structured body is accepted. -/
def lower {c : Control} {n : Nat} (fuel : Nat) (stmt : Stmt [] [] c n) : Option (Artifact 0 stmt) :=
 Artifact.Forms.visit {
  letOne := fun rhs body => scope fuel rhs (LoopControlCompilation.lower fuel body 0) } stmt

end Solidity.Yul.Compilation.LetScopeCompilation

/-- info: 'Solidity.Yul.Compilation.LetScopeCompilation.initial_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.LetScopeCompilation.initial_values

/-- info: 'Solidity.Yul.Compilation.LetScopeCompilation.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.LetScopeCompilation.lower

/-- info: 'Solidity.Yul.Compilation.LetScopeCompilation.source_let' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.LetScopeCompilation.source_let

/-- info: 'Solidity.Yul.Compilation.LetScopeCompilation.artifact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.LetScopeCompilation.artifact
