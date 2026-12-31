import Solidity.Yul.Compilation.LetScopeCompilation
import Solidity.Yul.Compilation.ZeroLoopScopeControls
/-! Actual let visitor combines a dirty computed initializer, a read of the
new local into an outer local, structured loop work and exact caller framing.
All witnesses are kernel source/model proofs, not solc/native adequacy. -/
namespace Solidity.Yul.Compilation.LetScopeCompilation.Controls
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions
open SourceLoop.Controls (root dirty)

def rhs : Expr [] [] 1 1 := .builtin (.pure .add) (Fin.cases (.local 0) (fun _ => .literal dirty.toFin))
def initializer := (PureExpressions.compile 10 rhs).get (by rfl)
def copy : Solidity.Yul.Stmt [] [] root 2 := .assign (fun _ : Fin 1 => .local 1) (.local 0)
def copyCompiled := (PureStatements.compile 2 copy).get (by rfl)
def body : Solidity.Yul.Stmt [] [] root 2 := .seq copy ZeroLoopScope.Controls.mutatingBody
def bodyArtifact := (LoopControlCompilation.lower 10 body 0).get (by rfl)
def source : Solidity.Yul.Stmt [] [] root 1 := .let_ 1 rhs body
def artifact := (lower 10 source).get (by rfl)

theorem initial (b : Scalar.Word) : initializer.value #v[b] = b+dirty := by rfl

theorem body_source (a b : Scalar.Word) :
 evalStmt 14 .nil True.intro body bodyArtifact.profile (sourceLocals #v[a,b]) =
 some ⟨sourceLocals #v[0,(~~~(~~~a+3)+3)+3],.normal⟩ := by
 have first := CompletionControls.completed_horizon
   (fun fuel => evalStmt fuel .nil True.intro copy copyCompiled.profile (sourceLocals #v[a,b]))
   (fun fuel extra => evalStmt_refines_add fuel extra .nil True.intro copy copyCompiled.profile
     (sourceLocals #v[a,b]))
   (show 2 ≤ 13 by omega) (copyCompiled.source #v[a,b])
 exact Artifact.sequence_source copy ZeroLoopScope.Controls.mutatingBody copyCompiled.profile
   ZeroLoopScope.Controls.mutatingArtifact.profile 13 (sourceLocals #v[a,b])
   (sourceLocals #v[a,a]) (sourceLocals #v[0,(~~~(~~~a+3)+3)+3]) first
   (ZeroLoopScope.Controls.mutating_body_source a a)

theorem source_done (b : Scalar.Word) :
 evalStmt 15 .nil True.intro source artifact.profile (sourceLocals #v[b]) =
 some ⟨sourceLocals #v[(~~~(~~~(b+dirty)+3)+3)+3],.normal⟩ :=
 source_let initializer bodyArtifact.profile 14 #v[b] #v[0,(~~~(~~~(b+dirty)+3)+3)+3] (body_source (b+dirty) b)

theorem target_done (b : Scalar.Word) (m : Evm.Machine) (caller : List Evm.Word) :
 Evm.run artifact.code {m with stack := coreWord b::caller} =
 .ok {m with stack := coreWord ((~~~(~~~(b+dirty)+3)+3)+3)::caller} 0 :=
 artifact.normal 15 #v[b] #v[(~~~(~~~(b+dirty)+3)+3)+3] (source_done b) m caller

-- The initial local really keeps the dirty high bits before the loop body.
#guard initializer.value #v[0] = dirty
#guard initializer.value #v[0] ≠ BitVec.ofNat 256 257
#guard (~~~(~~~dirty+3)+3)+3 ≠ 0
#guard (lower 0 source).isNone
#guard (ProducerExpressions.compile 0 rhs).isNone
#guard (ProducerStatements.compile 0 copy).isNone
#guard (evalStmt 0 .nil True.intro source artifact.profile (sourceLocals #v[dirty])).isNone
#guard (lower 10 (Solidity.Yul.Stmt.zero (c := root) (n := 1) 1 body)).isNone
-- Actual DUP accessibility: last accepted local15, local16 refuses even
-- though both source variables are intrinsically in range.
def lastSource : Solidity.Yul.Stmt [] [] root 16 := .let_ 1 (.local 15) .skip
def beyondSource : Solidity.Yul.Stmt [] [] root 17 := .let_ 1 (.local 16) .skip
#guard (lower 2 lastSource).isSome
#guard (lower 2 beyondSource).isNone
example : ∃ out, evalStmt 3 .nil True.intro beyondSource (by repeat constructor) (sourceLocals (Vector.replicate 17 0)) = some out := ⟨_,rfl⟩

-- The statement and expression producers at two newer words, and their refusal of local 0 beyond DUP range.
def sum : Expr [] [] 1 1 := .builtin (.pure .add) (Fin.cases (.local 0) (fun _ => .literal 3))
def increment : Solidity.Yul.Stmt [] [] root 1 := .assign (fun _ : Fin 1 => .local 0) sum
def summed := (ProducerExpressions.compile 2 sum).get (by rfl)
def incremented := (ProducerStatements.compile 3 increment).get (by rfl)
example (a b : Scalar.Word) (m : Evm.Machine) (caller : List Evm.Word) :
 Evm.run ((WordMachine.selectCode ((incremented.lowered.code 2).get (by rfl))).get (by rfl))
  {m with stack := ([a,b,7] : List Scalar.Word).map coreWord++caller} =
 .ok {m with stack := ([a,b,10] : List Scalar.Word).map coreWord++caller} 0 :=
 WordExecution.loweredStmt_machine incremented.lowered 2 _ _ rfl rfl #v[7] #v[a,b] m caller
example (a b : Scalar.Word) (m : Evm.Machine) (caller : List Evm.Word) :
 Evm.run ((WordMachine.selectCode ((summed.lowered.code 2).get (by rfl))).get (by rfl))
  {m with stack := ([a,b,7] : List Scalar.Word).map coreWord++caller} =
 .ok {m with stack := ([10,a,b,7] : List Scalar.Word).map coreWord++caller} 0 :=
 WordExecution.loweredExpr_machine summed.lowered 2 _ _ rfl rfl #v[7] #v[a,b] m caller
#guard (incremented.lowered.code 16).isNone && (summed.lowered.code 16).isNone
#guard (ProducerStatements.compile 0 increment).isNone && (ProducerExpressions.compile 0 sum).isNone
#guard Scalar.run (popPrefix 1) [] = none
#guard Scalar.stackBound [Backend.Instr.op (.DUP 0)] (1024 : Int) = false

/-- info: 'Solidity.Yul.Compilation.LetScopeCompilation.Controls.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms initial
/-- info: 'Solidity.Yul.Compilation.LetScopeCompilation.Controls.body_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms body_source
/-- info: 'Solidity.Yul.Compilation.LetScopeCompilation.Controls.source_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms source_done
/-- info: 'Solidity.Yul.Compilation.LetScopeCompilation.Controls.target_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms target_done
end Solidity.Yul.Compilation.LetScopeCompilation.Controls
