import Solidity.Yul.Compilation.ConditionalCompilationControls
import Solidity.Yul.Compilation.InitializedSequenceCompilationControls
import Solidity.Yul.Compilation.LetControlCompilationControls
import Solidity.Yul.Compilation.LetSequenceCompilationControls
import Solidity.Yul.Compilation.LoopControlCompilationControls
import Solidity.Yul.Compilation.OpenExpressionControls
import Solidity.Yul.Compilation.OpenStatements
import Solidity.Yul.Compilation.StructuredSequenceCompilationControls
import Solidity.Yul.Compilation.SwitchCompilationControls
import Solidity.Yul.Compilation.SwitchSequenceControls
import Solidity.Yul.Compilation.ZeroControlCompilationControls
import Solidity.Yul.Compilation.ZeroScopeCompilationControls
import Solidity.Yul.Compilation.ZeroSequenceCompilationControls
/-! What the constructors of the generic Artifact refuse. Recursion fuel, an
unsupported form, or a local beyond the reachable DUP range yields `none`; the
source runs below show that a refusal does not mean the source cannot complete.
Kernel evidence about these compilers only, not a completeness claim. -/
namespace Solidity.Yul.Compilation.ArtifactRefusalControls
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions
open SourceLoop.Controls (root dirty)

def skipSource : Stmt [] [] ⟨false,false⟩ 0 := .skip
def letSource : Stmt [] [] ⟨false,false⟩ 0 := .let_ 1 (.literal 0) .skip

/-! ### Recursion fuel and unsupported forms -/
#guard (LetControlCompilation.lower 3 letSource).isSome
#guard (LetScopeCompilation.lower 3 letSource).isSome
#guard (LoopControlCompilation.lower 1 skipSource 2).isSome
#guard (LetControlCompilation.lower 0 letSource).isNone
#guard (LetControlCompilation.lower 1 skipSource).isNone
#guard (LoopControlCompilation.lower 0 skipSource 2).isNone
#guard (LetControlCompilation.lower 0 LetControlCompilation.Controls.source).isNone
#guard (LetScopeCompilation.lower 0 LetScopeCompilation.Controls.source).isNone
#guard (LetBranchCompilation.lower 0 LetBranchCompilation.Controls.source).isNone
#guard (LetSequenceCompilation.lower 0 LetSequenceCompilation.Controls.source).isNone
#guard (InitializedSequenceCompilation.Controls.lower (n := 1) 0 6
 (.literal dirty.toFin) InitializedSequenceCompilation.Controls.copiedBody).isNone
#guard (InitializedSequenceCompilation.Controls.lower (n := 1) 2 0
 (.literal dirty.toFin) InitializedSequenceCompilation.Controls.copiedBody).isNone
#guard (MultiSwitchCompilation.lower 0 MultiSwitchCompilation.Controls.source).isNone
#guard (SequenceCompilation.lower 0 SequenceCompilation.Controls.source).isNone
#guard (SequenceCompilation.lower 1 SequenceCompilation.Controls.source).isNone
#guard (SwitchCompilation.lower 10 SwitchCompilation.Controls.multipleSource).isNone
#guard (SwitchCompilation.lower 10 SwitchCompilation.Controls.emptySource).isNone
#guard (SwitchSequence.Controls.lower 0 12 MultiSwitchCompilation.Controls.source SwitchSequence.Controls.second).isNone
#guard (SwitchSequence.Controls.lower 12 0 MultiSwitchCompilation.Controls.source SwitchSequence.Controls.second).isNone
#guard (ZeroControlCompilation.lower 0 ZeroControlCompilation.Controls.source).isNone
#guard (ZeroScopeCompilation.lower 0 ZeroScopeCompletion.Controls.retiringSource).isNone
#guard (ZeroScopeCompilation.lower 10 ZeroScopeCompilation.Controls.nestedSource).isNone
#guard (ZeroSequenceCompilation.Controls.lower (n := 1) 1 0 ZeroSequenceCompilation.Controls.body).isNone

/-! ### Locals beyond the reachable range -/
def ifSource : Stmt [] [] ⟨false,false⟩ 17 := .if_ (.local 16) .skip
def switchSource : Stmt [] [] ⟨false,false⟩ 17 := .switch (.local 16) (.cons 0 .skip .nil) .skip
def emptySwitchSource : Stmt [] [] root 17 := .switch (.local 16) .nil .skip

#guard (LetBranchCompilation.lower 2 LetBranchCompilation.Controls.lastSource).isSome
#guard (LetBranchCompilation.lower 2 LetBranchCompilation.Controls.beyondSource).isNone
#guard (LetControlCompilation.lower 3 LetBranchCompilation.Controls.beyondSource).isNone
#guard (LetScopeCompilation.lower 2 LetScopeCompilation.Controls.beyondSource).isNone
#guard (LetSequenceCompilation.lower 2 LetScopeCompilation.Controls.beyondSource).isNone
#guard (ZeroControlCompilation.lower 9 ZeroControlCompilation.Controls.beyondSource).isNone
#guard (LoopControlCompilation.lower 10 LoopControlCompilation.Controls.source 0).isSome
#guard (LoopControlCompilation.lower 10 LoopControlCompilation.Controls.source 15).isNone
#guard (StructuredSequenceCompilation.lower 0 ifSource).isNone
#guard (StructuredSequenceCompilation.lower 3 ifSource).isNone
#guard (SwitchCompilation.lower 0 switchSource).isNone
#guard (SwitchCompilation.lower 1 switchSource).isNone
#guard (MultiSwitchCompilation.lower 2 emptySwitchSource).isNone

/-- The refused sources complete on zero locals. -/
theorem refused_sources_complete :
 (∃ out, evalStmt 2 .nil True.intro LetBranchCompilation.Controls.beyondSource (by repeat constructor)
   (sourceLocals (Vector.replicate 17 0)) = some out) ∧
 (∃ out, evalStmt 3 .nil True.intro LetScopeCompilation.Controls.beyondSource (by repeat constructor)
   (sourceLocals (Vector.replicate 17 0)) = some out) ∧
 evalStmt 2 .nil True.intro ifSource (by repeat constructor) (sourceLocals (Vector.replicate 17 0)) =
   some ⟨sourceLocals (Vector.replicate 17 0),.normal⟩ ∧
 evalStmt 3 .nil True.intro switchSource (by repeat constructor) (sourceLocals (Vector.replicate 17 0)) =
   some ⟨sourceLocals (Vector.replicate 17 0),.normal⟩ ∧
 evalStmt 2 .nil True.intro emptySwitchSource (by repeat constructor) (sourceLocals (Vector.replicate 17 0)) =
   some ⟨sourceLocals (Vector.replicate 17 0),.normal⟩ :=
 ⟨⟨_,rfl⟩,⟨_,rfl⟩,rfl,rfl,rfl⟩

/-! ### Statement and expression producers -/
def sum : Expr [] [] 1 1 := .builtin (.pure .add) (Fin.cases (.local 0) (fun _ => .literal 3))
def assignSource : Stmt [] [] root 1 := .assign (fun _ : Fin 1 => .local 0) sum
def assigned := (ProducerStatements.compile 3 assignSource).get (by rfl)
def summed := (ProducerExpressions.compile 2 sum).get (by rfl)

#guard assigned.update #v[7] = #v[10]
#guard summed.value #v[7] = 10
#guard (assigned.lowered.code 2).isSome
#guard (assigned.lowered.code 16).isNone
#guard (summed.lowered.code 2).isSome
#guard (summed.lowered.code 16).isNone
#guard (ProducerStatements.compile 0 assignSource).isNone
#guard (ProducerExpressions.compile 0 sum).isNone

open OpenExpressions.Controls (types flag)
def openSource : Stmt [] types root 1 := .assign (fun _ : Fin 1 => .external flag.writeRef) (.local 0)
def openPolicy : Policy.StmtP .A openSource := by apply (Policy.stmt_iff .A _).mp; rfl
def opened := (OpenStatements.compile 2 openSource openPolicy).get (by rfl)

#guard (opened.packed.lowered.code 0).isSome
#guard (opened.packed.lowered.code 16).isNone
#guard (OpenStatements.compile 0 openSource openPolicy).isNone

end Solidity.Yul.Compilation.ArtifactRefusalControls

/-- info: 'Solidity.Yul.Compilation.ArtifactRefusalControls.refused_sources_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.ArtifactRefusalControls.refused_sources_complete
