import Solidity.Yul.Compilation.CaseCompilation
import Solidity.Yul.Compilation.ScopedControlCompilation
/-! The `switch` constructor of the generic artifact over a finite case
dispatch. The selector is computed once; case fuel and default runtime horizon
remain distinct. This supplies no new source/checker admission or G24 closure. -/
namespace Solidity.Yul.Compilation.MultiSwitchCompilation
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions
open CaseCompilation (Chosen Dispatch)

variable {c : Control} {n fc : Nat} {test : Expr [] [] n 1} {arms : Cases [] [] c n} {fallback : Stmt [] [] c n}

/-- Compose the real original selector/case/default source computations. -/
theorem source_chosen (condition : ProducerExpressions.Compiled fc test) (hc : CasesWordP arms) (hf : StmtWordP fallback)
 (horizon : Nat) (locals : Vector Scalar.Word n) (chosen : Option (Outcome c n)) (result : Outcome c n)
 (bound : fc ≤ horizon)
 (selected : evalCases horizon .nil True.intro arms hc (condition.value locals).toFin (sourceLocals locals) = some chosen)
 (continued : (match chosen with
   | some result => some result
   | none => evalStmt horizon .nil True.intro fallback hf (sourceLocals locals)) = some result) :
 evalStmt (horizon+1) .nil True.intro (.switch test arms fallback) ⟨condition.profile,hc,hf⟩ (sourceLocals locals) = some result := by
 have tested := evalExpr_stable bound .nil True.intro test condition.profile (sourceLocals locals) (condition.source locals)
 change Option.bind (evalExpr horizon .nil True.intro test condition.profile (sourceLocals locals)) _ = _
 rw [tested]
 change Option.bind (evalCases horizon .nil True.intro arms hc (condition.value locals).toFin (sourceLocals locals)) _ = _
 rw [selected]
 cases chosen <;> exact continued

/-- `switch` from its compiled selector, the selector's code and a dispatch. -/
def artifact (condition : ProducerExpressions.Compiled fc test) (selector : Artifact.Operand condition.lowered 0)
 {hf : StmtWordP fallback} (dispatch : Dispatch arms fallback hf) : Artifact 0 (.switch test arms fallback) :=
 have entered (locals : Vector Scalar.Word n) (m : Evm.Machine) (caller : List Evm.Word) :
   Evm.run (selector.code++dispatch.code) {m with stack := locals.toList.map coreWord++caller} =
   Evm.run dispatch.code {m with stack := coreWord (condition.value locals)::(locals.toList.map coreWord++caller)} :=
  Evm.run_append_ok (selector.run locals #v[] m caller)
 .ofZero ⟨condition.profile,dispatch.profile,hf⟩ (selector.code++dispatch.code)
  (by
   intro horizon locals result ran m caller
   cases horizon with
   | zero => cases ran
   | succ horizon =>
     change Option.bind (evalExpr horizon .nil True.intro test condition.profile (sourceLocals locals)) _ = some result at ran
     obtain ⟨values,tested,remaining⟩ := Option.bind_eq_some_iff.mp ran
     cases evalExpr_completed_unique .nil True.intro test condition.profile (sourceLocals locals) tested (condition.source locals)
     rw [entered]
     exact dispatch.forward horizon horizon _ locals result (Option.bind_eq_some_iff.mp remaining) m caller)
  (by
   intro locals m final caller skip ran
   rw [entered] at ran
   obtain ⟨hc,hd,out,⟨chosen,searched,continued⟩,done,frame⟩ := dispatch.backward _ locals m final caller skip ran
   let H := max fc (max hc hd)
   refine ⟨H+1,out,source_chosen condition dispatch.profile hf H locals chosen _ (by dsimp only [H]; omega)
     (CompletionControls.completed_horizon (fun fuel => evalCases fuel .nil True.intro arms dispatch.profile
         (condition.value locals).toFin (sourceLocals locals))
       (fun fuel extra => evalCases_refines_add fuel extra .nil True.intro arms dispatch.profile
         (condition.value locals).toFin (sourceLocals locals))
       (show hc ≤ H by dsimp only [H]; omega) searched) ?_,done,frame⟩
   cases chosen with
   | some actual => exact continued
   | none => exact evalStmt_stable (show hd ≤ H by dsimp only [H]; omega) .nil True.intro fallback hf _ continued)

/-- Compile the selector and take the lowered default and its dispatch. -/
def dispatch (fuel : Nat) (test : Expr [] [] n 1) (default : Option (Artifact 0 fallback))
 (cases : ∀ default : Artifact 0 fallback, Option (Dispatch arms fallback default.profile)) :
 Option (Artifact 0 (.switch test arms fallback)) := do
 let condition ← PureExpressions.compile fuel test
 let selector ← Artifact.Operand.select condition.lowered 0
 return artifact condition selector (← cases (← default))

/-- Every case arm costs one unit of compiler fuel. -/
def cases (fuel : Nat) (arms : Cases [] [] c n) (default : Artifact 0 fallback) : Option (Dispatch arms fallback default.profile) :=
 match fuel with
 | 0 => Dispatch.visit arms (some (.nil default)) (fun _ _ _ => none)
 | fuel+1 => Dispatch.visit arms (some (.nil default)) fun label body rest =>
   Dispatch.push label (ScopedControlCompilation.lower fuel body) (cases fuel rest default)
termination_by structural fuel

/-- Only an original `switch` with scoped-control arms and default is accepted. -/
def lower {c : Control} {n : Nat} (fuel : Nat) (stmt : Stmt [] [] c n) : Option (Artifact 0 stmt) :=
 Artifact.Forms.visit {
  switch := fun test arms fallback =>
   dispatch fuel test (ScopedControlCompilation.lower fuel fallback) (cases fuel arms) } stmt

end Solidity.Yul.Compilation.MultiSwitchCompilation

/-- info: 'Solidity.Yul.Compilation.MultiSwitchCompilation.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.MultiSwitchCompilation.lower

/-- info: 'Solidity.Yul.Compilation.MultiSwitchCompilation.source_chosen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.MultiSwitchCompilation.source_chosen

/-- info: 'Solidity.Yul.Compilation.MultiSwitchCompilation.artifact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.MultiSwitchCompilation.artifact
