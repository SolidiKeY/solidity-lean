import Solidity.Yul.Compilation.MultiSwitchCompilation
/-! The one-case/default restriction of the original switch, with both arms at
the visitor's own fuel. This is normal-source/model transport, not
admission/native/G24 closure. -/
namespace Solidity.Yul.Compilation.SwitchCompilation
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions
open CaseCompilation (Dispatch)

/-- Exactly one case and a default are accepted; multiple/zero cases refuse
locally without altering the static checker. -/
def lower {c : Control} {n : Nat} (fuel : Nat) (stmt : Stmt [] [] c n) : Option (Artifact 0 stmt) :=
 Artifact.Forms.visit {
  switch := fun test arms fallback =>
   MultiSwitchCompilation.dispatch fuel test (ScopedControlCompilation.lower fuel fallback) fun default =>
    Dispatch.visit arms none fun label body rest => Dispatch.push label (ScopedControlCompilation.lower fuel body)
     (Dispatch.visit rest (some (.nil default)) fun _ _ _ => none) } stmt

/-- Original case selection transports a genuine matching-arm completion;
no default-arm run is required. -/
theorem source_match {c : Control} {n fc : Nat} {test : Expr [] [] n 1}
 {arm fallback : Stmt [] [] c n} (condition : ProducerExpressions.Compiled fc test)
 (label : Solidity.Yul.Word) (ha : StmtWordP arm) (hf : StmtWordP fallback)
 (horizon : Nat) (locals out : Vector Scalar.Word n) (bound : fc ≤ horizon+1)
 (equal : (condition.value locals).toFin = label)
 (ran : evalStmt horizon .nil True.intro arm ha (sourceLocals locals) = some ⟨sourceLocals out,.normal⟩) :
 evalStmt (horizon+2) .nil True.intro (.switch test (.cons label arm .nil) fallback)
   ⟨condition.profile,⟨ha,True.intro⟩,hf⟩ (sourceLocals locals) = some ⟨sourceLocals out,.normal⟩ := by
 have tested : evalExpr (horizon+1) .nil True.intro test condition.profile (sourceLocals locals) =
   some (fun _ => (condition.value locals).toFin) := CompletionControls.completed_horizon
   (fun fuel => evalExpr fuel .nil True.intro test condition.profile (sourceLocals locals))
   (fun fuel extra => evalExpr_refines_add fuel extra .nil True.intro test condition.profile (sourceLocals locals))
   bound (condition.source locals)
 change Option.bind (evalExpr (horizon+1) .nil True.intro test condition.profile (sourceLocals locals)) _ = _
 rw [tested]
 change Option.bind (if (condition.value locals).toFin = label then
   (evalStmt horizon .nil True.intro arm ha (sourceLocals locals)).map some
   else evalCases horizon .nil True.intro .nil True.intro (condition.value locals).toFin (sourceLocals locals)) _ = _
 rw [if_pos equal,ran]
 rfl

/-- Original default selection consumes the actual empty case tail. The
untaken matching arm need not complete at this source horizon. -/
theorem source_default {c : Control} {n fc : Nat} {test : Expr [] [] n 1}
 {arm fallback : Stmt [] [] c n} (condition : ProducerExpressions.Compiled fc test)
 (label : Solidity.Yul.Word) (ha : StmtWordP arm) (hf : StmtWordP fallback)
 (horizon : Nat) (locals out : Vector Scalar.Word n) (bound : fc ≤ horizon+2)
 (different : (condition.value locals).toFin ≠ label)
 (ran : evalStmt (horizon+2) .nil True.intro fallback hf (sourceLocals locals) = some ⟨sourceLocals out,.normal⟩) :
 evalStmt (horizon+3) .nil True.intro (.switch test (.cons label arm .nil) fallback)
   ⟨condition.profile,⟨ha,True.intro⟩,hf⟩ (sourceLocals locals) = some ⟨sourceLocals out,.normal⟩ := by
 have tested : evalExpr (horizon+2) .nil True.intro test condition.profile (sourceLocals locals) =
   some (fun _ => (condition.value locals).toFin) := CompletionControls.completed_horizon
   (fun fuel => evalExpr fuel .nil True.intro test condition.profile (sourceLocals locals))
   (fun fuel extra => evalExpr_refines_add fuel extra .nil True.intro test condition.profile (sourceLocals locals))
   bound (condition.source locals)
 change Option.bind (evalExpr (horizon+2) .nil True.intro test condition.profile (sourceLocals locals)) _ = _
 rw [tested]
 change Option.bind (if (condition.value locals).toFin = label then
   (evalStmt (horizon+1) .nil True.intro arm ha (sourceLocals locals)).map some
   else some none) _ = _
 rw [if_neg different]
 exact ran

end Solidity.Yul.Compilation.SwitchCompilation

/-- info: 'Solidity.Yul.Compilation.SwitchCompilation.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.SwitchCompilation.lower

/-- info: 'Solidity.Yul.Compilation.SwitchCompilation.source_default' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.SwitchCompilation.source_default

/-- info: 'Solidity.Yul.Compilation.SwitchCompilation.source_match' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.SwitchCompilation.source_match
