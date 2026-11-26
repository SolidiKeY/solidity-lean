import Solidity.Yul.Compilation.AcceptedEmission
import Solidity.Yul.Compilation.ArtifactPreparation
import Solidity.Yul.Compilation.WordExecution

/-! Totality and exact artifact production for the frozen accepted language. -/
namespace Solidity.Yul.Compilation.AcceptedArtifact
open Solidity.Goals.YulArtifact
open Backend Scalar

/-- A successful emitted and selected producer result already supplies both
artifact directions, without a new source or machine assumption. -/
def ofCompiled {c : Control} {n fuel : Nat} {stmt : Stmt [] [] c n}
    (compiled : ProducerStatements.Compiled fuel stmt) (depth : Nat)
    (p : Backend.Program) (code : List Evm.Instr)
    (emitted : compiled.lowered.code depth = some p)
    (selected : WordMachine.selectCode p = some code) : Artifact depth stmt :=
  Artifact.ofTotalRun compiled.profile code fuel compiled.update compiled.source
    (WordExecution.loweredStmt_machine compiled.lowered depth p code emitted selected)

/-- A common upper bound lets both recursive operands use the same fuel. -/
theorem expression_total {n : Nat} {expr : Expr [] [] n 1}
    (accepted : AcceptedExpr expr) :
    ∃ bound, ∀ fuel, bound ≤ fuel → (ProducerExpressions.compile fuel expr).isSome := by
  induction accepted with
  | literal w =>
    refine ⟨1, ?_⟩
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  | «local» i =>
    refine ⟨1, ?_⟩
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  | binary selected left right ihl ihr =>
    obtain ⟨a, ha⟩ := ihl
    obtain ⟨b, hb⟩ := ihr
    refine ⟨max a b + 1, ?_⟩
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (ha fuel (by omega))
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hb fuel (by omega))
      rcases selected with rfl | rfl | rfl <;>
        simp only [ProducerExpressions.compile, ProducerExpressions.visitBinary, hl, hr] <;> rfl

theorem statement_total {c : Control} {n : Nat} {stmt : Stmt [] [] c n}
    (accepted : Accepted stmt) :
    ∃ bound, ∀ fuel, bound ≤ fuel → (ProducerStatements.compile fuel stmt).isSome := by
  induction accepted with
  | skip =>
    refine ⟨1, ?_⟩
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  | seq first second ihl ihr =>
    obtain ⟨a, ha⟩ := ihl
    obtain ⟨b, hb⟩ := ihr
    refine ⟨max a b + 1, ?_⟩
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (ha fuel (by omega))
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hb fuel (by omega))
      change ((ProducerStatements.compile fuel _).bind (fun l =>
        (ProducerStatements.compile fuel _).bind (fun r => some (ProducerStatements.seq l r)))).isSome
      simp only [hl, hr, Option.bind_some, Option.isSome_some]
  | assign targets value =>
    obtain ⟨bound, hb⟩ := expression_total value
    refine ⟨bound + 1, ?_⟩
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      change ((ProducerExpressions.compile fuel _).map (ProducerStatements.assignTargets targets)).isSome
      simpa only [Option.isSome_map] using hb fuel (by omega)

end Solidity.Yul.Compilation.AcceptedArtifact

namespace Solidity.Yul

/-- Every accepted producer program has exactly its selected code as an artifact. -/
theorem accepted_compiles_with_artifact : Solidity.Goals.yulAcceptedCompilesWithArtifact := by
  intro c n stmt accepted
  obtain ⟨bound, total⟩ := Compilation.AcceptedArtifact.statement_total accepted
  refine ⟨⟨bound, total bound (Nat.le_refl _)⟩, ?_⟩
  intro fuel compiled visited depth fits
  obtain ⟨p, code, emitted, selected⟩ :=
    Compilation.AcceptedArtifact.statement_emission accepted fuel compiled visited depth fits
  exact ⟨p, code, emitted, selected,
    Compilation.AcceptedArtifact.ofCompiled compiled depth p code emitted selected, rfl⟩

/-- info: 'Solidity.Yul.accepted_compiles_with_artifact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accepted_compiles_with_artifact
end Solidity.Yul
