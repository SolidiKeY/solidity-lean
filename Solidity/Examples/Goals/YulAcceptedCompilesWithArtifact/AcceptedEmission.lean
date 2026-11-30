import Solidity.Goals.YulAcceptedCompilesWithArtifact
import Solidity.Yul.Compilation.ArtifactPreparation

/-! Syntactic reach suffices for emission and selection of accepted programs. -/
namespace Solidity.Yul.Compilation.AcceptedArtifact
open Solidity.Goals.YulArtifact
open Backend Scalar ProducerExpressions

private theorem binary_emission {fuel n : Nat} {args : Fin 2 → Expr [] [] n 1}
    {op : Pure 2} (bridge : BinaryBridge op) (instr : Evm.Instr)
    (selected : WordMachine.selectInstr (.op bridge.selection.opcode) = some instr)
    (leftLaws : ∀ (child : Compiled fuel (args 0)), compile fuel (args 0) = some child →
      ∀ depth, ExprFits depth (args 0) → ∃ p code,
        child.lowered.code depth = some p ∧ WordMachine.selectCode p = some code)
    (rightLaws : ∀ (child : Compiled fuel (args 1)), compile fuel (args 1) = some child →
      ∀ depth, ExprFits depth (args 1) → ∃ p code,
        child.lowered.code depth = some p ∧ WordMachine.selectCode p = some code)
    (compiled : Compiled (fuel+1) (.builtin (.pure op) args))
    (visited : visitBinary bridge (fun i => compile fuel (args i)) = some compiled)
    (depth : Nat) (fits : ExprFits depth (.builtin (.pure op) args)) :
    ∃ p code, compiled.lowered.code depth = some p ∧ WordMachine.selectCode p = some code := by
  cases hl : compile fuel (args 0) with
  | none => simp [visitBinary, hl] at visited
  | some left =>
    cases hr : compile fuel (args 1) with
    | none => simp [visitBinary, hl, hr] at visited
    | some right =>
      simp only [visitBinary, hl, hr] at visited
      have same : ProducerExpressions.binary bridge left right = compiled := Option.some.inj visited
      subst compiled
      cases fits with
      | builtin rightFits leftFits =>
        obtain ⟨lp, lc, le, ls⟩ := leftLaws left hl (1 + depth) leftFits
        obtain ⟨rp, rc, re, rs⟩ := rightLaws right hr depth rightFits
        refine ⟨rp ++ lp ++ [.op bridge.selection.opcode], rc ++ lc ++ [instr], ?_, ?_⟩
        · change ((right.lowered.code depth).bind (fun rb =>
            (left.lowered.code (1 + depth)).map (fun la => rb ++ la ++ _))) = _
          simp only [re, le, Option.bind_some, Option.map_some]
        · apply Artifact.selectCode_append (Artifact.selectCode_append rs ls)
          simp only [WordMachine.selectCode, selected, Option.bind_some, Option.map_some]

theorem expression_emission {n : Nat} {expr : Expr [] [] n 1}
    (accepted : AcceptedExpr expr) : ∀ fuel (compiled : Compiled fuel expr),
    compile fuel expr = some compiled → ∀ depth, ExprFits depth expr →
    ∃ p code, compiled.lowered.code depth = some p ∧ WordMachine.selectCode p = some code := by
  induction accepted with
  | literal w =>
    intro fuel compiled visited depth fits
    cases fuel with
    | zero => cases visited
    | succ fuel =>
      have same : literal fuel w = compiled := Option.some.inj visited
      subst compiled
      refine ⟨[pushWord (BitVec.ofFin w)], [.push (MachineAdapter.coreWord (BitVec.ofFin w))], rfl, ?_⟩
      simp only [WordMachine.selectCode, WordMachine.select_pushWord, Option.bind_some, Option.map_some]
  | «local» i =>
    intro fuel compiled visited depth fits
    cases fuel with
    | zero => cases visited
    | succ fuel =>
      have same : localExpr fuel i = compiled := Option.some.inj visited
      subst compiled
      cases fits with
      | «local» _ reach =>
        refine ⟨[readSlot ⟨depth + i.val, reach⟩], [.dup (depth + i.val + 1)], ?_, rfl⟩
        simp only [localExpr, lowerLocal, dif_pos reach]
  | binary selected left right ihl ihr =>
    intro fuel compiled visited depth fits
    cases fuel with
    | zero => cases visited
    | succ fuel =>
      rcases selected with rfl | rfl | rfl
      · exact binary_emission addBridge .add rfl (ihl fuel) (ihr fuel) compiled visited depth fits
      · exact binary_emission subBridge .sub rfl (ihl fuel) (ihr fuel) compiled visited depth fits
      · exact binary_emission mulBridge .mul rfl (ihl fuel) (ihr fuel) compiled visited depth fits

theorem statement_emission {c : Control} {n : Nat} {stmt : Stmt [] [] c n}
    (accepted : Accepted stmt) : ∀ fuel (compiled : ProducerStatements.Compiled fuel stmt),
    ProducerStatements.compile fuel stmt = some compiled → ∀ depth, Fits depth stmt →
    ∃ p code, compiled.lowered.code depth = some p ∧ WordMachine.selectCode p = some code := by
  induction accepted with
  | skip =>
    intro fuel compiled visited depth fits
    cases fuel with
    | zero => cases visited
    | succ fuel =>
      have same : ProducerStatements.skip fuel n = compiled := Option.some.inj visited
      subst compiled
      exact ⟨[], [], rfl, rfl⟩
  | @seq a b first second ihl ihr =>
    intro fuel compiled visited depth fits
    cases fuel with
    | zero => cases visited
    | succ fuel =>
      change ((ProducerStatements.compile fuel a).bind (fun l =>
        (ProducerStatements.compile fuel b).bind (fun r => some (ProducerStatements.seq l r)))) = _ at visited
      cases hl : ProducerStatements.compile fuel a with
      | none => simp [hl] at visited
      | some l =>
        cases hr : ProducerStatements.compile fuel b with
        | none => simp [hl, hr] at visited
        | some r =>
          simp only [hl, hr, Option.bind_some, Option.some.injEq] at visited
          subst compiled
          cases fits with
          | seq lf rf =>
            obtain ⟨lp, lc, le, ls⟩ := ihl fuel l hl depth lf
            obtain ⟨rp, rc, re, rs⟩ := ihr fuel r hr depth rf
            refine ⟨lp ++ rp, lc ++ rc, ?_, Artifact.selectCode_append ls rs⟩
            change ((l.lowered.code depth).bind (fun x => (r.lowered.code depth).map (fun y => x ++ y))) = _
            simp only [le, re, Option.bind_some, Option.map_some]
  | @assign targets expr value =>
    intro fuel compiled visited depth fits
    cases fuel with
    | zero => cases visited
    | succ fuel =>
      change (compile fuel expr).map (ProducerStatements.assignTargets targets) = _ at visited
      cases he : compile fuel expr with
      | none => simp [he] at visited
      | some rhs =>
        simp only [he, Option.map_some, Option.some.injEq] at visited
        subst compiled
        cases fits with
        | assign _ reach valueFits =>
          obtain ⟨p, code, emitted, selected⟩ := expression_emission value fuel rhs he depth valueFits
          let i := ProducerStatements.localTarget (targets 0)
          have target : targets 0 = .local i := by
            dsimp [i]
            generalize targets 0 = t
            cases t with
            | «local» j => rfl
            | external ref => cases ref.index
          have bound := reach i target
          refine ⟨p ++ writeSlot ⟨depth + i.val, bound⟩,
            code ++ [.swap (depth + i.val + 1), .pop], ?_, ?_⟩
          · change (if h : depth + i.val < 16 then
              (rhs.lowered.code depth).map (fun p => p ++ writeSlot ⟨depth + i.val, h⟩) else none) = _
            simp only [dif_pos bound, emitted, Option.map_some]
          · exact Artifact.selectCode_append selected rfl

end Solidity.Yul.Compilation.AcceptedArtifact
