import Solidity.Correctness.Elab.KnotV2Assembled
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceOpenBoundsV2
import Solidity.Goals.ElabKernelTotalV2

/-!
# The slice-decode arm of the measured `AssembledInduction`

`measured_of_assembled` (`Correctness/Elab/KnotV2Assembled.lean`) leaves one hypothesis,
`slices`: the closed statement arm at `#sliceDecode` tuples. This module proves it, given that
the production slice opener agrees with the total one.

* `inlineSliceOpenV2_noTuple`: no statement returned by the total `inlineSliceOpenV2` is a
  tuple declaration or a tuple assignment, with no premise. `SliceOpenBoundsV2.open_writes`
  follows the pushes of `ElabSliceOpen.openWith` through the total family; here it is read at
  zero charges, where it holds for every raw slice.
* `OpenerAgrees`: every successful `inlineSliceOpen` result is the one of `inlineSliceOpenV2`
  at the same seed and view.
  A hypothesis: `inlineSliceOpen` runs `partial` functions, which the kernel cannot unfold.
  `inlineSliceOpen_noTuple` carries the fact above to production under it.
* `slices_of_step`: under `OpenerAgrees`, the step of `AssembledInduction` gives the closed arm
  at `#sliceDecode` tuples. The prelude runs with `p`, the resumed tuple with the arm; the one
  callback `atTuples` runs both.
* `measured_of_step`: the three measured entries from the step alone, for every measure, under
  `OpenerAgrees`.
* `elabKernelTotalV2_of_measured`: the goal's proposition from `elabKernelTotal`,
  `OpenerAgrees` and the equalities of production with the measured knot.

**Conditional.** Neither `OpenerAgrees`, nor `elabKernelTotal`, nor the equalities with
production are proved here. `Goals.elabKernelTotalV2` stays open, and
`elabKernelTotalV2_of_measured` is not registered as its proof.
-/

namespace Solidity.Correctness.Elab.KnotV2SliceDecode

open Solidity.Semantics Solidity.SliceOpenDepth
open Solidity.ElabKnotLaws.RankClosed.SliceOpenBoundsV2 (open_writes flat_count)
open Solidity.Goals (ElabRan ElabSat)
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.CompositionV2
open Solidity.Correctness.Elab.KnotV2Assembled

/-! ## What the slice opener pushes -/

/-- The two statement forms that a `#sliceDecode` tuple can resume as. -/
def isTuple : RawStmt → Bool
  | .tupleDecl .. | .tupleAssign .. => true
  | _ => false

/-- **(1)** No statement returned by the total opener is a tuple: at a raw slice it writes only
declarations and `require`s (`open_writes`), at a descriptor nothing. -/
theorem inlineSliceOpenV2_noTuple {t : String} {e : RawExpr} {v : SliceView}
    {pre : List RawStmt} (h : inlineSliceOpenV2 t e = .ok (v, pre)) :
    ∀ s ∈ pre, isTuple s = false := by
  by_cases raw : ∃ b i j, e = .call "#sliceRaw" [b, i, j]
  · obtain ⟨b, i, j, rfl⟩ := raw
    intro s hs
    cases open_writes (flat_count fun _ => 0) ⟨rfl, Nat.le_refl _, rfl, Nat.le_refl _,
      Nat.le_refl _⟩ (.inl ⟨rfl, rfl⟩) h s hs <;> rfl
  · unfold inlineSliceOpenV2 inlineOpenF inlineBody at h
    split at h
    · exact (raw ⟨_, _, _, rfl⟩).elim
    · split at h
      · cases h; simp
      · cases h

/-! ## The production opener -/

/-- **(2)** The production opener agrees with the total one where it succeeds, at the same seed
and view. Not proved here. `SliceRawOpenTransfer.RawOpenAgrees` is this at `#sliceRaw`. -/
def OpenerAgrees : Prop :=
  ∀ t e v pre, inlineSliceOpen t e = .ok (v, pre) → inlineSliceOpenV2 t e = .ok (v, pre)

/-- Under `OpenerAgrees`, no statement returned by the production opener is a tuple. -/
theorem inlineSliceOpen_noTuple (opener : OpenerAgrees) {t : String} {e : RawExpr}
    {v : SliceView} {pre : List RawStmt} (h : inlineSliceOpen t e = .ok (v, pre)) :
    ∀ s ∈ pre, isTuple s = false :=
  inlineSliceOpenV2_noTuple (opener t e v pre h)

/-! ## The slice-decode arm -/

section Arm
variable [FreshNames] {C : Contract}

omit [FreshNames] in
/-- A resumed tuple is a tuple. -/
theorem slicedDecode_isTuple {s : RawStmt} {view : RawExpr} {resume : RawExpr → RawStmt}
    (hd : ElabAgree.slicedDecode? s = some (view, resume)) (data : RawExpr) :
    isTuple (resume data) = true := by
  unfold ElabAgree.slicedDecode? at hd
  split at hd <;> cases hd <;> rfl

/-- At a `#sliceDecode` tuple the arm opens the view, runs the opener's statements as a block
and resumes the tuple. -/
theorem sliceDecode_eq (r : ElabRec C) {s : RawStmt} {view : RawExpr}
    {resume : RawExpr → RawStmt} (hd : ElabAgree.slicedDecode? s = some (view, resume)) :
    elabStmtPWith C r s = (do
      let t := toString (← freshCapture "mv")
      let (v, pre) ← ElabM.lift (inlineSliceOpen t view)
      let P ← r.elabStmtsP pre
      let Q ← r.elabStmtP (resume (.call sliceViewName [.name v.base, v.off, v.len]))
      return P ++ Q) := by
  unfold ElabAgree.slicedDecode? at hd
  split at hd <;> cases hd <;> rfl

/-- `arm` at tuples, `p` at every other statement. -/
def atTuples (arm p : RawStmt → ElabM (SProg C)) (s : RawStmt) : ElabM (SProg C) :=
  if isTuple s then arm s else p s

/-- At a `#sliceDecode` tuple the closed arm runs as the arm over an assembled record. -/
theorem closed_agree (opener : OpenerAgrees) (h : RawExpr → ElabM (SProg C × RawExpr))
    (p : RawStmt → ElabM (SProg C)) (c : CompositionV2.CallRet C) {s : RawStmt}
    (hd : ElabAgree.slicedDecode? s ≠ none) (sc : ElabScope) :
    ElabAgree.Agree sc (elabStmtPClosedWith C (assembled C h p c) s)
      (elabStmtPWith C
        (assembled C h (atTuples (elabStmtPWith C (assembled C h p c)) p) c) s) := by
  obtain ⟨⟨view, resume⟩, hd⟩ := Option.ne_none_iff_exists'.mp hd
  unfold elabStmtPClosedWith
  rw [sliceDecode_eq _ hd, sliceDecode_eq _ hd]
  refine ElabAgree.agree_bind (ElabAgree.agree_refl _ _) fun t _ =>
    ElabAgree.agree_bind (ElabAgree.agree_refl _ _) fun out ho => ?_
  obtain ⟨v, pre⟩ := out
  have hpre : inlineSliceOpen (toString t) view = .ok (v, pre) := by
    obtain ⟨st, m, st', m', ho⟩ := ho
    cases hx : inlineSliceOpen (toString t) view <;> rw [hx] at ho <;> cases ho
    rfl
  refine ElabAgree.agree_bind (ElabAgree.elabStmtsPWith_agree C _ _ sc pre fun x hx => ?_)
    fun P _ => ElabAgree.agree_bind ?_ fun Q _ => ElabAgree.agree_refl _ _
  · intro st m
    simp only [atTuples, inlineSliceOpen_noTuple opener hpre x hx, Bool.false_eq_true, if_false]
  · intro st m
    show elabStmtPWith C (assembled C h p c) _ sc st m = atTuples _ p _ sc st m
    simp only [atTuples, slicedDecode_isTuple hd, if_true]

/-- **(3)** Under `OpenerAgrees`, the step of `AssembledInduction` gives the hypothesis `slices`
of `measured_of_assembled`. -/
theorem slices_of_step (opener : OpenerAgrees)
    {QH : RawExpr → ElabScope → ECtx × Nat → SProg C × RawExpr → ECtx × Nat → Prop}
    {QP : RawStmt → ElabScope → ECtx × Nat → SProg C → ECtx × Nat → Prop}
    {QC : String → List RawExpr → Option (Var × PrimTy) → ElabScope → ECtx × Nat → CallOut C →
      ECtx × Nat → Prop}
    (step : AssembledStep C QH QP QC) (h : RawExpr → ElabM (SProg C × RawExpr))
    (p : RawStmt → ElabM (SProg C)) (c : CompositionV2.CallRet C) (hh : ElabSat QH h)
    (hp : ElabSat QP p) (hc : CallSat C QC c) (s : RawStmt)
    (hd : ElabAgree.slicedDecode? s ≠ none) (sc : ElabScope) (st : ECtx × Nat) (b : SProg C)
    (st' : ECtx × Nat) (ran : ElabRan (elabStmtPClosedWith C (assembled C h p c) s) sc st b st') :
    QP s sc st b st' := by
  have hq : ElabSat QP (atTuples (elabStmtPWith C (assembled C h p c)) p) := by
    intro x
    unfold atTuples
    split
    · exact (step h p c hh hp hc).2.1 x
    · exact hp x
  obtain ⟨m, m', hr⟩ := ran
  exact (step h _ c hh hq hc).2.1 s sc st b st'
    ⟨m, m', (closed_agree opener h p c hd sc st m).symm.trans hr⟩

/-- **(4)** Under `OpenerAgrees`, the step of `AssembledInduction` gives the three measured
entries, for every measure and with no stability premise. -/
theorem measured_of_step {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : ElabV2.Call → ElabScope → α)
    (opener : OpenerAgrees)
    {QH : RawExpr → ElabScope → ECtx × Nat → SProg C × RawExpr → ECtx × Nat → Prop}
    {QP : RawStmt → ElabScope → ECtx × Nat → SProg C → ECtx × Nat → Prop}
    {QC : String → List RawExpr → Option (Var × PrimTy) → ElabScope → ECtx × Nat → CallOut C →
      ECtx × Nat → Prop}
    (step : AssembledStep C QH QP QC) :
    ElabSat QH (hoistV2 μ C) ∧ ElabSat QP (elabStmtPV2 μ C) ∧
      CallSat C QC (@elabCallRetV2 _ _ _ _ μ C) :=
  measured_of_assembled μ step (slices_of_step opener step)

end Arm

/-! ## The goal's proposition, conditionally -/

/-- **(5)** `Goals.elabKernelTotalV2` from version 1, `OpenerAgrees` and the equalities of the
production record and call entry with the measured ones, at one measure per contract. None of
these premises is proved here: this is not a proof of the goal. -/
theorem elabKernelTotalV2_of_measured {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : Contract → ElabV2.Call → ElabScope → α) (total : Goals.elabKernelTotal)
    (opener : OpenerAgrees)
    (record : ∀ [FreshNames] (C : Contract), elabRec C () = elabRecV2 (μ C) C ())
    (call : ∀ [FreshNames] (C : Contract), @elabCallRet C _ = @elabCallRetV2 _ _ _ _ (μ C) C) :
    Goals.elabKernelTotalV2 := by
  refine ⟨total, fun C QH QP QC step => ?_⟩
  have hoistEq : hoist C = hoistV2 (μ C) C := congrArg ElabRec.hoist (record C)
  have stmtEq : elabStmtP C = elabStmtPV2 (μ C) C := congrArg ElabRec.elabStmtP (record C)
  rw [hoistEq, stmtEq, call C]
  exact measured_of_step (μ C) opener step

/-! ## Axiom checks -/

/-- info: 'Solidity.Correctness.Elab.KnotV2SliceDecode.inlineSliceOpenV2_noTuple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inlineSliceOpenV2_noTuple

/-- info: 'Solidity.Correctness.Elab.KnotV2SliceDecode.slices_of_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slices_of_step

/-- info: 'Solidity.Correctness.Elab.KnotV2SliceDecode.measured_of_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measured_of_step

/-- info: 'Solidity.Correctness.Elab.KnotV2SliceDecode.elabKernelTotalV2_of_measured' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms elabKernelTotalV2_of_measured

end Solidity.Correctness.Elab.KnotV2SliceDecode
