import Solidity.Correctness.Elab.KnotV2Assembled
import Solidity.Correctness.Elab.SliceOpenDepth
import Solidity.Goals.ElabKernelTotalV2

/-!
# The slice-decode arm of the measured `AssembledInduction`

`measured_of_assembled` (`Correctness/Elab/KnotV2Assembled.lean`) leaves one hypothesis,
`slices`: the closed statement arm at `#sliceDecode` tuples. This module proves it, given that
the production slice opener agrees with the total one.

* `inlineSliceOpenV2_noTuple`: no statement returned by the total `inlineSliceOpenV2` is a
  tuple declaration or a tuple assignment, with no premise. The proof follows the pushes of
  `ElabSliceOpen.openWith` through `openF`, `viewF` and `nodeF` (`family_keeps`).
* `OpenerAgrees`: every successful `inlineSliceOpen` result is the one of `inlineSliceOpenV2`.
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
open Solidity.Goals (ElabRan ElabSat)
open Solidity.Correctness.Lowering.Sim.CompositionV2
open Solidity.Correctness.Elab.KnotV2Assembled

/-! ## What the slice opener pushes -/

/-- The two statement forms that a `#sliceDecode` tuple can resume as. -/
def isTuple : RawStmt → Bool
  | .tupleDecl .. | .tupleAssign .. => true
  | _ => false

/-- No statement of the array is a tuple. -/
def NoTuple (ss : Array RawStmt) : Prop := ∀ s ∈ ss, isTuple s = false

theorem NoTuple.push {ss : Array RawStmt} {s : RawStmt} (h : NoTuple ss)
    (hs : isTuple s = false) : NoTuple (ss.push s) := fun x hx => by
  rcases Array.mem_push.mp hx with hx | rfl
  · exact h x hx
  · exact hs

theorem NoTuple.append {ss ts : Array RawStmt} (h : NoTuple ss) (k : NoTuple ts) :
    NoTuple (ss ++ ts) := fun x hx => (Array.mem_append.mp hx).elim (h x) (k x)

theorem NoTuple.bindBound {ss : Array RawStmt} (h : NoTuple ss) (t base sfx : String)
    (x : RawExpr) : NoTuple (ElabSliceOpen.bindBound t base sfx x ss).2 := by
  unfold ElabSliceOpen.bindBound
  split
  · exact h
  · exact h.push rfl

/-- The run adds no tuple to the statements pushed so far. -/
def Keeps {α : Type} (x : SliceM α) : Prop :=
  ∀ u s, NoTuple s.2.2.2 → NoTuple (x u s).2.2.2.2

theorem Keeps.pure {α : Type} (a : α) : Keeps (pure a) := fun _ _ h => h

theorem Keeps.bind {α β : Type} {x : SliceM α} {f : α → SliceM β} (hx : Keeps x)
    (hf : ∀ a, Keeps (f a)) : Keeps (x >>= f) := fun u s h => hf _ _ _ (hx u s h)

theorem Keeps.get : Keeps (getThe SliceSt) := fun _ _ h => h

theorem Keeps.modify {f : SliceSt → SliceSt}
    (h : ∀ s, NoTuple s.2.2.2 → NoTuple (f s).2.2.2) : Keeps (modifyThe SliceSt f) :=
  fun _ s hs => h s hs

theorem Keeps.cond {α : Type} {x : SliceM α} (h : Keeps x) : Keeps (sliceCond x) :=
  fun u s hs => h (u.1, true) s hs

theorem Keeps.list {f : RawExpr → SliceM RawExpr} (h : ∀ e, Keeps (f e)) :
    ∀ as : List RawExpr, Keeps (as.mapM f)
  | [] => by rw [List.mapM_nil]; exact .pure _
  | a :: as => by
    rw [List.mapM_cons]
    exact .bind (h a) fun _ => .bind (Keeps.list h as) fun _ => .pure _

theorem Keeps.mapM {f : RawExpr → SliceM RawExpr} (h : ∀ e, Keeps (f e)) :
    ∀ n e, Keeps (RawExpr.mapMFuel f n e)
  | 0, _ => .pure _
  | n + 1, e => by
    rw [RawExpr.mapMFuel_succ]
    refine .bind (h e) fun e' => ?_
    have ih := Keeps.mapM h n
    cases e' <;> dsimp only <;>
      (try refine .bind (.list ih _) fun _ => ?_) <;>
      (iterate 3 (try refine .bind (ih _) fun _ => ?_)) <;>
      exact .pure _

/-- `openWith` pushes `#sliceBase` captures, bound declarations and guards. -/
theorem Keeps.openWith {r : Opener} {f : RawExpr → SliceM RawExpr}
    (hr : ∀ t b i j, Keeps (r t b i j)) (hf : ∀ e, Keeps (f e)) (t : String) (b i j : RawExpr) :
    Keeps (ElabSliceOpen.openWith r f t b i j) := by
  have hm := fun x => Keeps.mapM hf (RawExpr.mapMSlack + x.fuel) x
  unfold ElabSliceOpen.openWith
  extract_lets t toEnd body
  have hb (outer : SliceView) : Keeps (body outer) := by
    dsimp -zeta -zetaHave only [body]
    refine .bind (hm i) fun i' => .bind (by split <;> first | exact .pure _ | exact hm j)
      fun j' => .bind (.modify fun s hs => hs.append ?_) fun _ => .pure _
    refine NoTuple.bindBound (NoTuple.bindBound ?_ _ _ _ _) _ _ _ _
    have h0 : NoTuple #[] := fun _ h => by simp at h
    have h1 := (h0.bindBound t outer.base "s" i').bindBound t outer.base "e" j'
    split <;> (try refine NoTuple.push ?_ rfl) <;> split <;>
      first | exact h1 | exact h1.push rfl | (split <;> first | exact h1 | exact h1.push rfl)
  clear_value body
  have hbase := fun name : String => Keeps.bind (.modify (f := fun (vs, origins, k, pre) =>
      (vs, origins, k, pre.push (.declMemory (.named "#sliceBase") name (some b))))
      fun _ hs => hs.push rfl)
    fun _ => hb { base := name, off := .num 0, fin := .field (.name name) "length" }
  split
  case h_1 => exact .bind .get fun s => by split <;> first | exact hb _ | exact hbase _
  case h_2 | h_5 => first | exact hb _ | exact hbase _
  all_goals
    refine .bind (hr _ _ _ _) fun v => ?_
    split <;> first | exact hb _ | exact .pure _

theorem Keeps.viewBody {r : Opener} (hr : ∀ t b i j, Keeps (r t b i j)) (e : RawExpr) :
    Keeps (viewBody r e) := by
  unfold SliceOpenDepth.viewBody
  split
  · exact .bind .get fun _ => .pure _
  · exact .bind .get fun _ => .bind (.modify fun _ h => h) fun _ => hr _ _ _ _
  · exact .pure _

theorem Keeps.nodeBody {pack : Pack} {v : RawExpr → SliceM (Option SliceView)}
    {f : RawExpr → SliceM RawExpr} (hv : ∀ e, Keeps (v e)) (hf : ∀ e, Keeps (f e))
    (e : RawExpr) : Keeps (nodeBody pack v f e) := by
  have hm : ∀ x, Keeps (RawExpr.mapM f x) := fun x => Keeps.mapM hf (RawExpr.mapMSlack + x.fuel) x
  unfold SliceOpenDepth.nodeBody
  refine .bind .get fun s => ?_
  dsimp only
  split <;> repeat' first
    | with_reducible exact Keeps.pure _
    | with_reducible exact hm _
    | with_reducible exact Keeps.get
    | with_reducible exact hv _
    | with_reducible refine Keeps.cond ?_
    | with_reducible refine Keeps.bind ?_ fun _ => ?_
    | split

/-- At every depth and for any packing function, the family pushes no tuple. -/
theorem family_keeps (pack : Pack) : ∀ n,
    (∀ t b i j, Keeps (openF pack n t b i j)) ∧ (∀ e, Keeps (viewF pack n e)) ∧
      ∀ e, Keeps (nodeF pack n e)
  | 0 => by
    simp only [openF, viewF, nodeF]
    exact ⟨fun _ _ _ _ => .pure _, fun _ => .pure _, fun _ => .pure _⟩
  | n + 1 => by
    obtain ⟨ho, hv, hn⟩ := family_keeps pack n
    simp only [openF, viewF, nodeF]
    exact ⟨.openWith ho hn, .viewBody ho, .nodeBody hv hn⟩

/-- **(1)** No statement returned by the total opener is a tuple. -/
theorem inlineSliceOpenV2_noTuple {t : String} {e : RawExpr} {v : SliceView}
    {pre : List RawStmt} (h : inlineSliceOpenV2 t e = .ok (v, pre)) :
    ∀ s ∈ pre, isTuple s = false := by
  obtain ⟨ho, -, hn⟩ := family_keeps slicePackV2 (nest 1 e)
  have hk := fun b i j => Keeps.openWith ho hn t b i j (false, false) ([], [], 0, #[])
    (fun _ h => by simp at h)
  unfold inlineSliceOpenV2 inlineOpenF at h
  generalize ElabSliceOpen.openWith _ _ = opn at h hk
  unfold inlineBody at h
  split at h
  · rename_i b i j
    have hk := hk b i j
    simp only [StateT.run', StateT.run, Functor.map, StateT.map] at h
    rcases hx : opn t b i j (false, false) ([], [], 0, #[]) with ⟨⟨o, u⟩, vs, origins, k, ss⟩
    simp only [hx, bind, pure] at h hk
    cases o with
    | none => cases h
    | some w => cases h; exact fun s hs => hk s (Array.mem_toList_iff.mp hs)
  · split at h
    · cases h; simp
    · cases h

/-! ## The production opener -/

/-- **(2)** The production opener agrees with the total one where it succeeds, at the same seed
and view. Not proved here; a total production opener discharges it. -/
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
