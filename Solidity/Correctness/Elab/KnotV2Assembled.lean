import Solidity.Correctness.Lowering.Sim.Match.CompositionV2
import Solidity.Correctness.Elab.KnotV2

/-!
# `AssembledInduction` for the measured knot

The measured analogue of `CompositionV2.AssembledInduction` for the totalized
knot `knotWith μ C` (`Syntax/Elab/KnotV2.lean`), for every well-founded,
decidable measure `μ`.

* `elabRecV2_eq_assembled`, `elabRecV2_fields`: the measured record is the
  assembled record of `hoistV2`, `elabStmtPV2` and `elabCallRetV2` (`rfl`).
* `hoist_closure`: the structural hoist around a call core keeps `QH` when the
  step's hoist arm does over assembled records.
* `measured_of_closed`: induction on the measured knot (`ElabV2.fix_induction`),
  every `μ`, **no stability premise**, from the step stated over the knot's
  own statement arm, `elabStmtPClosedWith` of the assembled record.
* `closed_of_assembled`: the step of `AssembledInduction` gives that closed arm
  at every statement except a `#sliceDecode` tuple (`slicedDecode? s ≠ none`).
* `measured_of_assembled`: the measured statement from the step of
  `AssembledInduction` plus the closed arm at `#sliceDecode` tuples (`slices`).

## Which case applies: neither, the goal is not reached

The knot's internal cut records are assembled records for the hoist and call
arms, but its statement arm is `elabStmtPClosedWith C A`, that is
`elabStmtPWith C {A with elabStmtP := elabStmtPWith C A}` with
`A = assembled C h p c`: a record whose `elabStmtP` is overridden while its
blocks still run `p`. It is not assembled. Outside the two slice arms of
`elabStmtPWith` the override is never read (`plain_agree`); at `#sliceBase` it
is the assembled record of `(h, elabStmtPWith C A, c)` (`sliceBase_eq`). At a
`#sliceDecode` tuple the arm runs the block `pre` from `inlineSliceOpen` with
`p` and then the resumed tuple with `elabStmtPWith C A`; an assembled record
reproducing that run must use one statement callback for both, which needs the
resumed tuple to be absent from `pre`. `pre` comes from the `partial`
`sliceOpen`/`sliceNode`, so no such fact is provable, and `ElabV2.Stable`
does not supply it: stability compares `knotF` over cuts of the measure, not
the overridden record with an assembled one. The stability premise therefore
does not close the gap and is not taken. `slices` is the exact remainder; it
is a hypothesis of `measured_of_assembled` only, not of the goal, which stays
open. No counterexample is recorded: one would have to run the opaque
`sliceOpen`.
-/
namespace Solidity.Correctness.Elab.KnotV2Assembled

open Solidity.Goals (ElabRan ElabSat)
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.CompositionV2

attribute [local irreducible] hoistWith elabStmt1With hoistStmtWith
  abiEncodeWith elabTupleWith elabStmtPWith elabCallRetWith

variable [FreshNames] {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]
  (μ : ElabV2.Call → ElabScope → α) (C : Contract)

/-- **The bridge**: the measured record is the assembled record of its three entries. -/
theorem elabRecV2_eq_assembled :
    elabRecV2 μ C () =
      assembled C (hoistV2 μ C) (elabStmtPV2 μ C) (@elabCallRetV2 _ _ _ _ μ C) := rfl

/-- The fields of the measured record, from `assembled_fields`. -/
theorem elabRecV2_fields :
    (elabRecV2 μ C ()).hoist = hoistV2 μ C ∧ (elabRecV2 μ C ()).elabStmtP = elabStmtPV2 μ C ∧
    (elabRecV2 μ C ()).hoistTop = hoistTopWith C (hoistV2 μ C) ∧
    (elabRecV2 μ C ()).hoistBinop = hoistBinopWith C (hoistV2 μ C) ∧
    (elabRecV2 μ C ()).hoistAssign = hoistAssignWith C (hoistV2 μ C) ∧
    (elabRecV2 μ C ()).hoistArgs = hoistArgsWith C (hoistV2 μ C) ∧
    (elabRecV2 μ C ()).hoistCallArgs = hoistCallArgsWith C (hoistV2 μ C) (elabStmtPV2 μ C) ∧
    (elabRecV2 μ C ()).elabStmtsP = elabStmtsPV2 μ C ∧
    (elabRecV2 μ C ()).elabBranch = elabBranchWith C (elabStmtPV2 μ C) :=
  assembled_fields C _ _ _

/-- The step of `AssembledInduction`, over assembled records. -/
abbrev AssembledStep
    (QH : RawExpr → ElabScope → ECtx × Nat → SProg C × RawExpr → ECtx × Nat → Prop)
    (QP : RawStmt → ElabScope → ECtx × Nat → SProg C → ECtx × Nat → Prop)
    (QC : String → List RawExpr → Option (Var × PrimTy) → ElabScope → ECtx × Nat → CallOut C →
      ECtx × Nat → Prop) : Prop :=
  ∀ h p c, ElabSat QH h → ElabSat QP p → CallSat C QC c →
    ElabSat QH (hoistWith C (assembled C h p c)) ∧
      ElabSat QP (elabStmtPWith C (assembled C h p c)) ∧
      CallSat C QC (callRetArm C (assembled C h p c))

variable {C}

omit [FreshNames] in
private theorem eta_hoist (r : ElabRec C) (H : RawExpr → ElabM (SProg C × RawExpr))
    (e : r.hoist = H) : ({r with hoist := H} : ElabRec C) = r := by
  subst e; rfl

omit [FreshNames] in
private theorem eta_fuel (r : ElabRec C) (H : RawExpr → ElabM (SProg C × RawExpr)) (S A B)
    (eh : r.hoist = H) (es : r.elabStmtsP = S) (ea : r.hoistArgs = A) (eb : r.hoistBinop = B) :
    ({r with hoist := H, elabStmtsP := S, hoistArgs := A, hoistBinop := B} : ElabRec C) = r := by
  subst eh es ea eb; rfl

/-- Updating an assembled record's hoist with its own hoist changes nothing. -/
theorem assembled_hoist_eta (h : RawExpr → ElabM (SProg C × RawExpr)) (p : RawStmt → ElabM (SProg C))
    (c : CompositionV2.CallRet C) : ({assembled C h p c with hoist := h} : ElabRec C) = assembled C h p c :=
  eta_hoist _ _ rfl

/-- **Structural hoisting keeps `QH`** around a call core that keeps it. -/
theorem hoist_closure
    {QH : RawExpr → ElabScope → ECtx × Nat → SProg C × RawExpr → ECtx × Nat → Prop}
    {QP : RawStmt → ElabScope → ECtx × Nat → SProg C → ECtx × Nat → Prop}
    {QC : String → List RawExpr → Option (Var × PrimTy) → ElabScope → ECtx × Nat → CallOut C →
      ECtx × Nat → Prop}
    (hoistStep : ∀ h p c, ElabSat QH h → ElabSat QP p → CallSat C QC c →
      ElabSat QH (hoistWith C (assembled C h p c)))
    (h : RawExpr → ElabM (SProg C × RawExpr)) (p : RawStmt → ElabM (SProg C)) (c : CompositionV2.CallRet C)
    (hh : ElabSat QH h) (hp : ElabSat QP p) (hc : CallSat C QC c) :
    ElabSat QH (hoistWithCallbacks C h p c) := by
  have hn : ElabSat QH (ElabHoist.namedClosure C (assembled C h p c) h) := by
    intro e
    cases e
    case named f ns args =>
      intro sc st b st' hr
      unfold ElabHoist.namedClosure at hr
      simp only [assembled_hoist_eta] at hr
      exact hoistStep h p c hh hp hc _ sc st b st' hr
    all_goals exact hh _
  have key (child : RawExpr → ElabM (SProg C × RawExpr)) (hk : ElabSat QH child) :
      ElabSat QH (hoistWith C
        { (assembled C child p c) with
          hoist := child, elabStmtsP := elabStmtsPWith C p
          hoistArgs := hoistArgsWith C child, hoistBinop := hoistBinopWith C child }) := by
    rw [eta_fuel (assembled C child p c) child (elabStmtsPWith C p) (hoistArgsWith C child)
      (hoistBinopWith C child) rfl rfl rfl rfl]
    exact hoistStep child p c hk hp hc
  have fuel (n : Nat) : ElabSat QH
      (ElabHoist.hoistFuel C (fun h' => assembled C h' p c) (elabStmtsPWith C p)
        (ElabHoist.namedClosure C (assembled C h p c) h) n) := by
    induction n with
    | zero => exact hn
    | succ n ih =>
      intro e
      simp only [ElabHoist.hoistFuel]
      split
      · exact key _ ih e
      · exact hn e
  intro e
  unfold hoistWithCallbacks ElabHoist.namedStructural ElabHoist.hoistStructural
  exact fuel e.nodes e

/-- **Induction on the measured knot**, every `μ`, no stability premise, from the
step over the knot's own arms (the statement arm closed). -/
theorem measured_of_closed
    {QH : RawExpr → ElabScope → ECtx × Nat → SProg C × RawExpr → ECtx × Nat → Prop}
    {QP : RawStmt → ElabScope → ECtx × Nat → SProg C → ECtx × Nat → Prop}
    {QC : String → List RawExpr → Option (Var × PrimTy) → ElabScope → ECtx × Nat → CallOut C →
      ECtx × Nat → Prop}
    (hoistStep : ∀ h p c, ElabSat QH h → ElabSat QP p → CallSat C QC c →
      ElabSat QH (hoistWith C (assembled C h p c)))
    (stmtStep : ∀ h p c, ElabSat QH h → ElabSat QP p → CallSat C QC c →
      ElabSat QP (elabStmtPClosedWith C (assembled C h p c)))
    (callStep : ∀ h p c, ElabSat QH h → ElabSat QP p → CallSat C QC c →
      CallSat C QC (callRetArm C (assembled C h p c))) :
    ElabSat QH (hoistV2 μ C) ∧ ElabSat QP (elabStmtPV2 μ C) ∧
      CallSat C QC (@elabCallRetV2 _ _ _ _ μ C) := by
  let P : (i : ElabV2.Call) → ElabScope → ECtx × Nat → ElabV2.Call.Res C i → ECtx × Nat → Prop :=
    fun i => match i with
    | .hoist e => QH e
    | .stmt s => QP s
    | .callRet f args res .. => fun sc st out st' => QC f args res sc st out st'
  have parts (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (hk : ElabV2.Sat P k) :
      ElabSat QH (fun e => k (.hoist e)) ∧ ElabSat QP (fun s => k (.stmt s)) ∧
        CallSat C QC (fun f args res w t c n sf => k (.callRet f args res w t c n sf)) :=
    ⟨fun e sc st b st' ⟨m, m', hr⟩ => hk (.hoist e) sc st b st' m m' hr,
      fun s sc st b st' ⟨m, m', hr⟩ => hk (.stmt s) sc st b st' m m' hr,
      fun f args res w t c n sf sc st b st' ⟨m, m', hr⟩ =>
        hk (.callRet f args res w t c n sf) sc st b st' m m' hr⟩
  have fixed : ElabV2.Sat P (ElabV2.fix μ (knotF C)) := by
    apply ElabV2.fix_induction P
    intro k hk i sc st b st' m m' hr
    obtain ⟨hh, hp, hc⟩ := parts k hk
    have hH := hoist_closure hoistStep _ _ _ hh hp hc
    cases i with
    | hoist e => exact hoistStep _ _ _ hH hp hc e sc st b st' ⟨m, m', hr⟩
    | stmt s => exact stmtStep _ _ _ hH hp hc s sc st b st' ⟨m, m', hr⟩
    | callRet f args res w t c n sf =>
      exact callStep _ _ _ hH hp hc f args res w t c n sf sc st b st' ⟨m, m', hr⟩
  obtain ⟨hh, hp, hc⟩ := parts _ fixed
  exact ⟨hoist_closure hoistStep _ _ _ hh hp hc, hp, hc⟩

open ElabAgree in
/-- Outside the slice arms, `elabStmtPWith` never reads `elabStmtP`. -/
theorem plain_agree (r : ElabRec C) (q : RawStmt → ElabM (SProg C)) (s : RawStmt)
    (hb : ∀ x e, s ≠ .declMemory (.named "#sliceBase") x (some e))
    (hd : slicedDecode? s = none) (sc : ElabScope) :
    Agree sc (elabStmtPWith C {r with elabStmtP := q} s) (elabStmtPWith C r s) :=
  elabStmtPWith_agree_at C _ _ sc s fun x hx => by
    cases hx with
    | sliceBase h => exact absurd h (hb _ _)
    | sliceDecl _ h _ => exact absurd h (hb _ _)
    | slicePre h _ => rw [hd] at h; cases h
    | sliceResume h _ => rw [hd] at h; cases h
    | _ => exact agree_refl _ _

omit [FreshNames] in
private theorem throw_bind' {β γ : Type} (err : String) (k : β → ElabM γ) :
    ((throw err : ElabM β) >>= k) = (throw err : ElabM γ) := rfl

/-- The `#sliceBase` arm reads only `hoist` and `elabStmtP`. -/
theorem sliceBase_eq (r r' : ElabRec C) (hh : r.hoist = r'.hoist) (hp : r.elabStmtP = r'.elabStmtP)
    (x : String) (e : RawExpr) :
    elabStmtPWith C r (.declMemory (.named "#sliceBase") x (some e)) =
      elabStmtPWith C r' (.declMemory (.named "#sliceBase") x (some e)) := by
  unfold elabStmtPWith
  simp only [hh, hp, throw_bind']

/-- **The step gives the closed arm** at every statement but a `#sliceDecode` tuple. -/
theorem closed_of_assembled
    {QH : RawExpr → ElabScope → ECtx × Nat → SProg C × RawExpr → ECtx × Nat → Prop}
    {QP : RawStmt → ElabScope → ECtx × Nat → SProg C → ECtx × Nat → Prop}
    {QC : String → List RawExpr → Option (Var × PrimTy) → ElabScope → ECtx × Nat → CallOut C →
      ECtx × Nat → Prop}
    (stmtStep : ∀ h p c, ElabSat QH h → ElabSat QP p → CallSat C QC c →
      ElabSat QP (elabStmtPWith C (assembled C h p c)))
    (h : RawExpr → ElabM (SProg C × RawExpr)) (p : RawStmt → ElabM (SProg C))
    (c : CompositionV2.CallRet C) (hh : ElabSat QH h) (hp : ElabSat QP p) (hc : CallSat C QC c)
    (s : RawStmt) (hd : ElabAgree.slicedDecode? s = none) (sc : ElabScope) (st : ECtx × Nat) (b : SProg C)
    (st' : ECtx × Nat) (ran : ElabRan (elabStmtPClosedWith C (assembled C h p c) s) sc st b st') :
    QP s sc st b st' := by
  have hq := stmtStep h p c hh hp hc
  by_cases hb : ∃ x e, s = .declMemory (.named "#sliceBase") x (some e)
  · obtain ⟨x, e, rfl⟩ := hb
    have heq := sliceBase_eq {assembled C h p c with
        elabStmtP := elabStmtPWith C (assembled C h p c)}
      (assembled C h (elabStmtPWith C (assembled C h p c)) c) rfl rfl x e
    unfold elabStmtPClosedWith at ran
    rw [heq] at ran
    exact stmtStep h _ c hh hq hc _ sc st b st' ran
  · have hb' : ∀ x e, s ≠ .declMemory (.named "#sliceBase") x (some e) :=
      fun x e he => hb ⟨x, e, he⟩
    obtain ⟨m, m', hr⟩ := ran
    have ha := plain_agree (assembled C h p c)
      (elabStmtPWith C (assembled C h p c)) s hb' hd sc st m
    exact hq s sc st b st' ⟨m, m', ha.symm.trans hr⟩

/-- **The measured analogue, up to the slice-decode arm**: for every measure,
with no stability premise, the step of `AssembledInduction` and the closed
statement arm at `#sliceDecode` tuples (`slices`, the gap named in the module
docstring) give the three measured entries. -/
theorem measured_of_assembled
    {QH : RawExpr → ElabScope → ECtx × Nat → SProg C × RawExpr → ECtx × Nat → Prop}
    {QP : RawStmt → ElabScope → ECtx × Nat → SProg C → ECtx × Nat → Prop}
    {QC : String → List RawExpr → Option (Var × PrimTy) → ElabScope → ECtx × Nat → CallOut C →
      ECtx × Nat → Prop}
    (step : AssembledStep C QH QP QC)
    (slices : ∀ h p c, ElabSat QH h → ElabSat QP p → CallSat C QC c →
      ∀ s, ElabAgree.slicedDecode? s ≠ none → ∀ sc st b st',
        ElabRan (elabStmtPClosedWith C (assembled C h p c) s) sc st b st' → QP s sc st b st') :
    ElabSat QH (hoistV2 μ C) ∧ ElabSat QP (elabStmtPV2 μ C) ∧
      CallSat C QC (@elabCallRetV2 _ _ _ _ μ C) :=
  measured_of_closed μ (fun h p c hh hp hc => (step h p c hh hp hc).1)
    (fun h p c hh hp hc s sc st b st' ran => by
      by_cases hd : ElabAgree.slicedDecode? s = none
      · exact closed_of_assembled (fun h p c hh hp hc => (step h p c hh hp hc).2.1)
          h p c hh hp hc s hd sc st b st' ran
      · exact slices h p c hh hp hc s hd sc st b st' ran)
    (fun h p c hh hp hc => (step h p c hh hp hc).2.2)

end Solidity.Correctness.Elab.KnotV2Assembled
