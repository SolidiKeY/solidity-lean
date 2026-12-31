import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementCore
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementTry
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.SelfCallHeads
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopLowerReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopPrepareReserve

/-! # draft -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryTryPaid
open Semantics CallArm
open ElabAgree hiding entryValue
open ElabV2 (mem_le Call)
open ElabV3 (exprPotential exprPotentials weightedRank)
open StmtDecreases (sourceLoop Lowers LoopPrepared bind_ok)
open ElabLoopMeasure (stmtCount rootCount lowerLoops_single_count)
open LoopCodings (most peak most_le lowers_peak PassesKeep LoweringTerms)
open DispatchReserve (Scheme Part Light Pays scheme scheme_light scheme_call value roots)
open EntryStatementValue (valueAt entryValue withErrors errorRoots Base Within Paid Meets)
open EntryStatementTry (Follows final costs rank)
open RaisedStatementEffects (Reads SelfPaid Plain)
open SelfCallHeads (rootsV2 selfRoots added)
open StatementRequireErrorGeneralOrder (Bounds)
open StatementRevertErrorGeneralOrder (RevertErrorBounds)
open ElabAgree.HoistBuiltinDecreases (OutputsWithin)
open StatementLexLift (rel_iff)
open StatementLexLift renaming pair → nest
open OutputCodings (count)
open TryPushCodings (Written)
open LoopCodings (peak_le)

variable {C : Contract} {r q : RawStmt → List RawExpr} {S : ElabScope → Scheme} {T : Scheme} {n : Nat}
  {sc sc' : ElabScope} {s s' t : RawStmt} {ss : List RawStmt} {f g : String} {as args : List RawExpr}
  {R : RawExpr → RawExpr → Prop} {e : RawExpr} {rets : List (RawTy × String)} {ok err : List RawStmt}
  {code : Option String} {pnc other : List RawStmt} {K : ElabScope → String → Prop}

/-! ## What is asked of a root function -/
/-- The clauses of a `try` do not matter for its roots. -/
def Steady (r : RawStmt → List RawExpr) : Prop := ∀ e g as rets ok err code pnc other ok' err' pnc' other',
  r (.tryCall e g as rets ok err code pnc other) = r (.tryCall e g as rets ok' err' code pnc' other')
/-- The only root of a `try` is its self call. -/
def Alone (r : RawStmt → List RawExpr) : Prop := ∀ e g as rets ok err code pnc other,
  ∀ x ∈ r (.tryCall e g as rets ok err code pnc other), x = .call g as

theorem rootsV2_meets : Base rootsV2 ∧ Steady rootsV2 ∧ Alone rootsV2 ∧ ∀ e g as rets ok err code pnc other,
    .call g as ∈ rootsV2 (.tryCall e g as rets ok err code pnc other) :=
  ⟨EntryStatementValue.base_roots.1 _ fun s h => by (cases s <;> first | rfl | cases h),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => List.mem_singleton.mp,
    fun _ _ _ _ _ _ _ _ _ => .head _⟩

/-! ## The value at a root function -/

theorem plain_errors (h : Plain R s) : s.flatMapDeep errorRoots = [] := by
  cases h with
  | binder => simp [RawStmt.flatMapDeep, errorRoots]
  | check h => cases h <;> simp [RawStmt.flatMapDeep, errorRoots]
  | generated h =>
    cases h <;> rename_i hs
    case assign | opAssign => simp [RawStmt.flatMapDeep, errorRoots]
    all_goals
      simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | hs <;> (try rcases hs with rfl | hs) <;> (try subst hs) <;>
        simp [RawStmt.flatMapDeep, errorRoots]

theorem entry_reads (base : Base r) : Reads R S (entryValue r S) where
  hoist _ _ := rfl
  callRet _ _ _ _ _ _ _ _ _ := rfl
  plain s sc h := by
    rw [EntryStatementValue.entryValue_eq fun _ eq => by cases eq; exact plain_errors h, valueAt,
      RaisedStatementEffects.plain_none (fun s h => base s (by
        cases s <;> first | rfl | exact absurd trivial h)) h, most, Nat.max_zero]
  peak _ _ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)
  nested _ _ _ _ _ hb ht same := (EntryStatementValue.nested hb ht same).1

/-- **`Follows` at every scheme**, also where the root function reads the functions in scope. -/
theorem follows {r : List (Name × FunDecl) → RawStmt → List RawExpr} (base : ∀ funs, Base (r funs)) :
    Follows R S fun i sc => entryValue (r sc.funs) S i sc :=
  fun funs => ⟨_, entry_reads (base funs), fun _ _ same => by subst same; rfl⟩

theorem root_le (h : .call f as ∈ r s) :
    (S sc).head f + exprPotentials (S sc).w as ≤ entryValue r S (.stmt s) sc := by
  have : (S sc).root (.call f as) ≤ most (S sc).root (s.flatMapDeep (withErrors r)) :=
    most_le.mp (Nat.le_refl _) _ (by
      rw [RawStmt.flatMapDeep_eq]; exact List.mem_append_left _ (List.mem_append_left _ h))
  exact Nat.le_trans this (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _))

/-- **`SelfPaid` at every scheme**, for a root function that has the self call where `g` is declared. -/
theorem self_paid {r : List (Name × FunDecl) → RawStmt → List RawExpr} (own : ∀ funs, funs.any (·.1 == g) = true →
      .call g args ∈ r funs (.tryCall e g args rets ok err code pnc other)) :
    SelfPaid C S (fun i sc => entryValue (r sc.funs) S i sc) g (.tryCall e g args rets ok err code pnc other) sc :=
  fun declared _ => Nat.le_trans (Nat.le_add_right _ _) (root_le (own _ declared))

/-- **The `try` field at one value**, for the raised names `K` of `final_tryCall`. -/
theorem tryCall [FreshNames] [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]
    {r : List (Name × FunDecl) → RawStmt → List RawExpr}
    (unwritten : ∀ sc f, Written f → ¬ K sc f) (below : ∀ sc : ElabScope, K {sc with top := false} = K sc)
    (base : ∀ funs, Base (r funs)) (own : ∀ funs, funs.any (·.1 == g) = true →
      .call g args ∈ r funs (.tryCall e g args rets ok err code pnc other)) :
    StatementCasesV2.Always C (rank C (fun i sc => entryValue (r sc.funs) (final K .leading) i sc)
      fun i sc => entryValue (r sc.funs) (final K .payment) i sc) (.tryCall e g args rets ok err code pnc other) :=
  EntryStatementTry.final_tryCall unwritten below (fun _ => follows base) (fun _ => follows base)
    (fun _ => self_paid own) fun _ => self_paid own

/-- **`tryCall` at `rootsV2` and the two entry schemes.** -/
theorem entry_tryCall [FreshNames] [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))] :
    StatementCasesV2.Always C (rank C (entryValue rootsV2 EntryRank.leading) (entryValue rootsV2 RaisedEntry.payment))
      (.tryCall e g args rets ok err code pnc other) :=
  tryCall (K := RaisedEntry.Raised) (r := fun _ => rootsV2) (fun _ _ h => RaisedEntry.raised_written h) (fun _ => rfl)
    (fun _ => rootsV2_meets.1) fun _ _ => rootsV2_meets.2.2.2 ..

/-! ## Loop lowering -/

/-- The statements that can have a root. -/
def Makes (s : RawStmt) : Bool :=
  s matches .call .. | .tryCall .. | .send .. | .revertErr .. | .requireErr ..

structure Local (G : RawStmt → Prop) : Prop where
  node : ∀ s, Makes s = false → (G s ↔ ∀ b ∈ s.blocks, ∀ t ∈ b, G t)
  inner : ∀ {s}, G s → ∀ b ∈ s.blocks, ∀ t ∈ b, G t
  clauses : ∀ {e g as rets ok err code pnc other ok' err' pnc' other'},
    G (.tryCall e g as rets ok err code pnc other) →
    (∀ b ∈ [ok', err', pnc', other'], ∀ t ∈ b, G t) → G (.tryCall e g as rets ok' err' code pnc' other')

/-- Read private names of `LoopCodings`, instead of copying them; its `Obs` is `Runs` here. -/
local elab "from_codings " ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit (if id.getId = `Obs then `Runs else id.getId) (Lean.mkPrivateNameCore
      `Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings
      (`Solidity.ElabKnotLaws.RankClosed.LoopCodings ++ id.getId))) ++ s.openDecls }
from_codings Obs obs_pure obs_bind obs_any obs_throw obs_outside


theorem Within.iff : Within q T n s ↔ (∀ e ∈ q s, T.root e ≤ n) ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, Within q T n t := by
  unfold Within; rw [RawStmt.flatMapDeep_eq]; simp only [List.mem_append, List.mem_flatMap]; grind

theorem within_local (none : ∀ s, Makes s = false → q s = []) (steady : Steady q) : Local (Within q T n) where
  node s h := by rw [Within.iff, none s h]; exact ⟨(·.2), fun h => ⟨nofun, h⟩⟩
  inner h := (Within.iff.mp h).2
  clauses h inner := Within.iff.mpr ⟨steady .. ▸ (Within.iff.mp h).1, inner⟩

theorem errors_local (base : Base r) (steady : Steady r) : Local (Within (withErrors r) T n) :=
  within_local (fun s h => by
      rw [withErrors, base s (by cases s <;> first | rfl | cases h)]; cases s <;> first | rfl | cases h)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => congrArg (· ++ _) (steady ..)

/-- `G` holds of each statement. -/
private def Each (G : RawStmt → Prop) (ss : List RawStmt) : Prop := ∀ t ∈ ss, G t
private theorem each_append {G : RawStmt → Prop} {a b : List RawStmt} : Each G (a ++ b) ↔ Each G a ∧ Each G b := List.forall_mem_append
private theorem each_cons {G : RawStmt → Prop} {a : RawStmt} {b : List RawStmt} : Each G (a :: b) ↔ G a ∧ Each G b := List.forall_mem_cons
private theorem each_nil {G : RawStmt → Prop} : Each G [] ↔ True := by simp [Each]
private abbrev Good (G : RawStmt → Prop) (x : LowerM (RawStmt × List Abrupt)) := Runs x fun out => G out.1

section Lower
variable [FreshNames] {G : RawStmt → Prop} (L : Local G)

omit [FreshNames] in
include L in
private theorem lists : (∀ b, G (.block b) ↔ Each G b) ∧ (∀ b, G (.unchecked b) ↔ Each G b) ∧
    (∀ o b, G (.checked o b) ↔ Each G b) ∧ (∀ c b d, G (.ite c b d) ↔ Each G b ∧ Each G d) ∧
    (∀ a c b, G (.loop a c b) ↔ Each G b) ∧ (G (.ret none) ↔ True) ∧ (∀ x b, G (.declBool x b) ↔ True) ∧
    (∀ x b, G (.setBool x b) ↔ True) ∧ (G .brk ↔ True) := by
  have leaf {s} (h : Makes s = false) (hb : s.blocks = []) : G s ↔ True :=
    iff_of_true ((L.node _ h).mpr (hb ▸ nofun)) trivial
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_, leaf rfl rfl,
    fun _ _ => leaf rfl rfl, fun _ _ => leaf rfl rfl, leaf rfl rfl⟩ <;> rw [L.node _ rfl] <;> simp [RawStmt.blocks, Each]

set_option hygiene false in
/-- Follow a run to its results, or to calls of the continuation that `h` treats. -/
local macro "follow " h:term : tactic => `(tactic| (
  repeat' first
    | (with_reducible apply $h <;> simp only [each_append, each_cons, each_nil, and_true, ite, flag, set, *]; done)
    | with_reducible refine obs_any fun _ => ?_
    | split))
set_option hygiene false in
/-- The continuation `j` keeps `G`, if the next one does (`h`). -/
local macro "join " j:ident h:term : tactic =>
  `(tactic| (intros; simp -zeta only [$j:ident]; follow $h))

include L in
private theorem finish_local {spec : RawLoopSpec} {c : RawExpr} {init upd : List RawStmt}
    (isDo : Bool) {body : LowerM (List RawStmt × List Abrupt)} (hi : Each G init)
    (hu : Each G upd) (hb : Runs body fun out => Each G out.1) :
    Good G (LowerKernel.loopFinish spec c init upd isDo body) := by
  obtain ⟨block, -, -, ite, loop, ret, flag, set, -⟩ := lists L
  unfold LowerKernel.loopFinish
  refine obs_any fun outer => obs_any fun _ => obs_bind hb fun out hb => ?_
  split; simp only at hb
  extract_lets exits before iter cond heads returns ab' j2 j1 j0
  have h2 : ∀ a c h i y, Each G a → Each G i → Good G (j2 a c h i y) := by
    intro a c h i y ha hi; simp -zeta only [j2]; extract_lets j3
    have h3 : ∀ a c h y, Each G a → Good G (j3 a c h y) := by
      intro a c h y ha; simp -zeta only [j3]; refine obs_any fun fl => ?_; extract_lets retX j5 j4
      have h5 : ∀ a h y, Each G a → Good G (j5 a h y) := by
        intro a h y ha; simp -zeta only [j5]; extract_lets spec' w j7 j6
        have hw : G w := (loop ..).mpr hi
        clear_value w
        have h7 : ∀ a y, Each G a → Good G (j7 a y) := by
          intro a y ha; simp -zeta only [j7]
          refine obs_any fun _ => ?_
          repeat' split
          all_goals exact obs_pure (by simp only [block, each_append, each_cons, each_nil, ite, ret, and_true, *])
        clear_value j7
        have h6 : ∀ a y, Each G a → Good G (j6 a y) := by join j6 h7
        clear_value j6; follow h6
      clear_value j5
      have h4 : ∀ a h y, Each G a → Good G (j4 a h y) := by join j4 h5
      clear_value j4; follow h4
    clear_value j3; follow h3
  clear_value j2
  have h1 : ∀ a c h i y, Each G a → Each G i → Good G (j1 a c h i y) := by join j1 h2
  clear_value j1
  have h0 : ∀ a c h i y, Each G a → Each G i → Good G (j0 a c h i y) := by join j0 h1
  clear_value j0; simp only [before, iter]; follow h0

omit [FreshNames] in
include L in
private theorem parts_local {s : RawStmt} (own : G s) : Each G (LowerKernel.loopParts s).2.2.1 ∧
    Each G (LowerKernel.loopParts s).2.2.2.1 ∧ Each G (LowerKernel.loopParts s).2.2.2.2.1 ∧
    Each G (LowerKernel.loopBody s) := by
  have inner := L.inner own
  cases s <;> simp only [LowerKernel.loopParts, LowerKernel.loopBody, each_nil, true_and, and_true]
  all_goals simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at inner
  all_goals first | exact inner | exact ⟨inner, inner⟩ | exact ⟨inner.1, inner.2.2, inner.2.1, inner.2.1⟩

include L in
private theorem loop_local {s : RawStmt} (own : G s)
    (list : ∀ ss, LowerKernel.listMeasure ss < LowerKernel.loopMeasure s → Each G ss →
      Runs (lowerList none ss) fun out => Each G out.1)
    (again : ∀ t, LowerKernel.loopMeasure t < LowerKernel.loopMeasure s → G t → Good G (lowerLoop none t)) :
    Good G (lowerLoop none s) := by
  obtain ⟨block, -, -, ite, -, -, -, -, brk⟩ := lists L
  obtain ⟨hi, hu, hb, body⟩ := parts_local L own
  rw [LowerKernel.fixed.2.2, ← LowerKernel.factoredStep_eq]
  unfold LowerKernel.factoredStep
  by_cases g : LowerKernel.loopGuard s = true
  · simp only [g, if_true, bind_pure]
    exact again _ (LowerKernel.loop_rewrite_lt s g) ((L.node _ rfl).mpr (List.forall_mem_singleton.mpr
      (each_cons.mpr ⟨(ite ..).mpr ⟨each_cons.mpr ⟨brk.mpr trivial, each_nil.mpr trivial⟩, each_nil.mpr trivial⟩,
        each_cons.mpr ⟨(block _).mpr hb, each_nil.mpr trivial⟩⟩)))
  · simp only [g, Bool.false_eq_true, if_false, pure_bind]
    exact finish_local L _ hi hu (list _ (LowerKernel.loop_body_lt s) body)

include L in
private theorem kernel_local (m : Nat) :
    (∀ ss, LowerKernel.listMeasure ss = m → Each G ss → Runs (lowerList none ss) fun out => Each G out.1) ∧
    (∀ s, LowerKernel.stmtMeasure s = m → G s → Runs (lowerStmt none s) fun out => G out.1) ∧
    ∀ s, LowerKernel.loopMeasure s = m → G s → Runs (lowerLoop none s) fun out => G out.1 := by
  obtain ⟨block, unc, chk, ite, -, -, flag, set, brk⟩ := lists L
  induction m using Nat.strongRecOn with
  | ind m ih =>
    refine ⟨?_, ?_, ?_⟩ <;> rintro s rfl own
    · rw [LowerKernel.fixed.1]
      cases s with
      | nil => exact obs_pure (each_nil.mpr trivial)
      | cons s ss =>
        obtain ⟨head, tail⟩ := each_cons.mp own
        refine obs_bind ((ih _ (LowerKernel.list_head_lt s ss)).2.1 s rfl head) fun out h => ?_
        have rest := (ih _ (LowerKernel.list_tail_lt s ss)).1 ss rfl tail
        dsimp only
        repeat' first
          | with_reducible refine obs_bind rest fun _ _ => ?_
          | with_reducible refine obs_any fun _ => ?_
          | (with_reducible apply obs_pure; simp only [each_cons, each_nil, ite, and_true, *]; done)
          | split
    · have loop := (ih _ (LowerKernel.loop_phase_lt s)).2.2 s rfl own
      have deep (b) (hb : b ∈ s.blocks) (h : LowerKernel.listMeasure b < LowerKernel.stmtMeasure s) :=
        (ih _ h).1 b rfl (L.inner own b hb)
      rw [LowerKernel.fixed.2.1]
      cases s
      all_goals
        simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside, bind_assoc,
          pure_bind, bind_pure]
        try simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
          LowerKernel.listMeasure, LowerKernel.stmtMeasure, LowerKernel.stmtWeight] at deep
      all_goals repeat' first
        | contradiction
        | with_reducible exact obs_pure own
        | exact loop
        | with_reducible exact obs_throw
        | with_reducible exact obs_any fun _ => obs_throw
        | (with_reducible apply obs_pure; exact L.clauses own (by simp_all [Each]))
        | (with_reducible apply obs_pure; simp only [each_cons, each_nil, block, unc, chk, ite, flag, set, and_true, *]; done)
        | (with_reducible refine obs_bind (by first | exact deep (by omega) | exact deep.1 (by omega) | exact deep.2 (by omega) | exact deep.2.1 (by omega) | exact deep.2.2.1 (by omega) | exact deep.2.2.2 (by omega)) fun _ _ => ?_)
        | with_reducible apply obs_outside
        | (with_reducible refine obs_any fun _ => ?_)
        | split
    · exact loop_local L own (fun ss h => (ih _ h).1 ss rfl) fun t h => (ih _ h).2.2 t rfl
include L in
theorem lowers_local (low : Lowers sc s ss) (h : G s) : ∀ t ∈ ss, G t := by
  obtain ⟨st, m, st', m', h'⟩ := low
  unfold lowerLoops at h'
  obtain ⟨⟨⟨_, _⟩, _⟩, h', eq⟩ := bind_ok h'
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, run, eq'⟩ := bind_ok h'
  cases eq'; cases eq
  exact (kernel_local L _).1 [s] rfl (List.forall_mem_singleton.mpr h) _ _ _ _ _ run
end Lower

section Loops
variable [FreshNames] {Γ : ECtx}

theorem lowered (base : Base r) (steady : Steady r) (L : LoweringTerms (exprPotential (S sc).w))
    (low : Lowers sc s ss) : ∀ t ∈ ss, entryValue r S (.stmt t) sc + (S sc).unit * rootCount s ≤
      entryValue r S (.stmt s) sc := fun t ht => by
  have exprs := lowers_peak L low t ht
  have roots := most_le.mpr <| lowers_local (errors_local (T := S sc) base steady) low
    (most_le.mp (Nat.le_refl (most (S sc).root (s.flatMapDeep (withErrors r))))) t ht
  obtain ⟨_, _, _, _, run⟩ := low
  have := Nat.mul_le_mul_left (S sc).unit (Nat.le_trans (Nat.add_le_add_right (mem_le ht).1 _)
    (lowerLoops_single_count none s sc _ _ _ _ ss run))
  rw [Nat.mul_add] at this
  simp only [entryValue, valueAt]; omega

theorem prepared (base : Base r) (source : sourceLoop s = true)
    (keep : PassesKeep C (exprPotential (S sc).w) sc Γ s) (prep : LoopPrepared C sc Γ s s') :
    entryValue r S (.stmt s') sc ≤ entryValue r S (.stmt s) sc := by
  have none {s} (source : sourceLoop s = true) : withErrors r s = [] := by
    rw [withErrors, base s (by cases s <;> first | rfl | cases source)]
    cases s <;> first | rfl | cases source
  have := keep s' prep
  have count := StatementLoopPrepareReserve.count_prepared prep
  have blocks : s'.blocks = s.blocks := by
    obtain ⟨_, _, named, fns, bytes⟩ := prep
    exact (RawStmt.bytesStmt_blocks C Γ _ _ bytes).trans
      ((RawStmt.mapExprsM_blocks _ _ _ fns).trans (RawStmt.mapExprsM_blocks _ _ _ named))
  simp only [entryValue, valueAt, count, RawStmt.flatMapDeep_eq _ s', RawStmt.flatMapDeep_eq _ s,
    none source, none (StatementLoopLowerReserve.prepared_loop source prep), blocks]
  omega

theorem loop {c h : ElabScope → String → Nat} {p : Part} (base : Base r) (steady : Steady r)
    (source : sourceLoop s = true)
    (keep : PassesKeep C (exprPotential (scheme (c sc) (h sc) p).w) sc Γ s)
    (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) : ∀ t ∈ ss,
      entryValue r (fun sc => scheme (c sc) (h sc) p) (.stmt t) sc + (scheme (c sc) (h sc) p).unit ≤
        entryValue r (fun sc => scheme (c sc) (h sc) p) (.stmt s) sc := fun t ht => by
  have := lowered (S := fun sc => scheme (c sc) (h sc) p) base steady
    (StatementLoopLowerReserve.scheme_terms ..) low t ht
  rw [show rootCount s' = 1 by
    have := StatementLoopLowerReserve.prepared_loop source prep
    (cases s' <;> first | rfl | cases this), Nat.mul_one] at this
  exact Nat.le_trans this (prepared base source keep prep)

/-- **The drop at the entry charges**, for any last component `last`: the leading component does not rise and the
payment drops. -/
theorem loop_drops {last : Call → ElabScope → Nat} (unwritten : ∀ f, Written f → ¬ K sc f) (base : Base r) (steady : Steady r)
    (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) : ∀ t ∈ ss,
      WellFoundedRelation.rel (nest (nest (entryValue r (final K .leading)) (entryValue r (final K .payment))) last (.stmt t) sc)
        (nest (nest (entryValue r (final K .leading)) (entryValue r (final K .payment))) last (.stmt s) sc) := fun t ht =>
  rel_iff.mpr (.first (rel_iff.mpr (.of_le (loop (p := .leading) base steady source (PassCodings.passesKeep
      (TryPushCodings.count_conditions (EntryStatementCore.leading_free unwritten)) sc s) prep low t ht)
    (loop (p := .payment) base steady source
      (PassPaymentCharges.passes_keep (DispatchReserve.reserved_passes unwritten sc).1 sc s) prep low t ht))))
end Loops

/-! ## Structural children -/

theorem structural {c h : ElabScope → String → Nat} {p : Part}
    (kept : StatementStructuralReserve.Kept fun sc => scheme (c sc) (h sc) p)
    (rewrite : ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body,
      valueAt r (fun sc => scheme (c sc) (h sc) p) (.stmt t) {sc with unchecked := true, top := false} ≤
        valueAt r (fun sc => scheme (c sc) (h sc) p) (.stmt (.unchecked ss)) sc) :
    StatementStructuralReserve.Structural (entryValue r fun sc => scheme (c sc) (h sc) p) where
  block ss sc t ht := (EntryStatementValue.nested (s := .block ss) (.head _) ht (kept.top sc)).1
  branch c t e sc s hs := hs.elim
    (fun hs => (EntryStatementValue.nested (s := .ite c t e) (.head _) hs (kept.top sc)).1)
    fun hs => (EntryStatementValue.nested (s := .ite c t e) (.tail _ (.head _)) hs (kept.top sc)).1
  body a c ss sc t ht := (EntryStatementValue.nested (s := .loop a c ss) (.head _) ht (kept.top sc)).1
  checked o ss sc _ t ht := (EntryStatementValue.nested (s := .checked o ss) (.head _) ht (kept.checked o sc)).1
  unchecked ss body sc run t ht := EntryStatementValue.transfer.1
    (EntryStatementValue.unchecked_paid run _ rfl (kept.unchecked sc) t ht) (rewrite ss body sc run t ht)

theorem structuralV2 {c h : ElabScope → String → Nat} {p : Part}
    (kept : StatementStructuralReserve.Kept fun sc => scheme (c sc) (h sc) p) :
    StatementStructuralReserve.Structural (entryValue rootsV2 fun sc => scheme (c sc) (h sc) p) :=
  structural kept fun ss body sc run t ht => by
    have low := StatementStructuralReserve.unchecked kept ss body sc run t ht
    have self := SelfCallHeads.unchecked_added (c := c sc) (k := h sc) (p := p) ss body run t ht
    have := Nat.mul_le_mul_left (scheme (c sc) (h sc) p).unit
      (Nat.le_trans (mem_le ht).1 (Nat.le_of_eq (uncheckStmts_loopCount ss body run)))
    have same := kept.unchecked sc
    have eq (S i sc) : valueAt rootsV2 S i sc = SelfCallHeads.valueV2 S i sc := by cases i <;> rfl
    simp only [eq, SelfCallHeads.valueV2, SelfCallHeads.weightV2_eq, value, stmtCount] at same low this ⊢
    simp only [same] at low ⊢
    omega

/-- **Both entry components**: blocks, branches, checked and unchecked blocks. -/
theorem entry_structural : StatementStructuralReserve.Structural (entryValue rootsV2 EntryRank.leading) ∧
    StatementStructuralReserve.Structural (entryValue rootsV2 RaisedEntry.payment) :=
  ⟨structuralV2 EntryRank.kept.1, structuralV2 EntryRank.kept.2⟩

/-! ## External calls -/

private theorem external_within {s : RawStmt} (base : Base r) (L : Light (S sc)) (h : GeneratedExtCall e g as s)
    (own : ∀ x ∈ r s, (S sc).root x ≤ n) : Within (withErrors r) (S sc) n s := by
  have errs (s) (h : Makes s = false) : withErrors r s = [] := by
    rw [withErrors, base s (by cases s <;> first | rfl | cases h)]; cases s <;> first | rfl | cases h
  cases h <;> refine Within.iff.mpr ⟨by simpa [withErrors, errorRoots] using own, ?_⟩ <;>
    simp [RawStmt.blocks, Within, RawStmt.flatMapDeep, errs, Makes]

/-- **The `try` written for an external call** costs at most `n`, if its receiver, its arguments and its roots do. -/
theorem external (base : Base r) (L : Light (S sc)) (h : GeneratedExtCall e g as s)
    (own : ∀ x ∈ r s, (S sc).root x ≤ n) (receiver : exprPotential (S sc).w e ≤ n)
    (args : exprPotentials (S sc).w as ≤ n) : entryValue r S (.stmt s) sc ≤ n := by
  have fit := DispatchReserve.external_le L h receiver args
  have := Nat.le_trans (Nat.le_max_left _ _) fit.2
  have := most_le.mpr (external_within base L h own)
  simp only [entryValue, valueAt, fit.1]; omega

/-- **A selector chain** costs at most `n`, if a head on the arguments does. -/
theorem selector (base : Base r) (alone : Alone r) (L : Light (S sc)) {sl : String} {m : Nat}
    (h : SelectorChain f sl as m s) (heads : ∀ g, (S sc).head g + exprPotentials (S sc).w as ≤ n) :
    entryValue r S (.stmt s) sc ≤ n := by
  have args := Nat.le_trans (Nat.le_add_left _ _) (heads "")
  have within : Within (withErrors r) (S sc) n s := by
    have ext {f g as s} (h : GeneratedExtCall f g as s) (low : (S sc).head g + exprPotentials (S sc).w as ≤ n) :=
      external_within base L h fun x hx => by
        cases h <;> cases alone _ _ _ _ _ _ _ _ _ x hx <;> exact low
    induction h with
    | other x => exact ext x (by simpa [exprPotentials, exprPotential, L.atom] using heads _)
    | test g _ _ x ih =>
      refine Within.iff.mpr ⟨by rw [withErrors, base (.ite ..) rfl]; exact nofun, ?_⟩
      simpa [RawStmt.blocks] using ⟨ext x (heads g), ih⟩
  have fit := DispatchReserve.selectorChain_le L h args
  have := Nat.le_trans (Nat.le_max_left _ _) fit.2
  have := most_le.mpr within
  simp only [entryValue, valueAt, fit.1]; omega

/-- **The entries that hold the call `f(args)`**: its `.callRet` and its hoist, and a statement that has it as a root
or as an expression. -/
inductive Holds (r : RawStmt → List RawExpr) (f : String) (args : List RawExpr) : Call → Prop
  | ret (res w t c rn sf) : Holds r f args (.callRet f args res w t c rn sf)
  | hoist : Holds r f args (.hoist (.call f args))
  | root {s} : .call f args ∈ r s → Holds r f args (.stmt s)
  | operand {s} : .call f args ∈ s.exprs → Holds r f args (.stmt s)

theorem Holds.pays {i : Call} (h : Holds r f args i) (enter : (S sc).head f ≤ (S sc).w.call f) :
    (S sc).head f + exprPotentials (S sc).w args ≤ entryValue r S i sc := by
  have call : (S sc).head f + exprPotentials (S sc).w args ≤ exprPotential (S sc).w (.call f args) := by
    simp only [exprPotential]; omega
  cases h with
  | ret => exact Nat.le_refl _
  | hoist => exact call
  | root h => exact root_le h
  | operand h =>
    refine Nat.le_trans call (Nat.le_trans ?_ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)))
    exact (peak_le.mp (Nat.le_refl _)).1 _ h

/-- **No rise from an external call to what is written for it**, the `try` alone and the selector chain, from every
entry that holds the call of a paying `f`, and in every scope with the same scheme. -/
theorem external_noRise [FreshNames] {i : Call} (base : Base r) (alone : Alone r) (P : Pays (S sc) sc f)
    (enter : (S sc).head f ≤ (S sc).w.call f) (same : S sc' = S sc) (h : Holds r f args i)
    (sub : exprPotentials (S sc).w as ≤ exprPotentials (S sc).w args) :
    (∀ e g s, GeneratedExtCall e g as s → exprPotential (S sc).w e ≤ exprPotentials (S sc).w args →
      entryValue r S (.stmt s) sc' ≤ entryValue r S i sc) ∧
    ∀ e sl m s, SelectorChain e sl as m s → entryValue r S (.stmt s) sc' ≤ entryValue r S i sc := by
  have pay := h.pays (S := S) (sc := sc) enter
  have heads g := Nat.le_trans (Nat.add_le_add (P.head g) sub) pay
  refine ⟨fun e g s x low => external base (same ▸ P.light) x (fun y hy => ?_) (by rw [same]; omega)
    (by rw [same]; omega), fun e sl m s x => selector base alone (same ▸ P.light) x (same ▸ heads)⟩
  rw [same]; cases x <;> cases alone _ _ _ _ _ _ _ _ _ y hy <;> exact heads g

/-- **Its premises on `f` hold at both entry schemes** for each raised name, `#callValue` included. -/
theorem entry_pays [FreshNames] (raised : RaisedEntry.Raised sc f) (p : Part) :
    Pays (final RaisedEntry.Raised p sc) sc f ∧
      (final RaisedEntry.Raised p sc).head f ≤ (final RaisedEntry.Raised p sc).w.call f := by
  cases p
  · exact ⟨(EntryRank.raised_pays raised).2, Nat.le_of_eq (EntryRank.head_call sc f).2⟩
  · exact ⟨(EntryRank.raised_pays raised).1, Nat.le_of_eq (EntryRank.head_call sc f).1⟩

/-- **A drop from the `.callRet` of `#callValue`** to the `try` written for `e.g(as)`: it needs that the roots of the
`try` cost less than `#callValue` on `as`. -/
theorem external_drops {res w t c rn sf} (base : Base r) (L : Light (S sc)) (h : GeneratedExtCall e g as s)
    (pos : 0 < (S sc).head callValueName)
    (own : ∀ x ∈ r s, (S sc).root x < (S sc).head callValueName + exprPotentials (S sc).w as) :
    entryValue r S (.stmt s) sc < entryValue r S (.callRet callValueName (.field e g :: as) res w t c rn sf) sc := by
  have parent : entryValue r S (.callRet callValueName (.field e g :: as) res w t c rn sf) sc =
    (S sc).head callValueName + exprPotentials (S sc).w (.field e g :: as) := rfl
  have := external (n := (S sc).head callValueName + exprPotentials (S sc).w (.field e g :: as) - 1) base L h
    (fun x hx => by have := own x hx; simp only [exprPotentials]; omega)
    (by simp only [exprPotentials, exprPotential]; omega) (by simp only [exprPotentials]; omega)
  omega

/-! ## The tie at a raised name, and its repair -/

/-- **`x.g()` and the `try` written for it tie at `rootsV2`**, in both components, where `g` is raised. -/
theorem external_ties [FreshNames] (raised : RaisedEntry.Raised sc g) (x : String) (rets : List (RawTy × String)) {res w t c rn sf} :
    let child := Call.stmt (.tryCall (.name x) g [] rets [] [.revert] none [.revert] [.revert])
    let parent := Call.callRet callValueName [.field (.name x) g] res w t c rn sf
    entryValue rootsV2 EntryRank.leading child sc = entryValue rootsV2 EntryRank.leading parent sc ∧
      entryValue rootsV2 RaisedEntry.payment child sc = entryValue rootsV2 RaisedEntry.payment parent sc := by
  have tie {S : ElabScope → Scheme} (L : Light (S sc)) (free : (S sc).w.unary = 0)
      (same : (S sc).head g = (S sc).head callValueName) :
      entryValue rootsV2 S (.stmt (.tryCall (.name x) g [] rets [] [.revert] none [.revert] [.revert])) sc =
        entryValue rootsV2 S (.callRet callValueName [.field (.name x) g] res w t c rn sf) sc := by
    have parent : entryValue rootsV2 S (.callRet callValueName [.field (.name x) g] res w t c rn sf) sc =
        (S sc).head callValueName := by
      simp [entryValue, valueAt, value, exprPotentials, exprPotential, L.atom, free]
    refine Nat.le_antisymm (parent ▸ external rootsV2_meets.1 L (.plain rets) (fun y hy => ?_)
      (by simp [exprPotential, L.atom]) (Nat.zero_le _)) (parent ▸ same ▸ root_le (as := []) (rootsV2_meets.2.2.2 ..))
    cases rootsV2_meets.2.2.1 _ _ _ _ _ _ _ _ _ y hy; simp [Scheme.root, exprPotentials, same]
  have h := EntryRank.raised_reserve raised
  have cv := EntryRank.callValue_reserve sc
  have hg := EntryRank.head_call sc g
  have hc := EntryRank.head_call sc callValueName
  exact ⟨tie (EntryRank.light sc).1 rfl (by omega),
    tie (EntryRank.light sc).2 rfl (by omega)⟩

/-- **So `rank C` with the last component `tried C` does not drop there** (`external_rises`). -/
theorem external_fails [FreshNames] (raised : RaisedEntry.Raised sc g) (x : String) (rets : List (RawTy × String)) {res w t c rn sf} :
    ¬ WellFoundedRelation.rel
      (rank C (entryValue rootsV2 EntryRank.leading) (entryValue rootsV2 RaisedEntry.payment)
        (.stmt (.tryCall (.name x) g [] rets [] [.revert] none [.revert] [.revert])) sc)
      (rank C (entryValue rootsV2 EntryRank.leading) (entryValue rootsV2 RaisedEntry.payment)
        (.callRet callValueName [.field (.name x) g] res w t c rn sf) sc) := fun low => by
  have ⟨a, b⟩ := external_ties raised x rets (res := res) (w := w) (t := t) (c := c) (rn := rn) (sf := sf)
  have rise := EntryStatementTry.external_rises (C := C) (sc := sc) (rets := rets) (g := g) x res w t c rn sf
  rcases rel_iff.mp low with h | ⟨_, h⟩
  · exact (rel_iff.mp h).elim (Nat.not_lt.mpr (Nat.le_of_eq a.symm)) fun h => Nat.not_lt.mpr (Nat.le_of_eq b.symm) h.2
  · exact absurd h (Nat.lt_asymm rise)

/-- **The repair**: `rootsV2`, but a `try` has its self call only where `funs` declares the function. -/
def declaredRoots (funs : List (Name × FunDecl)) : RawStmt → List RawExpr
  | .tryCall _ g as .. => if funs.any (·.1 == g) then [.call g as] else []
  | s => rootsV2 s

theorem declared_meets (funs : List (Name × FunDecl)) : Base (declaredRoots funs) ∧ Steady (declaredRoots funs) ∧
    Alone (declaredRoots funs) ∧ (funs.any (·.1 == g) = true → .call g args ∈
      declaredRoots funs (.tryCall e g args rets ok err code pnc other)) :=
  ⟨fun s h => by (cases s <;> first | rfl | cases h), fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ x hx => by simp only [declaredRoots] at hx; split at hx <;> simp_all,
    fun h => by simp [declaredRoots, h]⟩

/-- **It drops where the scope does not declare `g`**, at every scheme where the head of `#callValue` costs something. -/
theorem declared_drops {res w t c rn sf} (free : sc.funs.any (·.1 == g) = false) (L : Light (S sc))
    (pos : 0 < (S sc).head callValueName) (h : GeneratedExtCall e g as s) :
    entryValue (declaredRoots sc.funs) S (.stmt s) sc <
      entryValue (declaredRoots sc.funs) S (.callRet callValueName (.field e g :: as) res w t c rn sf) sc :=
  external_drops (declared_meets (g := g) (e := e) (args := as) (rets := []) (ok := []) (err := []) (code := none)
    (pnc := []) (other := []) _).1 L h pos fun x hx => by cases h <;> simp [declaredRoots, free] at hx

/-! ## The two error statements -/

/-- **The conditions of `requireErr_bounds` and `revertErr_bounds` hold at the leading component**, if hoisting returns
nothing that counts more (`output`). -/
theorem error_meets {O : RawExpr → RawExpr → Prop} (base : Base r) (unwritten : ∀ f, Written f → ¬ K sc f)
    (callValue : K sc callValueName) (below : K {sc with top := false} = K sc)
    (output : ∀ a b, O a b → count (costs K .leading sc) b ≤ count (costs K .leading sc) a) :
    Meets O r (final K .leading) sc (costs K .leading sc) (costs K .leading sc) where
  free := EntryStatementCore.leading_free unwritten
  enter _ := Nat.le_refl _
  callValue := by simp only [costs, DispatchReserve.charge, if_pos callValue]; omega
  base := base
  shape := rfl
  top := by simp only [final, costs, below]; rfl
  output := output

/-- **`require(c, f(as));` at the same value**, with any second component `B` and last component `q`. -/
theorem requireErr [FreshNames] {O : RawExpr → RawExpr → Prop} {B q : Call → ElabScope → Nat} {st : ECtx × Nat} {c : RawExpr}
    (m : Meets O r (final K .leading) sc (costs K .leading sc) (costs K .leading sc)) :
    Bounds C O (nest (nest (entryValue r (final K .leading)) B) q) c f as sc st :=
  EntryStatementValue.requireErr_bounds m fun _ _ low => rel_iff.mpr (.first (rel_iff.mpr (.first low)))

/-- **`revert f(as);` at the same value**, likewise. -/
theorem revertErr [FreshNames] {O : RawExpr → RawExpr → Prop} {B q : Call → ElabScope → Nat}
    [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]
    (out : OutputsWithin O (knotWith (weightedRank C (nest (nest (entryValue r (final K .leading)) B) q)) C))
    (m : ∀ sc, Meets O r (final K .leading) sc (costs K .leading sc) (costs K .leading sc)) :
    RevertErrorBounds C O (nest (nest (entryValue r (final K .leading)) B) q) :=
  EntryStatementValue.revertErr_bounds out (fun sc => ⟨_, _, m sc⟩)
    fun _ _ _ _ low => rel_iff.mpr (.first (rel_iff.mpr (.first low)))
end Solidity.ElabKnotLaws.RankClosed.EntryTryPaid
