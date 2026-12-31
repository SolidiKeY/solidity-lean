import Solidity.Correctness.Elab.KnotStable.RankClosed.CallTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementCore
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopLowerReserve
import Solidity.Syntax.Elab.Surface.PlainRun

/-!
# The call level on the statement arm

At a base `t` that follows `refined C` (`CallTrailing.Follows`), which requests of a statement drop in `last C t`,
and which do not since their level is higher. That outputs do not raise the tally is a hypothesis: `Outputs`, or
`keep`, which `requests_paid` asks at every number of parameters. That they hold for a knot is not shown.

* **Call statements**: `named_comparisons` and `computed_comparisons` have every field, under the original guards;
  `argument`, `lateCopy` and `modular` are new, also where a pass makes an argument heavier (`arguments_last`).
  The computed callee assumes `WithinV2` at `last C t`.
* **Drops for every statement**: a statement in a block (`nested_last`), one of a rewritten `unchecked` block
  (`unchecked_last`), and the requests of an expression that is no higher and costs less (`own_last`). The passes
  do not raise the level of an own expression (`own_level`) or of what a loop hoists, a joined invariant
  included (`hoists_level`).
* **Levels alone**: the statements that a source loop is lowered to, if no call statement is new (`loop_level`);
  the assignment of `x op= e;` (`compound_level`); the calls that initializers, assignments, storage results and
  push receivers keep (`retained_tally`), and what is below them, if the passes do not write the callee
  (`retained_level`); holders, reverts and decode checks (`operand_level`); the `try` of an external call
  (`external_level`). `CallTrailing.transfer` turns a drop of `t` into one of `last C t` there, if `refined C`
  does not rise, which is not shown for these.
* **Levels that rise**: `requests_rise`, at simple instances of `try`, a send of all the gas, `push` with an
  operator in `unchecked`, and `require` with an undeclared error. There `last C t` **does not drop, for any
  such** `t` (`rises`), so an earlier component must. `requests_paid` bounds the first three by terms that a
  level could add at these statements; whether the other drops survive that is not shown.

Not treated: `kept` in `loop_level` (`StatementLoopLowerReserve.lowers_roots` has it for `DispatchReserve.roots`,
which differ from `calls` at `push`, `pop` and `transfer`), the passes on custom-error arguments, tuple encodings,
the generated statements of `pop`, empty `push` and slices, and the drops of `t`. `Solidity.Goals.elabKernelTotal`
stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement
open Semantics ElabV2 ElabV3 ElabAgree RankPotential FreshCallValue CallTrailing
open HoistCallTailDecreases (Requests Output)
open StmtDecreases (loopHoists LoopPrepared Lowers sourceLoop)
open LoopPreparationPeak (Keeps bytesPure_keep fnPure_keep)
open LoopCodings (most_le)
/-- Read private names of another module, instead of copying them. -/
local elab "private_names " m:ident n:ident ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit id.getId (Lean.mkPrivateNameCore m.getId (n.getId ++ id.getId))) ++ s.openDecls }
private_names Solidity.Correctness.Elab.KnotStable.RankClosed.CallTrailing Solidity.ElabKnotLaws.RankClosed.CallTrailing
  tallies_le tally_mem fold_le constructors casts functions bytesTerms order_keep fuel_keep node_keep narrow_keep
  computed_image tower_high literal_tally maps
private_names Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPreparationPeak
  Solidity.ElabKnotLaws.RankClosed.LoopPreparationPeak mapExprs_own bytesStmt_own
private_names Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentCharges
  Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges uncheck_peaks
variable {C : Contract} {M : Nat} {sc sc' : ElabScope} {i j : Call} {e x : RawExpr} {f : String}
  {as bs : List RawExpr} {s s' u : RawStmt} {ss bodies : List RawStmt} {t : Call → ElabScope → Nat}
  {R : RawExpr → RawExpr → Prop} {n : Nat}

private theorem half {m : Nat} : m ≤ n / 2 ↔ 2 * m ≤ n := by omega
/-- An output, or a name that stands for it, keeps the tally. -/
private theorem output_le (keep : ∀ a b, R a b → tally C M b ≤ tally C M a) (h : Output R e x) :
    tally C M x ≤ tally C M e := by
  rcases h with ⟨z, rfl⟩ | h <;> first | exact Nat.zero_le _ | exact keep _ _ h
/-! ## The remaining fields of the two call statements -/
/-- **Below a call statement drop the requests of every argument of an image of its call**, and the copy
that the source order runs last. An argument may weigh more than the ones that were written. -/
theorem arguments_last (base : Follows C t) (out : Outputs C R sc)
    (img : Image C (params sc) 2112 (called e as) (.call f bs)) :
    (∀ a ∈ bs, ∀ i, Requests C R a i → Below C t e as sc i) ∧
      ∀ T y z, Below C t e as sc (.stmt (.declMemory T y (some (.name z)))) := by
  have weighs : 16 + weights C bs ≤ weight C (.call f bs) := by
    have := unit_le_reserve (C := C) f bs.length
    rw [call_weight]; unfold unit at this; omega
  refine ⟨fun a ha i h => falls base img ?_ ?_, fun T y z => falls base img ?_ ?_⟩
  · refine Nat.le_trans (requests_level out.tally h) (Nat.mul_le_mul_left 2 ?_)
    exact Nat.le_trans (tally_mem ha) (by simp only [tally]; omega)
  · have := (ReceiverPush.request_cost (sc := sc) (TailLexLift.requests_mono out.within h)).1
    have := hoistCost_le (C := C) a; have := weight_le_weights (C := C) ha; omega
  · simp [level, RawStmt.flatMapDeep_eq, RawStmt.blocks, top, RawStmt.exprs, tallies, tally]
  · have : potential C (.stmt (.declMemory T y (some (.name z)))) sc = 2 := rfl; omega
section Fields
variable [FreshNames] {Γ : ECtx}
/-- **All fields of the comparisons of a named call statement** hold at `last C t`. -/
theorem named_comparisons (base : Follows C t) (out : Outputs C R sc) :
    StatementNamedCallGeneralOrder.Comparisons C R (last C t) f as sc Γ where
  discard := (named_last base out).1
  builtin _ prep _ _ := ((named_last base out).2 _ prep).1
  modular op a b k prep _ _ mod i h := by
    refine requested base out ((named_image prep).trans (l := 1) ⟨?_, ?_⟩) h
    · have : 0 < ElabCallHeight.cost f := by unfold ElabCallHeight.cost; split <;> (try split) <;> omega
      simp only [ElabCallHeight.height, ElabCallHeight.heights]; omega
    · simp only [tally, tallies]; omega
  argument _ prep _ := (arguments_last (e := .name f) base out (named_image prep)).1
  lateCopy _ prep _ _ _ := (arguments_last (e := .name f) base out (named_image prep)).2
  ordinary _ prep _ _ _ ready few := ((named_last base out).2 _ prep).2 _ ready few _ _ _ _ _ _
  constructor _ prep _ made _ _ ready few := by
    subst made; exact ((named_last base out).2 _ prep).2 _ ready few _ _ _ _ _ _
/-- **All fields of the comparisons of a computed callee**, where the knot that these comparisons measure
returns only outputs in `R`. -/
theorem computed_comparisons (base : Follows C t) (out : Outputs C R sc)
    (within : AnyHoistV2.WithinV2 C R (last C t)) (name : ∀ g, e ≠ .name g) :
    StatementComputedCallGeneralOrder.Comparisons C R (last C t) (.call e as) sc Γ where
  builtin _ _ prep x hx i h _ _ _ _ _ := (computed_last base out name).1 _ _ prep x hx i h
  argument _ _ prep a ha i h _ _ _ _ _ :=
    (arguments_last base out ((computed_image name prep).2 _ _ rfl rfl)).1 a ha i h
  lateCopy _ _ prep T y z _ _ _ _ _ :=
    (arguments_last base out ((computed_image name prep).2 _ _ rfl rfl)).2 T y z
  dispatch _ _ prep st memo P actual next nextMemo run := by
    have outputs e sc st m o st' m' run := within e sc o ⟨st, m, st', m', run⟩
    exact (computed_last base out name).2 _ _ prep _
      (HoistCallTailDecreases.prepared_of_outputs outputs _ _ _ _ _ _ _ _ _ run)
      (HoistCallTailDecreases.prepared_length _ _ _ _ _ _ _ _ _ _ run) _ _ _ _ _ _
end Fields
/-! ## The level, by the expressions and the calls of a statement -/
/-- The call that a call statement makes; no other statement makes one here. -/
def calls : RawStmt → List RawExpr
  | .call e as => [called e as]
  | _ => []
/-- What holds at any depth, by the statement's own list and its blocks. -/
private theorem deep_iff {α : Type} {x : RawStmt → List α} {P : α → Prop} : (∀ a ∈ s.flatMapDeep x, P a) ↔
    (∀ a ∈ x s, P a) ∧ ∀ b ∈ s.blocks, ∀ u ∈ b, ∀ a ∈ u.flatMapDeep x, P a := by
  rw [RawStmt.flatMapDeep_eq]; simp only [List.mem_append, List.mem_flatMap]; grind
/-- The level, by the statement's own expressions and call and its blocks. -/
private theorem level_le : level C M (.stmt s) ≤ n ↔ (∀ a ∈ s.exprs, 2 * tally C M a ≤ n) ∧
    (∀ a ∈ calls s, 2 * tally C M a + 1 ≤ n) ∧ ∀ b ∈ s.blocks, ∀ u ∈ b, level C M (.stmt u) ≤ n := by
  have split : level C M (.stmt s) ≤ n ↔ top C M s ≤ n ∧ ∀ b ∈ s.blocks, ∀ u ∈ b, level C M (.stmt u) ≤ n := by
    simp only [level, fold_le]; rw [deep_iff]; simp only [List.mem_singleton, forall_eq]
  constructor
  · intro h
    refine ⟨fun a ha => Nat.le_trans ((statement_level s).1 a ha) h, fun a ha => ?_, (split.mp h).2⟩
    cases s <;> simp only [calls, List.not_mem_nil, List.mem_singleton] at ha
    subst ha; exact (split.mp h).1
  · rintro ⟨own, call, deep⟩
    refine split.mpr ⟨?_, deep⟩
    cases s
    case call e as => exact call _ (.head _)
    all_goals
      have : tallies C M _ ≤ n / 2 := tallies_le.2 fun a ha => by have := own a ha; omega
      simp only [top]; omega
private theorem level_flat (flat : s.blocks = []) : level C M (.stmt s) ≤ n ↔
    (∀ a ∈ s.exprs, 2 * tally C M a ≤ n) ∧ ∀ a ∈ calls s, 2 * tally C M a + 1 ≤ n := by
  rw [level_le, flat]; simp only [List.not_mem_nil, false_implies, implies_true, and_true]
/-- The level, by every expression and every call at any depth. -/
private theorem level_iff (s : RawStmt) : level C M (.stmt s) ≤ n ↔
    (∀ a ∈ s.flatMapDeep RawStmt.exprs, 2 * tally C M a ≤ n) ∧
      ∀ a ∈ s.flatMapDeep calls, 2 * tally C M a + 1 ≤ n := by
  have ih : ∀ b ∈ s.blocks, ∀ u ∈ b, _ := fun b hb u hu => level_iff u
  rw [level_le, deep_iff, deep_iff (x := calls)]; grind
termination_by s
decreasing_by exact SurfacePlainRun.sizeOf_blocks hb hu
/-- The peak of the expressions, by every expression at any depth. -/
private theorem peak_iff {g : RawExpr → Nat} (s : RawStmt) :
    LoopCodings.peak g s ≤ n ↔ ∀ a ∈ s.flatMapDeep RawStmt.exprs, g a ≤ n := by
  have ih : ∀ b ∈ s.blocks, ∀ u ∈ b, _ := fun b hb u hu => peak_iff (g := g) u
  rw [LoopCodings.peak_le, deep_iff]; simp only [LoopCodings.peaks_le]; grind
termination_by s
decreasing_by exact SurfacePlainRun.sizeOf_blocks hb hu
/-- A drop of `refined C` is one of `last C t` where the level does not rise. -/
private theorem of_refined (base : Follows C t) (low : refined C i sc < refined C j sc')
    (lev : level C (params sc) i ≤ level C (params sc') j) : last C t i sc < last C t j sc' :=
  transfer base (base _ _ _ _ low) (Nat.le_of_lt low) lev
/-- **A statement in a block** of any statement drops, at every reader with the same functions: the
fields `block`, `checked`, `branch` and `body`, and the clauses of `try`. -/
theorem nested_last (base : Follows C t) (same : sc'.funs = sc.funs) {b : List RawStmt}
    (hb : b ∈ s.blocks) (hu : u ∈ b) : last C t (.stmt u) sc' < last C t (.stmt s) sc := by
  refine of_refined base (RefinedPotential.transfer_stmt (by cases s <;> first | rfl | cases hb) ?_) ?_
  · exact Nat.lt_of_le_of_lt (Nat.le_of_eq (stmtCost_scope sc sc' same u)) (stmtCost_child hb hu)
  · rw [show params sc' = params sc by simp only [params, same]]; exact (statement_level s).2 b hb u hu
/-! ## `unchecked` -/
private theorem uncheck_keep : Keeps (tally C M) RawExpr.uncheck := by
  intro e out run
  refine fuel_keep (fun a b hab => ?_) _ e out run
  obtain ⟨mid, hm, hab⟩ := bind_ok hab
  have fold : tally C M mid ≤ tally C M a := by
    rcases ElabHoist.foldConst_same_or_lit a mid hm with rfl | lit
    · exact Nat.le_refl _
    · unfold RawExpr.isLit at lit; split at lit <;> first | exact Nat.zero_le _ | cases lit
  cases mid <;> simp only [] at hab <;> cases hab <;> simpa only [tally] using fold
private theorem uncheck_name {g : String} (h : RawExpr.uncheck (.name g) = .ok e) : e = .name g := by
  rw [RawExpr.uncheck, RawExpr.mapM, RawExpr.fuel, ← Nat.add_assoc, Nat.add_right_comm] at h
  simp only [RawExpr.mapMFuel, RawExpr.foldConst, RawExpr.constRat?] at h; cases h; rfl
/-- The call of a call statement, where its callee and its arguments are rewritten. -/
private theorem called_le {e' : RawExpr} (he : tally C M e' ≤ tally C M e)
    (ha : tallies C M bs ≤ tallies C M as ∧ bs.length = as.length) (name : ∀ g, e = .name g → e' = .name g) :
    tally C M (called e' bs) ≤ tally C M (called e as) := by
  cases e
  case name g => cases name g rfl; simp only [called, tally, ha.2]; omega
  all_goals
    cases e' <;> simp only [called, tally, tallies, count_self, List.length_cons] at * <;>
      first | omega | (rename_i g; have := count_le g bs.length; omega)
attribute [local irreducible] RawExpr.uncheck in
/-- The rewrite of one statement does not raise the tally of its call. -/
private theorem uncheck_calls : RaisedStatementCore.Keeps (2 * tally C M · + 1) calls := by
  intro s s' run; cases s <;> try cases ‹OFMode›
  all_goals
    rw [uncheckStmts.eq_def] at run; simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
    first | (cases run; done) | (
         repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)
         cases run)
  all_goals first
    | exact Nat.le_refl _
    | (have := called_le (C := C) (M := M) (uncheck_keep _ _ ‹_›) (maps ‹_› fun a _ b => uncheck_keep a b)
         fun g h => by subst h; exact uncheck_name ‹_›
       simp only [calls, LoopCodings.most]; omega)
/-- **`unchecked`**: a statement of a rewritten block drops, where its rewrite succeeds. -/
theorem unchecked_last (base : Follows C t) (run : uncheckStmts ss = .ok bodies) (hu : u ∈ bodies) :
    last C t (.stmt u) {sc with unchecked := true, top := false} < last C t (.stmt (.unchecked ss)) sc := by
  refine of_refined base ((RefinedPotential.refined_scopeBounds C).1.unchecked ss bodies sc run u hu) ?_
  have deep := (level_iff (.unchecked ss)).mp (Nat.le_refl (level C (params sc) (.stmt (.unchecked ss))))
  have low := uncheck_peaks (g := (2 * tally C (params sc) ·)) (fun a b h => Nat.mul_le_mul_left 2
    (uncheck_keep a b h)) rfl _ ss rfl _ run (LoopCodings.peaks_le.mpr fun v hv => (peak_iff v).mpr
      ((level_iff v).mp ((statement_level (.unchecked ss)).2 _ (.head _) v hv)).1)
  exact (level_iff u).mpr ⟨(peak_iff u).mp (LoopCodings.peaks_le.mp low u hu),
    most_le.mp (RaisedStatementCore.uncheck_deep uncheck_calls ss bodies run (fun v hv => Nat.le_trans
      (RaisedStatementCore.nested_deep (s := .unchecked ss) (.head _) hv) (most_le.mpr deep.2)) u hu)⟩
/-- **The requests of an expression** `e` that is no higher than the statement drop, where hoisting `e` costs less
than the statement: `own_level` gives the first for own expressions and their parts, `hoists_level` for loops.
The statement calls no `#callValue`, as a statement or as an initializer. -/
theorem own_last (base : Follows C t) (out : Outputs C R sc) (h : Requests C R e i)
    (lev : 2 * tally C (params sc) e ≤ level C (params sc) (.stmt s))
    (other : selfCall? s = none) (cheap : hoistCost C e < stmtCost C sc s) :
    last C t i sc < last C t (.stmt s) sc :=
  of_refined base (RefinedPotential.transfer_stmt other (Nat.lt_of_le_of_lt
    (ReceiverPush.request_cost (TailLexLift.requests_mono out.within h)).1 cheap))
    (Nat.le_trans (requests_level out.tally h) lev)
/-! ## The passes, the own requests and loops -/
/-- **What a lowered loop hoists** is no higher than its condition and clauses: the conjunction of the
invariants, the components of the variant and the quantified clauses. -/
theorem loopHoists_tally (a : RawLoopSpec) (c : RawExpr) (low : ∀ x ∈ a.exprs ++ [c], tally C M x ≤ n) :
    ∀ x ∈ loopHoists a c, tally C M x ≤ n := by
  have joined {es : List RawExpr} {c : RawExpr} (hc : tally C M c ≤ n) (h : ∀ x ∈ es, tally C M x ≤ n) :
      tally C M (RawExpr.andAll es c) ≤ n := by
    induction es with
    | nil => exact hc
    | cons y ys ih =>
      have := h y (.head _); have := ih fun x hx => h x (.tail _ hx)
      simp only [RawExpr.andAll, List.foldr_cons, tally] at *; omega
  simp only [RawLoopSpec.exprs, List.mem_append, List.mem_singleton, List.mem_flatMap] at low
  have invariant : ∀ y ∈ (StmtDecreases.loopNormal a).inv, tally C M y ≤ n := by
    unfold StmtDecreases.loopNormal; split; · intro y hy; cases List.mem_singleton.mp hy; exact Nat.zero_le _
    · exact fun y hy => low y (by simp [hy])
  have rest : (StmtDecreases.loopNormal a).dec = a.dec ∧ (StmtDecreases.loopNormal a).qinv = a.qinv := by
    unfold StmtDecreases.loopNormal; split <;> exact ⟨rfl, rfl⟩
  intro x hx
  simp only [loopHoists, StmtDecreases.clauseHoists, rest, List.mem_cons, List.mem_append, List.mem_flatMap] at hx
  rcases hx with rfl | hx | hx | hx
  · exact low _ (.inr rfl)
  · split at hx
    · cases hx
    · rename_i y ys eq
      cases List.mem_singleton.mp hx; rw [eq] at invariant
      refine joined (invariant _ ?_) fun x hx => invariant x (List.dropLast_subset _ hx)
      rw [List.getLast?_eq_getLast (List.cons_ne_nil y ys)]; exact List.getLast_mem _
  · split at hx
    · exact Nat.le_trans (tally_mem hx) (low (.tuple _) (by simp_all))
    · exact low x (by simp_all)
  · exact low x (by simp_all)
section Passes
variable [FreshNames] {Γ : ECtx}
/-- **Three passes keep the tally** of every own expression below a bound, and so does the fourth. -/
theorem passes_tally (low : ∀ a ∈ s.exprs, tally C (params sc) a ≤ n) :
    (LoopPrepared C sc Γ s s' → ∀ a ∈ s'.exprs, tally C (params sc) a ≤ n) ∧
      (StmtDecreases.Prepared C sc Γ s s' → ∀ a ∈ s'.exprs, tally C (params sc) a ≤ n) := by
  have three {s'} : LoopPrepared C sc Γ s s' → ∀ a ∈ s'.exprs, tally C (params sc) a ≤ n :=
    fun ⟨_, _, h₁, h₂, h₃⟩ a ha => bytesStmt_own casts (bytesPure_keep constructors casts bytesTerms) _ _ h₃ a ha _
      (mapExprs_own (fnPure_keep constructors casts functions) h₂ (mapExprs_own order_keep h₁ low))
  exact ⟨three, fun ⟨_, _, _, h₁, h₂, h₃, h₄⟩ =>
    mapExprs_own (narrow_keep sc.unchecked) h₄ (three ⟨_, _, h₁, h₂, h₃⟩)⟩
/-- **A prepared own expression is no higher than the statement as it was written.** -/
theorem own_level (prep : StmtDecreases.Prepared C sc Γ s s') (hx : x ∈ s'.exprs) :
    2 * tally C (params sc) x ≤ level C (params sc) (.stmt s) := by
  exact half.mp ((passes_tally fun a ha => half.mpr ((statement_level s).1 a ha)).2 prep x hx)
/-- **What a prepared loop hoists** at its lowering is no higher than the loop as it was written. -/
theorem hoists_level {a a' : RawLoopSpec} {c c' : RawExpr} (prep : StmtDecreases.Prepared C sc Γ (.loop a c ss)
    (.loop a' c' ss)) (h : e ∈ loopHoists a' c') :
    2 * tally C (params sc) e ≤ level C (params sc) (.stmt (.loop a c ss)) :=
  half.mp (loopHoists_tally a' c' (fun _ hx => half.mpr (own_level prep hx)) e h)
/-- **From a source loop to a statement that it is lowered to** the level does not rise, after the passes that
prepare the loop, if no call statement is new (`kept`). The flags of the lowering cost nothing. -/
theorem loop_level (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss)
    (kept : ∀ u ∈ ss, ∀ r ∈ u.flatMapDeep calls, r ∈ s'.flatMapDeep calls) :
    ∀ u ∈ ss, level C (params sc) (.stmt u) ≤ level C (params sc) (.stmt s) := by
  have top := level_le.mp (Nat.le_refl (level C (params sc) (.stmt s)))
  have blocks : s'.blocks = s.blocks := by
    obtain ⟨_, _, h₁, h₂, h₃⟩ := prep
    rw [RawStmt.bytesStmt_blocks C Γ _ _ h₃, RawStmt.mapExprsM_blocks _ _ _ h₂, RawStmt.mapExprsM_blocks _ _ _ h₁]
  have loop := StatementLoopLowerReserve.prepared_loop source prep
  have prepared : level C (params sc) (.stmt s') ≤ level C (params sc) (.stmt s) := by
    refine level_le.mpr ⟨fun a ha => ?_, by cases s' <;> simp_all [sourceLoop, calls], blocks ▸ top.2.2⟩
    exact half.mp ((passes_tally fun a ha => half.mpr (top.1 a ha)).1 prep a ha)
  have terms : LoopCodings.LoweringTerms (tally C (params sc)) := by constructor <;> intros <;> simp [tally]
  have deep := (level_iff s').mp prepared
  intro u hu
  refine (level_iff u).mpr ⟨fun a ha => ?_, fun a ha => deep.2 a (kept u hu a ha)⟩
  exact half.mp ((peak_iff u).mp (Nat.le_trans (LoopCodings.lowers_peak terms low u hu)
    ((peak_iff s').mpr fun a ha => half.mpr (deep.1 a ha))) a ha)
/-- **The assignment that a compound assignment becomes** is no higher than the statement as it was written. -/
theorem compound_level (out : Outputs C R sc) {op : BinOp} {l r l' r' l₂ r₂ : RawExpr} {Γ' : ECtx}
    (prep : StmtDecreases.Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r')) (left : R l' l₂)
    (right : Output R r' r₂) (wrap : narrowWrapNode C sc.unchecked Γ' (.binop op l₂ r₂) = .ok e) :
    level C (params sc) (.stmt (.assign l₂ e)) ≤ level C (params sc) (.stmt (.opAssign op l r)) := by
  have hl := own_level prep (.head _); have hr := own_level prep (.tail _ (.head _))
  have := out.tally _ _ left; have := output_le out.tally right
  have := node_keep (M := params sc) sc.unchecked _ _ wrap
  rw [level_flat rfl]; simp only [tally] at this; simp [calls, RawStmt.exprs]; omega
end Passes
/-! ## The calls that a statement requests -/
/-- **The remaining call of an initializer, an assignment, a push receiver or a storage result** has no
larger tally than the expression `r` that it comes from. -/
theorem retained_tally (keep : ∀ a b, R a b → tally C M b ≤ tally C M a) {r b b' : RawExpr} :
    (StmtDecreases.Left R r (.call f as) → tally C M (.call f as) ≤ tally C M r) ∧
      (StatementStorageInitGeneralOrder.ResultCall R sc r f as → tally C M (.call f as) ≤ tally C M r) ∧
      (ReceiverPushDecreases.Received R b r f as b' →
        tally C M (.call f as) ≤ tally C M r ∧ tally C M b' ≤ tally C M b) := by
  have ready {args as : List RawExpr} {f : String} (prep : HoistCallTailDecreases.Prepared R args as)
      (few : as.length ≤ args.length) : tally C M (.call f as) ≤ tally C M (.call f args) := by
    have := count_mono (f := f) few
    have : tallies C M as ≤ tallies C M args := tallies_le.2 fun b hb => by
      rcases prep b hb with h | ⟨a, ha, h⟩ <;>
        first | exact tally_mem h | exact Nat.le_trans (output_le keep h) (tally_mem ha)
    simp only [tally]; omega
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨_, h⟩ | h | ⟨g, args, as', rfl, eq, prep, few⟩) <;>
      first | exact keep _ _ h | cases h | (cases eq; exact ready prep few)
  · rintro (⟨_, h⟩ | ⟨_, _, prep, few⟩) <;> first | exact keep _ _ h | exact ready prep few
  · rintro (⟨same, prep⟩ | ⟨_, h, h'⟩) <;> first
      | exact ⟨ready prep (Nat.le_of_eq same), Nat.le_refl _⟩ | exact ⟨keep _ _ h, keep _ _ h'⟩
/-- **The calls below a retained call** `f(as)`: its `.callRet`, the captures of its dispatch and the chain of
candidates are no higher than the call, where the passes do not write `f`. A written name is not counted. -/
theorem retained_level (free : ¬ TryPushCodings.Written f) :
    StmtDecreases.CallBelow C sc f as fun i => level C M i ≤ 2 * tally C M (.call f as) := by
  have parts {h : RawExpr} {rest : List RawExpr} (callee : HoistCallTailDecreases.Callee sc f as h rest) :
      (∀ x, (x = h ∨ x ∈ rest ∨ ∃ z, x = .name z) → tally C M x ≤ tallies C M as) ∧
        rest.length + 1 ≤ count f as.length := by
    have : tally C M h ≤ tallies C M as ∧ tallies C M rest ≤ tallies C M as ∧ rest.length + 1 ≤ count f as.length := by
      rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · simp only [tallies, count_self, List.length_cons]; omega
      · simp only [tally, count, if_neg free]; omega
    refine ⟨?_, this.2.2⟩
    rintro x (rfl | hx | ⟨z, rfl⟩) <;> first
      | exact this.1 | exact Nat.zero_le _ | exact Nat.le_trans (tally_mem hx) this.2.1
  refine ⟨fun _ _ => Nat.le_refl _, fun h rest callee T y e s he hs => ?_,
    fun h rest callee tag dst fail ys cands ht len fits known hf => ?_⟩
  · have low := (parts callee).1 e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      (rw [level_flat rfl]; simp [calls, RawStmt.exprs, tally]; try omega)
  · have low := (parts callee).1 tag ht; have many := (parts callee).2
    have names : tallies C M (ys.map .name) = 0 := Nat.le_zero.mp (tallies_le.2 (by simp [tally]))
    clear fits known; induction cands with
    | nil =>
      simp only [CallArm.memoryChain, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl <;> simp [level_flat, calls, RawStmt.exprs, RawStmt.blocks, literal_tally]
    | cons c cands ih =>
      show level C M (.stmt (.ite (.binop .eqB tag (.num c.2)) [.assign (.name dst) (.call c.1 (ys.map .name))]
        [CallArm.memoryChain tag dst (ys.map .name) fail cands])) ≤ _
      have := count_le c.1 ys.length; rw [level_le]
      simp only [level_flat, calls, RawStmt.exprs, RawStmt.blocks, tally, names, List.length_map, List.forall_mem_cons,
        List.not_mem_nil, false_implies, implies_true, and_true, true_and]
      simp only [tally] at ih; omega
/-- **Generated statements around an operand** `e` are no higher than its hoist: its holder, the write of `send`,
and the reverts that read it. A binder without data and the decode checks of `try` have level 0. -/
theorem operand_level (e : RawExpr) {b : Bool} {T : RawTy} {y : String} :
    (∀ s ∈ [.assign e (.bool b), .declMemory T y (some e), .revertReason e, .revertRaw e],
      level C M (.stmt s) ≤ level C M (.hoist e)) ∧ level C M (.stmt (.declMemory T y none)) = 0 ∧
      ∀ rets s, TryDecreases.DecodeCheck rets s → level C M (.stmt s) = 0 := by
  refine ⟨?_, Nat.le_zero.mp ((level_flat rfl).mpr (by simp [calls, RawStmt.exprs])), fun rets s h => ?_⟩
  · rw [show level C M (.hoist e) = 2 * tally C M e from rfl]
    simp [level_flat, RawStmt.blocks, calls, RawStmt.exprs, tally]
  · refine Nat.le_zero.mp ((level_flat (by cases h <;> rfl)).mpr ?_)
    cases h <;> (try unfold inTyCond; split) <;> simp [calls, RawStmt.exprs, tally]
/-- **The external call** `e.g(as)` is no lower than the `try` with reverting clauses that is written for it. -/
theorem external_level (rets : List (RawTy × String)) (res : Option (Var × PrimTy)) (w : Nat) (tg c rn sf : Bool) :
    level C M (.stmt (.tryCall e f as rets [] [.revert] none [.revert] [.revert])) ≤
      level C M (.callRet callValueName (.field e f :: as) res w tg c rn sf) := by
  rw [level_le]; simp only [level_flat, calls, RawStmt.exprs, RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  simp only [level, tally, tallies]
  exact ⟨by omega, fun a ha => by have := tally_mem (C := C) (M := M) ha; omega⟩
/-! ## Where the level rises -/
/-- **A request of a higher level is above the statement** in `last C t`, whatever `t` is, if the statement
costs no more than the bound `grown` on the request. So `last C t` does not drop there. -/
theorem rises (base : Follows C t) (up : level C (params sc) j < level C (params sc') i)
    (cheap : refined C j sc ≤ grown C (level C (params sc) j) (refined C i sc')) :
    last C t j sc < last C t i sc' := by
  obtain ⟨k, hk⟩ : ∃ k, level C (params sc') i = k + 1 := ⟨level C (params sc') i - 1, by omega⟩
  have more : grown C (level C (params sc) j) (refined C i sc') ≤ grown C k (refined C i sc') :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have first : t j sc < t (.hoist (tower (grown C k (refined C i sc')))) { funs := [] } :=
    base _ _ _ _ (by rw [tower_high]; omega)
  have := charge_mono base (show level C (params sc) j ≤ k by omega) (Nat.le_trans cheap more)
  unfold last; rw [hk]; show _ < _ + (_ + _); omega
/-- The statements below cost next to nothing, and `grown` is large at every level and cost. -/
private theorem cheap {m : Nat} (h : refined C j sc ≤ 100) {k : Nat} : refined C j sc ≤ grown C k m :=
  Nat.le_trans h (Nat.le_trans (show 100 ≤ 4 * (28 * (2112 * 18)) by decide)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))))
/-- **Four requests of a higher level**, without the guards of their sites, each above its statement in `last C t`:
* the self call of `try this.g() {} catch {}`, as in the field `attempt` of `TryDecreases.TryBoundsV2`;
* the `receive` call of a send of all the gas, at a literal amount and any value (`StatementClosed.Own.sendBody`);
* the push of `x.push() op= m;` and `x.push()++;` in an `unchecked` scope (`Own.pushOpAssign`, `Own.pushIncDec`);
* the hoist of `g()` from `require(true, g());`, whose reason it is where `g` is no declared error.
In the first and the last, the passes must not write `g`: a written name is not counted. -/
theorem requests_rise (base : Follows C t) (g : String) (free : ¬ TryPushCodings.Written g) :
    (∀ tg, last C t (.stmt (Try.bare (.env .selfAddress) g [] [])) sc <
      last C t (.callRet g [] none 256 tg false false true) sc) ∧
    (∀ y z m v d, last C t (.stmt (.send none (.name y) (.name z) (.num m) true)) sc <
      last C t (.callRet "receive" [v] none 256 true false false true) (StmtDecreases.receiveReader d sc)) ∧
    (∀ op y m b v, last C t (.stmt (.pushOpAssign op (.name y) (.num m))) sc <
      last C t (.stmt (.call (.field b "push") [v])) sc) ∧
    (∀ op y b v, last C t (.stmt (.pushIncDec op (.name y))) sc <
      last C t (.stmt (.call (.field b "push") [v])) sc) ∧
    last C t (.stmt (.requireErr (.bool true) g [])) sc < last C t (.hoist (.call g [])) sc := by
  have count_free {f : String} (h : ¬ TryPushCodings.Written f) (n : Nat) : count f n = n + 1 := if_neg h
  have receive : ¬ TryPushCodings.Written "receive" := RaisedEntry.unwritten rfl (by decide)
  have flat {s : RawStmt} {M : Nat} (own : ∀ a ∈ s.exprs, tally C M a = 0) (call : calls s = [])
      (none : ∀ b ∈ s.blocks, b = []) : level C M (.stmt s) = 0 :=
    Nat.le_zero.mp (level_le.mpr ⟨fun a ha => by rw [own a ha]; omega, by simp [call],
      fun b hb u hu => by rw [none b hb] at hu; cases hu⟩)
  refine ⟨fun tg => ?_, fun y z m v d => ?_, fun op y m b v => ?_, fun op y b v => ?_, ?_⟩ <;>
    refine rises base ?_ (cheap (by exact (by decide : 8 ≤ 100)))
  all_goals
    rw [flat (by simp [RawStmt.exprs, tally]) rfl (by simp [RawStmt.blocks])]
    try simp only [level_call]
    simp only [level, called, tally, tallies, count_self, count_free free, count_free receive,
      List.length_cons, List.length_nil]; omega
/-! ## What an additive change would have to pay -/
/-- The tally does not fall with the bound on the number of parameters. -/
private theorem tally_mono {M' : Nat} (h : M ≤ M') :
    (∀ e, tally C M e ≤ tally C M' e) ∧ ∀ as, tallies C M as ≤ tallies C M' as := by
  apply tally.mutual_induct <;> intros <;> simp only [tally, tallies] at * <;> try omega
  rename_i g ns as ih; have := count_mono (f := g) (show max M (C.structFields g).length ≤ max M' (C.structFields g).length by omega)
  omega
/-- **Bounds on the requests that rise at a `try`, a send and a push**, by expressions of the statement after the
passes: twice the tally of `g(args)`, of `receive(a)` at one parameter at least, and of `b.push(r)`, plus one. -/
theorem requests_paid (keep : ∀ M a b, R a b → tally C M b ≤ tally C M a) :
    (∀ g raw args tg, raw.length = args.length → (∀ a ∈ raw, TryDecreases.SimpleRaw a) →
      level C M (.callRet g raw none 256 tg false false true) ≤ 2 * tally C M (.call g args)) ∧
    (∀ a v d, R a v → level C (params (StmtDecreases.receiveReader d sc))
        (.callRet "receive" [v] none 256 true false false true) ≤
      2 * tally C (max (params sc) 1) (.call "receive" [a])) ∧
    ∀ op b r u, StmtDecreases.Pushes op b r u →
      level C M (.stmt u) ≤ 2 * tally C M (called (.field b "push") [r]) + 1 := by
  refine ⟨fun g raw args tg len simple => ?_, fun a v d h => ?_, fun op b r u h => ?_⟩
  · have : tallies C M raw = 0 := Nat.le_zero.mp (tallies_le.2 fun a ha => by
      have := simple a ha
      unfold TryDecreases.SimpleRaw at this; split at this <;> first | exact Nat.zero_le _ | cases this)
    simp only [level, tally, this, len]; omega
  · have := keep (params (StmtDecreases.receiveReader d sc)) a v h
    have few : params (StmtDecreases.receiveReader d sc) ≤ max (params sc) 1 := by
      refine fold_le.2 fun m hm => ?_
      simp only [StmtDecreases.receiveReader, List.map_map, List.mem_map, Function.comp] at hm
      obtain ⟨⟨g, e⟩, he, rfl⟩ := hm
      have := fold_le.1 (Nat.le_refl (params sc)) _ (List.mem_map_of_mem he)
      split <;> simp_all <;> omega
    have := (tally_mono (C := C) few).1 a
    simp only [level, tally, tallies, List.length_cons, List.length_nil]; omega
  · have cast (q : PrimTy) (n : Nat) : count (tyName q n) 1 = 0 := if_pos (.type q n)
    cases h with
    | capture q n y => simp [level_flat, calls, RawStmt.exprs, RawStmt.blocks, called, tally, tallies]; omega
    | push h =>
      rw [level_call]
      have operand {v} (h : StmtDecreases.Operand r v) : tally C M v ≤ tally C M r := by
        rcases h with ⟨q, n, rfl⟩ | ⟨y, rfl⟩ <;> simp [tally, tallies, cast]
      cases h <;> (try have := operand ‹_›) <;>
        simp only [called, tally, tallies, List.length_cons, List.length_nil] <;> omega
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.named_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms named_comparisons
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.computed_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms computed_comparisons
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.nested_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.unchecked_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.own_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.hoists_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hoists_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.loop_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.compound_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compound_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.retained_tally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms retained_tally
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.retained_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms retained_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.operand_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms operand_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.external_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms external_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.requests_rise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requests_rise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement.requests_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requests_paid
end Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement
