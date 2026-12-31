import Solidity.Correctness.Elab.KnotStable.RankClosed.CallTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementCore
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopLowerReserve
import Solidity.Syntax.Elab.Surface.PlainRun

/-! header -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement
open Semantics ElabV2 ElabV3 ElabAgree RankPotential FreshCallValue CallTrailing
open HoistCallTailDecreases (Requests Output)
open StmtDecreases (loopHoists LoopPrepared Lowers sourceLoop)
open LoopPreparationPeak (Keeps bytesPure_keep fnPure_keep)
open LoopCodings (most_le)

/-- Read private names of another module, instead of copying them. -/
local elab "private_names " m:ident n:ident ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit id.getId (Lean.mkPrivateNameCore m.getId (n.getId ++ .mkSimple id.getId.getString!))) ++ s.openDecls }
private_names Solidity.Correctness.Elab.KnotStable.RankClosed.CallTrailing Solidity.ElabKnotLaws.RankClosed.CallTrailing
  tallies_le tally_mem fold_le constructors casts functions bytesTerms order_keep fuel_keep node_keep narrow_keep
  computed_image tower_high literal_tally maps
private_names Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPreparationPeak
  Solidity.ElabKnotLaws.RankClosed.LoopPreparationPeak mapExprs_own bytesStmt_own

variable {C : Contract} {M : Nat} {sc sc' : ElabScope} {i j : Call} {e x : RawExpr} {f : String}
  {as bs : List RawExpr} {s s' u : RawStmt} {ss bodies : List RawStmt} {t : Call → ElabScope → Nat}
  {R : RawExpr → RawExpr → Prop} {n : Nat}

/-! ## The remaining fields of the two call statements -/

/-- **Below a call statement drop the requests of every argument of an image of its call**, and the copy
that the source order runs last. No argument has to weigh as little as the ones that were written. -/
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
  · have : potential C (.stmt (.declMemory T y (some (.name z)))) sc = 2 := rfl
    omega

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

/-- The level, by the statement's own expressions and call and its blocks. -/
private theorem level_le : level C M (.stmt s) ≤ n ↔ (∀ a ∈ s.exprs, 2 * tally C M a ≤ n) ∧
    (∀ a ∈ calls s, 2 * tally C M a + 1 ≤ n) ∧ ∀ b ∈ s.blocks, ∀ u ∈ b, level C M (.stmt u) ≤ n := by
  have split : level C M (.stmt s) ≤ n ↔ top C M s ≤ n ∧ ∀ b ∈ s.blocks, ∀ u ∈ b, level C M (.stmt u) ≤ n := by
    simp only [level]; rw [RawStmt.flatMapDeep_eq]
    simp only [fold_le, List.mem_append, List.mem_flatMap, List.mem_singleton]
    exact ⟨fun h => ⟨h _ (.inl rfl), fun b hb u hu a ha => h a (.inr ⟨b, hb, u, hu, ha⟩)⟩,
      fun ⟨h, h'⟩ a ha => ha.elim (· ▸ h) fun ⟨b, hb, u, hu, ha⟩ => h' b hb u hu a ha⟩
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
  rw [level_le, RawStmt.flatMapDeep_eq _ s, RawStmt.flatMapDeep_eq _ s]
  simp only [List.forall_mem_append, List.mem_flatMap]
  constructor
  · rintro ⟨own, call, deep⟩
    exact ⟨⟨own, fun a ⟨b, hb, u, hu, ha⟩ => ((ih b hb u hu).mp (deep b hb u hu)).1 a ha⟩, call,
      fun a ⟨b, hb, u, hu, ha⟩ => ((ih b hb u hu).mp (deep b hb u hu)).2 a ha⟩
  · rintro ⟨⟨own, deep⟩, call, deep'⟩
    exact ⟨own, call, fun b hb u hu => (ih b hb u hu).mpr
      ⟨fun a ha => deep a ⟨b, hb, u, hu, ha⟩, fun a ha => deep' a ⟨b, hb, u, hu, ha⟩⟩⟩
termination_by s
decreasing_by exact SurfacePlainRun.sizeOf_blocks hb hu

/-- The peak of the expressions, by every expression at any depth. -/
private theorem peak_iff {g : RawExpr → Nat} {s : RawStmt} :
    LoopCodings.peak g s ≤ n ↔ ∀ a ∈ s.flatMapDeep RawStmt.exprs, g a ≤ n := by
  have ih : ∀ b ∈ s.blocks, ∀ u ∈ b, _ := fun b hb u hu => peak_iff (g := g) (s := u)
  rw [LoopCodings.peak_le, RawStmt.flatMapDeep_eq]
  simp only [LoopCodings.peaks_le, List.forall_mem_append, List.mem_flatMap]
  exact and_congr_right' ⟨fun h a ⟨b, hb, u, hu, ha⟩ => (ih b hb u hu).mp (h b hb u hu) a ha,
    fun h b hb u hu => (ih b hb u hu).mpr fun a ha => h a ⟨b, hb, u, hu, ha⟩⟩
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
  · rw [show params sc' = params sc by simp only [params, same]]
    exact (statement_level s).2 b hb u hu

/-! ## `unchecked` -/

private theorem most_tally : LoopCodings.most (2 * tally C M ·) as = 2 * tallies C M as := by
  induction as <;> simp_all only [LoopCodings.most, tallies] <;> omega

private theorem tallies_append : tallies C M (as ++ bs) = max (tallies C M as) (tallies C M bs) := by
  induction as <;> simp_all only [List.nil_append, List.cons_append, tallies] <;> omega

private theorem uncheck_keep : Keeps (tally C M) RawExpr.uncheck := by
  intro e out run
  refine fuel_keep (fun a b hab => ?_) _ e out run
  obtain ⟨mid, hm, hab⟩ := bind_ok hab
  have fold : tally C M mid ≤ tally C M a := by
    rcases ElabHoist.foldConst_same_or_lit a mid hm with rfl | lit
    · exact Nat.le_refl _
    · unfold RawExpr.isLit at lit; split at lit <;> first | (simp only [tally]; omega) | cases lit
  cases mid <;> simp only [] at hab <;> cases hab <;> simpa only [tally] using fold

private theorem uncheck_name {g : String} (h : RawExpr.uncheck (.name g) = .ok e) : e = .name g := by
  rw [RawExpr.uncheck, RawExpr.mapM, RawExpr.fuel, ← Nat.add_assoc, Nat.add_right_comm] at h
  simp only [RawExpr.mapMFuel, RawExpr.foldConst, RawExpr.constRat?] at h; cases h; rfl

/-- The call of a call statement, where its callee and its arguments are rewritten. -/
private theorem called_le {e' : RawExpr} (he : tally C M e' ≤ tally C M e)
    (ha : tallies C M bs ≤ tallies C M as ∧ bs.length = as.length) (name : ∀ g, e = .name g → e' = .name g) :
    tally C M (called e' bs) ≤ tally C M (called e as) := by
  have low : (∀ g, e ≠ .name g) → tally C M (called e' bs) ≤ tally C M (called e as) := fun h => by
    rw [show called e as = .call callValueName (e :: as) by cases e <;> first | rfl | exact absurd rfl (h _)]
    cases e' <;> simp only [called, tally, tallies, count_self, List.length_cons] at *
    case name g => have := count_le g bs.length; omega
    all_goals omega
  cases e
  case name g => cases name g rfl; simp only [called, tally, ha.2]; omega
  all_goals exact low nofun

attribute [local irreducible] RawExpr.uncheck in
/-- The rewrite of one statement raises neither the tally of an own expression nor that of its call. -/
private theorem uncheck_own : RaisedStatementCore.Keeps (2 * tally C M ·) RawStmt.exprs ∧
    RaisedStatementCore.Keeps (2 * tally C M · + 1) calls := by
  have one (a b) (h : RawExpr.uncheck a = .ok b) : tally C M b ≤ tally C M a := uncheck_keep a b h
  have many {xs ys : List RawExpr} (h : xs.mapM RawExpr.uncheck = .ok ys) := maps h fun a _ b => one a b
  have option (o o' : Option RawExpr) (h : o.mapM RawExpr.uncheck = .ok o') :
      tallies C M o'.toList ≤ tallies C M o.toList := by
    cases o with
    | none => cases h; exact Nat.le_refl _
    | some a =>
      obtain ⟨b, hb, h⟩ := bind_ok h
      cases h; have := one a b hb; simp only [Option.toList, tallies]; omega
  have slots (os os' : List (Option RawExpr)) (h : os.mapM (fun x => x.mapM RawExpr.uncheck) = .ok os') :
      tallies C M (os'.filterMap id) ≤ tallies C M (os.filterMap id) := by
    induction os generalizing os' with
    | nil => cases h; exact Nat.le_refl _
    | cons o os ih =>
      rw [List.mapM_cons] at h
      obtain ⟨o', ho, h⟩ := bind_ok h; obtain ⟨os', hos, h⟩ := bind_ok h
      cases h
      have := option _ _ ho; have := ih _ hos
      cases o <;> cases o' <;> simp only [List.filterMap_cons, id, Option.toList, tallies] at * <;> omega
  constructor <;> intro s s' run <;> cases s <;> try cases ‹OFMode›
  all_goals
    rw [uncheckStmts.eq_def] at run
    simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
    first
      | (cases run; done)
      | (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)
         cases run)
  all_goals
    simp only [RawStmt.exprs, calls, most_tally, LoopCodings.most, tallies]
    first
      | exact Nat.le_refl _
      | (have := called_le (one _ _ ‹_›) (many ‹_›) fun g h => by subst h; exact uncheck_name ‹_›
         omega)
      | grind [tallies, tally, tallies_append]

/-- **`unchecked`**: a statement of a rewritten block drops, where its rewrite succeeds. -/
theorem unchecked_last (base : Follows C t) (run : uncheckStmts ss = .ok bodies) (hu : u ∈ bodies) :
    last C t (.stmt u) {sc with unchecked := true, top := false} < last C t (.stmt (.unchecked ss)) sc := by
  refine of_refined base ((RefinedPotential.refined_scopeBounds C).1.unchecked ss bodies sc run u hu) ?_
  have deep := (level_iff (.unchecked ss)).mp (Nat.le_refl (level C (params sc) (.stmt (.unchecked ss))))
  have keep {g : RawExpr → Nat} {x : RawStmt → List RawExpr} (own : RaisedStatementCore.Keeps g x)
      (h : ∀ a ∈ (RawStmt.unchecked ss).flatMapDeep x, g a ≤ level C (params sc) (.stmt (.unchecked ss))) :=
    most_le.mp (RaisedStatementCore.uncheck_deep own ss bodies run (fun v hv => Nat.le_trans
      (RaisedStatementCore.nested_deep (s := .unchecked ss) (.head _) hv) (most_le.mpr h)) u hu)
  exact (level_iff u).mpr ⟨keep uncheck_own.1 deep.1, keep uncheck_own.2 deep.2⟩

/-! ## The passes and the own requests -/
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
  have := (passes_tally (n := level C (params sc) (.stmt s) / 2) fun a ha => by
    have := (statement_level (C := C) (M := params sc) s).1 a ha; omega).2 prep x hx
  omega

/-- **The requests of a prepared own expression**, or of a part `e` of it, drop where hoisting `e` costs less
than the statement. The statement is no `#callValue` of an undeclared callee. -/
theorem own_last (base : Follows C t) (out : Outputs C R sc) (prep : StmtDecreases.Prepared C sc Γ s s')
    (hx : x ∈ s'.exprs) (part : tally C (params sc) e ≤ tally C (params sc) x) (h : Requests C R e i)
    (other : selfCall? s = none) (cheap : hoistCost C e < stmtCost C sc s) :
    last C t i sc < last C t (.stmt s) sc :=
  of_refined base (RefinedPotential.transfer_stmt other (Nat.lt_of_le_of_lt
    (ReceiverPush.request_cost (TailLexLift.requests_mono out.within h)).1 cheap))
    (Nat.le_trans (requests_level out.tally h) (Nat.le_trans (Nat.mul_le_mul_left 2 part) (own_level prep hx)))
end Passes

/-! ## Loops -/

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
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact low _ (.inr rfl)
  have invariant : ∀ y ∈ (StmtDecreases.loopNormal a).inv, tally C M y ≤ n := by
    unfold StmtDecreases.loopNormal; split
    · intro y hy; cases List.mem_singleton.mp hy; exact Nat.zero_le _
    · exact fun y hy => low y (by simp [hy])
  have rest : (StmtDecreases.loopNormal a).dec = a.dec ∧ (StmtDecreases.loopNormal a).qinv = a.qinv := by
    unfold StmtDecreases.loopNormal; split <;> exact ⟨rfl, rfl⟩
  simp only [StmtDecreases.clauseHoists, rest, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx | hx | hx
  · split at hx
    · cases hx
    · rename_i y ys eq
      cases List.mem_singleton.mp hx; rw [eq] at invariant
      refine joined (invariant _ ?_) fun x hx => invariant x (List.dropLast_subset _ hx)
      rw [List.getLast?_eq_getLast (List.cons_ne_nil y ys)]; exact List.getLast_mem _
  · split at hx
    · rename_i ds dec
      exact Nat.le_trans (tally_mem hx) (low (.tuple ds) (by simp [dec]))
    · exact low x (by simp_all)
  · exact low x (by simp_all)

/-! ### Lowering keeps the call statements

`StatementLoopLowerReserve.lowers_roots` follows the same walk for the list `DispatchReserve.roots`, which
is empty at `push`, `pop` and `transfer` and so does not determine `calls`. -/

/-- Every call that is made in the statements is in `xs`. -/
private def Made (xs : List RawExpr) (ss : List RawStmt) : Prop := ∀ s ∈ ss, ∀ r ∈ s.flatMapDeep calls, r ∈ xs

variable {xs : List RawExpr}
private theorem made_cons : Made xs (s :: ss) ↔
    (∀ r ∈ calls s, r ∈ xs) ∧ (∀ b ∈ s.blocks, Made xs b) ∧ Made xs ss := by
  simp only [Made, List.forall_mem_cons]
  rw [RawStmt.flatMapDeep_eq]; simp only [List.mem_append, List.mem_flatMap]; grind
private theorem made_append {ts : List RawStmt} : Made xs (ss ++ ts) ↔ Made xs ss ∧ Made xs ts :=
  List.forall_mem_append
private theorem made_nil : Made xs [] := nofun

section Lowering
variable [FreshNames]
private_names Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings
  Solidity.ElabKnotLaws.RankClosed.LoopCodings Lower.Obs obs_pure obs_bind obs_any obs_throw obs_outside

set_option hygiene false in
/-- What is generated is made of flags and of parts of the loop. -/
local macro "parts" : tactic => `(tactic| simp_all only [made_append, made_cons, made_nil, calls, RawStmt.blocks,
  RawStmt.declBool, RawStmt.setBool, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
  and_true, true_and, and_self])
/-- A lowered statement whose calls are all in `xs`. -/
private abbrev Fit (xs : List RawExpr) (x : LowerM (RawStmt × List Abrupt)) : Prop := Lower.Obs x fun out => Made xs [out.1]
set_option hygiene false in
/-- Follow a continuation to the calls of the one that `h` treats; what is generated makes no call. -/
local macro "walk " h:ident : tactic => `(tactic| repeat' first
  | (with_reducible apply $h <;> parts)
  | (with_reducible apply obs_pure; parts)
  | (with_reducible apply obs_any; intro _)
  | split
  | extract_lets)
set_option hygiene false in
/-- A continuation of `loopFinish`, by the next one. -/
local macro "join " j:ident h:ident : tactic => `(tactic| (intros; simp -zeta only [$j:ident]; walk $h))

private theorem made_finish {spec : RawLoopSpec} {c : RawExpr} {init upd : List RawStmt} (isDo : Bool)
    {body : LowerM (List RawStmt × List Abrupt)} (hi : Made xs init) (hu : Made xs upd)
    (hb : Lower.Obs body fun out => Made xs out.1) : Fit xs (LowerKernel.loopFinish spec c init upd isDo body) := by
  unfold LowerKernel.loopFinish
  with_reducible refine obs_any fun _ => obs_any fun _ => obs_bind hb fun out hbody => ?_
  split; simp only at hbody
  extract_lets _ before iter _ _ _ _ j2 j1 j0
  have h2 : ∀ a c h i y, Made xs a → Made xs i → Fit xs (j2 a c h i y) := by
    intro a c h i y ha hi; simp -zeta only [j2]; extract_lets j3
    have h3 : ∀ a c h y, Made xs a → Fit xs (j3 a c h y) := by
      intro a c h y ha; simp -zeta only [j3]
      with_reducible refine obs_any fun _ => ?_
      extract_lets _ j5 j4
      have h5 : ∀ a h y, Made xs a → Fit xs (j5 a h y) := by
        intro a h y ha; simp -zeta only [j5]; extract_lets _ w j7 j6
        have hw : Made xs [w] := by simp only [w]; parts
        clear_value w
        have h7 : ∀ a y, Made xs a → Fit xs (j7 a y) := by
          intro a y ha; simp -zeta only [j7]
          with_reducible refine obs_any fun _ => ?_
          extract_lets j9 j8
          have h9 : ∀ y, Fit xs (j9 y) := fun _ => obs_pure (by parts)
          clear_value j9
          have h8 : ∀ y, Fit xs (j8 y) := by join j8 h9
          clear_value j8; walk h8
        clear_value j7
        have h6 : ∀ a y, Made xs a → Fit xs (j6 a y) := by join j6 h7
        clear_value j6; walk h6
      clear_value j5
      have h4 : ∀ a h y, Made xs a → Fit xs (j4 a h y) := by join j4 h5
      clear_value j4; walk h4
    clear_value j3; walk h3
  clear_value j2
  have h1 : ∀ a c h i y, Made xs a → Made xs i → Fit xs (j1 a c h i y) := by join j1 h2
  clear_value j1
  have h0 : ∀ a c h i y, Made xs a → Made xs i → Fit xs (j0 a c h i y) := by join j0 h1
  clear_value j0
  simp only [before, iter]; walk h0

omit [FreshNames] in
private theorem made_parts (h : Made xs [s]) : Made xs (LowerKernel.loopParts s).2.2.1 ∧
    Made xs (LowerKernel.loopParts s).2.2.2.1 ∧ Made xs (LowerKernel.loopBody s) ∧
    Made xs [LowerKernel.loopRewrite s] := by
  simp only [LowerKernel.loopRewrite]
  cases s <;> simp only [LowerKernel.loopParts, LowerKernel.loopBody] <;> parts

/-- The walk over the lowerer: lists, statements, loops. -/
private theorem made_kernel (m : Nat) :
    (∀ ss, LowerKernel.listMeasure ss = m → Made xs ss → Lower.Obs (lowerList none ss) fun out => Made xs out.1) ∧
    (∀ s, LowerKernel.stmtMeasure s = m → Made xs [s] → Fit xs (lowerStmt none s)) ∧
    ∀ s, LowerKernel.loopMeasure s = m → Made xs [s] → Fit xs (lowerLoop none s) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    refine ⟨?_, ?_, ?_⟩ <;> intro s hm hn <;> subst m
    · rw [LowerKernel.fixed.1]
      cases s with
      | nil => exact obs_pure made_nil
      | cons s ss =>
        obtain ⟨h₁, h₂⟩ := made_append (ss := [s]).mp hn
        have ht := (ih _ (LowerKernel.list_tail_lt s ss)).1 ss rfl h₂
        simp only [LowerKernel.listStep]
        refine obs_bind ((ih _ (LowerKernel.list_head_lt s ss)).2.1 s rfl h₁) fun _ h => ?_
        repeat' first
          | (with_reducible apply obs_pure; parts)
          | (with_reducible refine obs_bind ht fun _ _ => ?_)
          | (with_reducible apply obs_any; intro _)
          | split
    · have loop := (ih _ (LowerKernel.loop_phase_lt s)).2.2 s rfl hn
      have block (b : List RawStmt) (h : LowerKernel.listMeasure b < LowerKernel.stmtMeasure s) (hb : Made xs b) :=
        (ih _ h).1 b rfl hb
      have whole := hn
      rw [LowerKernel.fixed.2.1]
      cases s <;> simp only [made_cons, RawStmt.blocks, List.forall_mem_cons] at hn
      all_goals
        simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside, bind_assoc,
          pure_bind, bind_pure]
        repeat' first
          | contradiction
          | with_reducible exact obs_pure whole
          | exact loop
          | with_reducible exact obs_throw
          | (with_reducible apply obs_pure; parts; done)
          | (with_reducible refine obs_bind (block _ (by
               simp only [LowerKernel.listMeasure, LowerKernel.stmtMeasure, LowerKernel.stmtWeight]
               omega) (by simp only [hn])) fun _ _ => ?_)
          | with_reducible apply obs_outside
          | (with_reducible apply obs_any; intro _)
          | split
    · rw [LowerKernel.fixed.2.2, ← LowerKernel.factoredStep_eq]
      unfold LowerKernel.factoredStep
      by_cases guard : LowerKernel.loopGuard s = true
      · simp only [guard, if_true, bind_pure]
        exact (ih _ (LowerKernel.loop_rewrite_lt s guard)).2.2 _ rfl (made_parts hn).2.2.2
      · simp only [guard, Bool.false_eq_true, if_false, pure_bind]
        obtain ⟨hi, hu, hb, _⟩ := made_parts hn
        exact made_finish _ hi hu ((ih _ (LowerKernel.loop_body_lt s)).1 _ rfl hb)

/-- **Loop lowering keeps the call statements**: every call that an emitted statement makes, at any depth,
is made in the statement that was lowered, also by `push`, `pop` and `transfer`. -/
theorem lowers_calls (low : Lowers sc s ss) : ∀ u ∈ ss, ∀ r ∈ u.flatMapDeep calls, r ∈ s.flatMapDeep calls := by
  obtain ⟨st, m, st', m', h⟩ := low
  unfold lowerLoops at h
  obtain ⟨_, h, eq⟩ := StmtDecreases.bind_ok h
  obtain ⟨_, run, eq'⟩ := StmtDecreases.bind_ok h
  cases eq'; cases eq
  exact (made_kernel _).1 [s] rfl (List.forall_mem_singleton.mpr fun _ h => h) _ _ _ _ _ run

/-- **From a source loop to a statement that it is lowered to** the level does not rise, after the passes that
prepare the loop. A joined invariant and the flags of `break`, `continue` and `return` cost nothing. -/
theorem loop_level {Γ : ECtx} (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s')
    (low : Lowers sc s' ss) : ∀ u ∈ ss, level C (params sc) (.stmt u) ≤ level C (params sc) (.stmt s) := by
  have top := level_le.mp (Nat.le_refl (level C (params sc) (.stmt s)))
  have blocks : s'.blocks = s.blocks := by
    obtain ⟨_, _, h₁, h₂, h₃⟩ := prep
    rw [RawStmt.bytesStmt_blocks C Γ _ _ h₃, RawStmt.mapExprsM_blocks _ _ _ h₂, RawStmt.mapExprsM_blocks _ _ _ h₁]
  have loop := StatementLoopLowerReserve.prepared_loop source prep
  have prepared : level C (params sc) (.stmt s') ≤ level C (params sc) (.stmt s) := by
    refine level_le.mpr ⟨fun a ha => ?_, by cases s' <;> simp_all [sourceLoop, calls], blocks ▸ top.2.2⟩
    have := (passes_tally (n := level C (params sc) (.stmt s) / 2) fun a ha => by
      have := top.1 a ha; omega).1 prep a ha
    omega
  have terms : LoopCodings.LoweringTerms (tally C (params sc)) := by constructor <;> intros <;> simp [tally]
  have deep := (level_iff s').mp prepared
  intro u hu
  refine (level_iff u).mpr ⟨fun a ha => ?_, fun a ha => deep.2 a (lowers_calls low u hu a ha)⟩
  have low := Nat.le_trans (LoopCodings.lowers_peak terms low u hu)
    ((peak_iff (n := level C (params sc) (.stmt s) / 2)).mpr fun a ha => by have := deep.1 a ha; omega)
  have := peak_iff.mp low a ha
  omega
end Lowering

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
      rcases prep b hb with h | ⟨a, ha, ⟨z, rfl⟩ | h⟩
      · exact tally_mem h
      · exact Nat.zero_le _
      · exact Nat.le_trans (keep _ _ h) (tally_mem ha)
    simp only [tally]; omega
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨_, h⟩ | h | ⟨g, args, as', rfl, eq, prep, few⟩)
    · exact keep _ _ h
    · cases h
    · cases eq; exact ready prep few
  · rintro (⟨_, h⟩ | ⟨_, _, prep, few⟩)
    · exact keep _ _ h
    · exact ready prep few
  · rintro (⟨same, prep⟩ | ⟨_, h, h'⟩)
    · exact ⟨ready prep (Nat.le_of_eq same), Nat.le_refl _⟩
    · exact ⟨keep _ _ h, keep _ _ h'⟩

/-- **The calls below a retained call** `f(as)`: its `.callRet`, the captures of its dispatch and the chain of
candidates are no higher than the call, where the passes do not write `f`. A written name is not counted. -/
theorem retained_level (free : ¬ TryPushCodings.Written f) :
    StmtDecreases.CallBelow C sc f as fun i => level C M i ≤ 2 * tally C M (.call f as) := by
  have parts {h : RawExpr} {rest : List RawExpr} (callee : HoistCallTailDecreases.Callee sc f as h rest) :
      tally C M h ≤ tallies C M as ∧ tallies C M rest ≤ tallies C M as ∧ rest.length + 1 ≤ count f as.length := by
    rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · simp only [tallies, count_self, List.length_cons]; omega
    · simp only [tally, count, if_neg free]; omega
  refine ⟨fun _ _ => Nat.le_refl _, fun h rest callee T y e s he hs => ?_,
    fun h rest callee tag dst fail ys cands ht len fits known hf => ?_⟩
  · have ⟨hh, hr, _⟩ := parts callee
    have low : tally C M e ≤ tallies C M as := by
      rcases he with rfl | he | ⟨z, rfl⟩
      · exact hh
      · exact Nat.le_trans (tally_mem he) hr
      · exact Nat.zero_le _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      (rw [level_flat rfl]; simp [calls, RawStmt.exprs, tally]; try omega)
  · have ⟨hh, hr, many⟩ := parts callee
    have low : tally C M tag ≤ tallies C M as := by
      rcases ht with rfl | ht | ⟨z, rfl⟩
      · exact hh
      · exact Nat.le_trans (tally_mem ht) hr
      · exact Nat.zero_le _
    have names : tallies C M (ys.map .name) = 0 := Nat.le_zero.mp (tallies_le.2 (by simp [tally]))
    clear fits known
    induction cands with
    | nil =>
      simp only [CallArm.memoryChain, List.foldr_nil]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [level_flat, calls, RawStmt.exprs, RawStmt.blocks, literal_tally]
    | cons c cands ih =>
      show level C M (.stmt (.ite (.binop .eqB tag (.num c.2)) [.assign (.name dst) (.call c.1 (ys.map .name))]
        [CallArm.memoryChain tag dst (ys.map .name) fail cands])) ≤ _
      have := count_le c.1 (ys.map RawExpr.name).length
      simp only [List.length_map] at this
      rw [level_le]
      simp only [level_flat, calls, RawStmt.exprs, RawStmt.blocks, tally, names, List.length_map, List.forall_mem_cons,
        List.not_mem_nil, false_implies, implies_true, and_true, true_and]
      simp only [tally] at ih; omega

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
  have rest := charge_mono base (show level C (params sc) j ≤ k by omega) (Nat.le_trans cheap more)
  unfold last; rw [hk]; show _ < _ + (_ + _); omega

/-- The statements below cost next to nothing, and `grown` is large at every level and cost. -/
private theorem cheap {m : Nat} (h : refined C j sc ≤ 100) {k : Nat} : refined C j sc ≤ grown C k m :=
  Nat.le_trans h (Nat.le_trans (show 100 ≤ 4 * (28 * (2112 * 18)) by decide)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))))

/-- **Four requests of a higher level**, each above its statement in `last C t`:
* the self call of `try this.g() {} catch {}`, which the field `attempt` of `TryDecreases.TryBoundsV2` asks for
  at a declared external `g`;
* the `receive` call of a send of all the gas, at every amount that hoisting returns (`Own.sendBody`);
* the push that `x.push() op= m;` and `x.push()++;` write in an `unchecked` scope (`Own.pushOpAssign`,
  `Own.pushIncDec`), at every receiver and value;
* the hoist of `e()` from `require(true, e());`, whose reason it is where `e` is no declared error.
In the first and the last, the passes must not write the name, which is not counted then. -/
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
      (none : s.blocks = [] ∨ ∀ b ∈ s.blocks, b = []) : level C M (.stmt s) = 0 :=
    Nat.le_zero.mp (level_le.mpr ⟨fun a ha => by rw [own a ha]; omega, by simp [call], fun b hb u hu => by
      rcases none with h | h
      · rw [h] at hb; cases hb
      · rw [h b hb] at hu; cases hu⟩)
  refine ⟨fun tg => ?_, fun y z m v d => ?_, fun op y m b v => ?_, fun op y b v => ?_, ?_⟩ <;>
    refine rises base ?_ (cheap (by exact (by decide : 8 ≤ 100)))
  all_goals
    rw [flat (by simp [RawStmt.exprs, tally]) rfl (by simp [RawStmt.blocks])]
    try simp only [level_call]
    simp only [level, called, tally, tallies, count_self, count_free free, count_free receive,
      List.length_cons, List.length_nil]
    omega

/-! ## What an additive change would have to pay -/

/-- The tally does not fall with the bound on the number of parameters. -/
private theorem tally_mono {M' : Nat} (h : M ≤ M') :
    (∀ e, tally C M e ≤ tally C M' e) ∧ ∀ as, tallies C M as ≤ tallies C M' as := by
  apply tally.mutual_induct <;> intros <;> simp only [tally, tallies] at * <;> try omega
  rename_i g ns as ih
  have := count_mono (f := g) (show max M (C.structFields g).length ≤ max M' (C.structFields g).length by omega)
  omega

/-- **Bounds on the three requests that rise at a `try`, a send and a push**, by expressions of the statement as
it is after the passes. A level that adds these to `top` at the three statements is not below the requests:
twice the tally of `g(args)`, of `receive(a)` at one parameter at least, and one more than twice that of the call
of `b.push`. -/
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
      split
      · exact Nat.le_max_right _ _
      · exact Nat.le_trans (fold_le.1 (Nat.le_refl (params sc)) _ (List.mem_map_of_mem he)) (Nat.le_max_left _ _)
    have := (tally_mono (C := C) few).1 a
    simp only [level, tally, tallies, List.length_cons, List.length_nil]; omega
  · have cast (q : PrimTy) (n : Nat) : count (tyName q n) 1 = 0 := if_pos (.type q n)
    cases h with
    | capture q n y => simp [level_flat, calls, RawStmt.exprs, RawStmt.blocks, called, tally, tallies]; omega
    | push h =>
      rw [level_call]
      have operand {v} (h : StmtDecreases.Operand r v) : tally C M v ≤ tally C M r := by
        rcases h with ⟨q, n, rfl⟩ | ⟨y, rfl⟩
        · simp [tally, tallies, cast]
        · exact Nat.zero_le _
      cases h <;> (try have := operand ‹_›) <;>
        simp only [called, tally, tallies, List.length_cons, List.length_nil] <;> omega

end Solidity.ElabKnotLaws.RankClosed.EntryLevelStatement
