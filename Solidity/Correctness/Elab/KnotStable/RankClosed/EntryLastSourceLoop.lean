import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopNested

/-! The original source-loop edges at the source reader. First-iteration tests,
exit guards, and appended flag invariants may raise the statement level. -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryLastSourceLoop

open Semantics ElabV2 ElabAgree StmtDecreases EntryLastComponent
open StatementAnyRank (NestedEdge Holds Carries)
open StatementLexLift (Stays rel_iff)
open LoopCodings (most most_le)
private theorem depth_zero_le (p : Nat × Nat) : Le (0, 0) p := by
  unfold Le
  omega
private theorem raise_le {p q : Nat × Nat} {n m : Nat} (h : Le p q) (nm : n ≤ m) :
    Le (raise n p) (raise m q) := by
  unfold Le raise at *
  dsimp only at *
  omega
private theorem depths_bound {es : List RawExpr} {p : Nat × Nat} :
    Le (depths es) p ↔ ∀ e ∈ es, Le (depth e) p := by
  constructor
  · intro h e he
    exact le_iff.mpr fun B => Nat.le_trans (depth_mem he) (le_iff.mp h B)
  · intro h
    exact le_iff.mpr fun B => depths_le.mpr fun e he => le_iff.mp (h e he) B
/-- A first-iteration test adds one conditional. -/
private theorem first_depth (f : String) (c : RawExpr) :
    depth (.binop .or (.name f) c) = raise 1 (depth c) := by
  simp only [depth, step, zero_sup]
private theorem and_depth (gs : List RawExpr) (c : RawExpr)
    (z : ∀ g ∈ gs, depth g = (0, 0)) :
    depth (RawExpr.andAll gs c) = raise gs.length (depth c) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change depth (.binop .and g (RawExpr.andAll gs c)) = _
    rw [depth, step, z g (.head _), zero_sup, ih (fun a ha => z a (.tail _ ha))]
    rfl

private def invCount : RawStmt → List RawExpr
  | .loop a .. | .whileLoop a .. | .doWhile a .. | .forLoop a .. => [.tuple a.inv]
  | _ => []
private def invSize : RawExpr → Nat
  | .tuple es => es.length
  | _ => 0
private def Own (p : Nat × Nat) (j : Nat) (s : RawStmt) : Prop :=
  (∀ e ∈ asks s, Le (depth e) p) ∧ (∀ e ∈ invCount s, invSize e ≤ j)
private def Fits (p : Nat × Nat) (j : Nat) (s : RawStmt) : Prop :=
  Le (deep s) p ∧ joined s ≤ j
private def FitList (p : Nat × Nat) (j : Nat) (ss : List RawStmt) : Prop :=
  ∀ s ∈ ss, Fits p j s
private theorem fits_iff {p j s} :
    Fits p j s ↔ Own p j s ∧ ∀ b ∈ RawStmt.blocks s, FitList p j b := by
  change (Le (depths (s.flatMapDeep asks)) p ∧ most invSize (s.flatMapDeep invCount) ≤ j) ↔ _
  rw [RawStmt.flatMapDeep_eq asks s, RawStmt.flatMapDeep_eq invCount s]
  simp only [depths_bound, most_le, Own, List.forall_mem_append, List.forall_mem_flatMap, FitList, Fits, deep, joined]
  constructor
  · rintro ⟨⟨own, nested⟩, inv, childInv⟩
    exact ⟨⟨own, inv⟩, fun b hb s hs => ⟨nested b hb s hs, childInv b hb s hs⟩⟩
  · rintro ⟨⟨own, inv⟩, children⟩
    exact ⟨⟨own, fun b hb s hs => (children b hb s hs).1⟩, inv,
      fun b hb s hs => (children b hb s hs).2⟩
private theorem fit_mono {p q j k s} (h : Fits p j s) (pq : Le p q) (jk : j ≤ k) :
    Fits q k s := ⟨h.1.trans pq, Nat.le_trans h.2 jk⟩
private theorem list_mono {p q j k ss} (h : FitList p j ss) (pq : Le p q) (jk : j ≤ k) :
    FitList q k ss := fun s hs => fit_mono (h s hs) pq jk
private theorem spec_flags {spec : RawLoopSpec} {p j}
    (hs : ∀ e ∈ spec.exprs, Le (depth e) p) (hj : spec.inv.length ≤ j)
    (heads : List String) (n : heads.length ≤ 3) (brk : Bool) :
    let formed := if spec.inv.isEmpty && spec.qinv.isEmpty then spec else
      { spec with inv := spec.inv ++ heads.map fun f => .binop .or (.name f) (.unop .not (.name f)),
                  brk := spec.brk || brk }
    (∀ e ∈ formed.exprs, Le (depth e) (raise 4 p)) ∧ formed.inv.length ≤ j + 3 := by
  dsimp only
  split
  · exact ⟨fun e he => (hs e he).trans (le_raise _ _), by omega⟩
  · refine ⟨fun e he => ?_, by simp only [List.length_append, List.length_map]; omega⟩
    simp only [RawLoopSpec.exprs, List.mem_append, List.mem_map] at he hs
    rcases he with ((h | ⟨f, _, rfl⟩) | h) | h
    · exact (hs e (.inl (.inl h))).trans (le_raise _ _)
    · rw [first_depth, depth, depth]
      exact raise_le (depth_zero_le p) (by decide)
    · exact (hs e (.inl (.inr h))).trans (le_raise _ _)
    · exact (hs e (.inr h)).trans (le_raise _ _)

-- Reuse the lowering observers and the preparation weights from their proofs.
local elab "reuse " mod:ident ns:ident ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit (if id.getId == `Obs then `LowerResult else id.getId)
      (Lean.mkPrivateNameCore mod.getId (ns.getId ++ id.getId))) ++ s.openDecls }
reuse Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings
  Solidity.ElabKnotLaws.RankClosed.LoopCodings Obs obs_pure obs_bind obs_any obs_throw obs_outside
private theorem flag_depths [FreshNames] (ks : List Abrupt) :
    LowerResult (ks.mapM fun k => do pure (RawExpr.unop .not (.name (← LoopFlags.flag k))))
      (fun gs => gs.length = ks.length ∧ ∀ g ∈ gs, depth g = (0, 0)) := by
  induction ks with
  | nil => exact obs_pure ⟨rfl, nofun⟩
  | cons k ks ih =>
    rw [List.mapM_cons]
    refine obs_bind (P := fun g => depth g = (0, 0)) (obs_any fun _ => obs_pure rfl)
      fun g hg => obs_bind ih fun gs ⟨len, zeros⟩ => obs_pure ?_
    exact ⟨congrArg (· + 1) len, List.forall_mem_cons.mpr ⟨hg, zeros⟩⟩
/-- A conditioned guard adds one conjunction per exit flag. A bare guard
joins the flags themselves, so it has one fewer conjunction. -/
private theorem notAny_depth [FreshNames] (ks : List Abrupt) (c : Option RawExpr) :
    LowerResult (notAny ks c) (fun e => depth e =
      match c with | some c => raise ks.length (depth c) | none => (0, ks.length - 1)) := by
  unfold notAny
  refine obs_bind (flag_depths ks) fun gs ⟨len, zeros⟩ => ?_
  cases c with
  | some c => exact obs_pure (len ▸ and_depth gs c zeros)
  | none =>
    have size : gs.reverse.length = ks.length := List.length_reverse.trans len
    cases h : gs.reverse with
    | nil =>
      apply obs_pure
      rw [h] at size
      simp [depth, ← size]
    | cons g tail =>
      have zero e (he : e ∈ g :: tail) := zeros e (List.mem_reverse.mp (h.symm ▸ he))
      have rest e (he : e ∈ tail.reverse) := zero e (.tail _ (List.mem_reverse.mp he))
      apply obs_pure
      simp only [h, List.length_cons] at size
      simp [and_depth _ _ rest, zero g (.head _), raise, ← size]
private theorem flag_decl {p j} (x : String) (b : Bool) : Fits p j (.declBool x b) := by
  simp [fits_iff, Own, RawStmt.declBool, asks, invCount, RawStmt.exprs, RawStmt.blocks, depth, depth_zero_le]
private theorem flag_set {p j} (x : String) (b : Bool) : Fits p j (.setBool x b) := by
  simp [fits_iff, Own, RawStmt.setBool, asks, invCount, RawStmt.exprs, RawStmt.blocks, depth, depth_zero_le]
private theorem block_fit {p j b} : Fits p j (.block b) ↔ FitList p j b := by
  simp [fits_iff, Own, asks, invCount, RawStmt.exprs, RawStmt.blocks]
private theorem ite_fit {p j c a b} : Fits p j (.ite c a b) ↔
    Le (depth c) p ∧ FitList p j a ∧ FitList p j b := by
  simp [fits_iff, Own, asks, invCount, RawStmt.exprs, RawStmt.blocks]
private theorem nil_fit {p j} : FitList p j [] := nofun
private theorem stop_fit {p j} : Fits p j (.ret none) := by
  simp [fits_iff, Own, asks, invCount, RawStmt.exprs, RawStmt.blocks]
private def LoopResult (p : Nat × Nat) (j : Nat) (out : RawStmt × List Abrupt) : Prop :=
  Fits (raise 4 p) (j + 3) out.1 ∧ out.2.length ≤ 3
private def ListResult (p : Nat × Nat) (j : Nat) (out : List RawStmt × List Abrupt) : Prop :=
  FitList (raise 4 p) (j + 3) out.1 ∧ out.2.length ≤ 3
private theorem list_append {p j xs ys} :
    FitList p j (xs ++ ys) ↔ FitList p j xs ∧ FitList p j ys := List.forall_mem_append
private theorem list_cons {p j s ss} :
    FitList p j (s :: ss) ↔ Fits p j s ∧ FitList p j ss := List.forall_mem_cons
/-- One finishing step adds at most one first-iteration disjunction and three
exit conjunctions. The update guard has at most two conjunctions. The
invariant list receives at most the first, break and return clauses. -/
private theorem finish_fit [FreshNames] {p j spec c init upd}
    (isDo : Bool) {bodyCall : LowerM (List RawStmt × List Abrupt)}
    (hs : ∀ e ∈ RawLoopSpec.exprs spec, Le (depth e) p) (hj : spec.inv.length ≤ j)
    (hc : Le (depth c) p) (hi : FitList p j init) (hu : FitList p j upd)
    (hb : LowerResult bodyCall (ListResult p j)) :
    LowerResult (LowerKernel.loopFinish spec c init upd isDo bodyCall) (LoopResult p j) := by
  have initFit := list_mono hi (le_raise 4 p) (Nat.le_add_right j 3)
  have updFit := list_mono hu (le_raise 4 p) (Nat.le_add_right j 3)
  unfold LowerKernel.loopFinish
  with_reducible refine obs_any fun outer => obs_any fun _ => ?_
  with_reducible refine obs_bind hb fun out hbody => ?_
  rcases out with ⟨body, ab⟩
  obtain ⟨bodyFit, abLen⟩ := hbody
  dsimp -zeta only
  extract_lets exits before iter cond heads returns ab' j2 j1 j0
  have exLen : exits.length ≤ 3 :=
    Nat.le_trans (List.length_filter_le _ _) abLen
  have returned : ab'.length ≤ 3 := by
    simp only [ab']; split <;> decide
  have h2 : ∀ before cond heads iter y, FitList (raise 4 p) (j+3) before →
      Le (depth cond) (raise 1 p) → heads.length ≤ 1 → FitList (raise 4 p) (j+3) iter →
      LowerResult (j2 before cond heads iter y) (LoopResult p j) := by
    intro before cond heads iter y bFit cFit hLen iFit
    simp -zeta only [j2]
    extract_lets j3
    have h3 : ∀ before cond heads y, FitList (raise 4 p) (j+3) before →
        Le (depth cond) (raise 4 p) → heads.length ≤ 1 →
        LowerResult (j3 before cond heads y) (LoopResult p j) := by
      intro before cond heads y bFit cFit hLen
      simp -zeta only [j3]
      with_reducible refine obs_any fun fl => ?_
      extract_lets retX j5 j4
      have h5 : ∀ before heads y, FitList (raise 4 p) (j+3) before → heads.length ≤ 3 →
          LowerResult (j5 before heads y) (LoopResult p j) := by
        intro before heads y bFit hLen
        simp -zeta only [j5]
        extract_lets spec' w j7 j6
        have ws := spec_flags hs hj heads hLen (exits.contains .brk)
        have wFit : Fits (raise 4 p) (j+3) w := fits_iff.mpr
          ⟨⟨List.forall_mem_append.mpr ⟨ws.1, List.forall_mem_singleton.mpr cFit⟩,
            List.forall_mem_singleton.mpr ws.2⟩, List.forall_mem_singleton.mpr iFit⟩
        clear_value w
        have h7 : ∀ before y, FitList (raise 4 p) (j+3) before →
            LowerResult (j7 before y) (LoopResult p j) := by
          intro before y bFit
          simp only [j7, pure_bind]
          refine obs_any fun _ => ?_
          split
          · exact obs_pure ⟨wFit, returned⟩
          · split
            · exact obs_pure ⟨block_fit.mpr (list_append.mpr ⟨bFit, list_cons.mpr ⟨wFit,
                list_cons.mpr ⟨ite_fit.mpr ⟨depth_zero_le _, list_cons.mpr ⟨stop_fit, nil_fit⟩, nil_fit⟩, nil_fit⟩⟩⟩), (by decide : 0 ≤ 3)⟩
            · exact obs_pure ⟨block_fit.mpr (list_append.mpr ⟨bFit, list_cons.mpr ⟨wFit, nil_fit⟩⟩), returned⟩
        clear_value j7
        have h6 : ∀ before y, FitList (raise 4 p) (j+3) before →
            LowerResult (j6 before y) (LoopResult p j) := by
          intro before y bFit
          simp only [j6, pure_bind]
          split
          · exact h7 _ () (list_append.mpr ⟨bFit, list_cons.mpr ⟨flag_decl _ _, nil_fit⟩⟩)
          · exact h7 _ () bFit
        clear_value j6
        simp only [pure_bind]
        split
        · exact h6 _ () (list_append.mpr ⟨bFit, list_cons.mpr ⟨flag_decl _ _, nil_fit⟩⟩)
        · exact h6 _ () bFit
      clear_value j5
      have h4 : ∀ before heads y, FitList (raise 4 p) (j+3) before → heads.length ≤ 2 →
          LowerResult (j4 before heads y) (LoopResult p j) := by
        intro before heads y bFit len
        simp only [j4, pure_bind]
        split
        · exact h5 _ _ () bFit (by rw [List.length_append]; have := Option.length_toList_le (o := fl.ret); omega)
        · exact h5 _ _ () bFit (by omega)
      clear_value j4
      simp only [pure_bind]
      split
      · exact h4 _ _ () bFit (by rw [List.length_append]; have := Option.length_toList_le (o := fl.brk); omega)
      · exact h4 _ _ () bFit (by omega)
    clear_value j3
    have same : Le (depth cond) (raise 4 p) := cFit.trans (raise_le (Le.refl p) (by decide))
    have guarded e (he : depth e = raise exits.length (depth cond)) : Le (depth e) (raise 4 p) := by
      rw [he]; have bound := raise_le cFit exLen; exact bound
    split
    · simpa only [pure_bind] using h3 before cond heads () bFit same hLen
    · refine obs_bind (notAny_depth exits (some cond)) fun e he => ?_
      simpa only [pure_bind] using h3 before e heads () bFit (guarded e he) hLen
  clear_value j2
  have h1 : ∀ before cond heads iter y, FitList (raise 4 p) (j+3) before →
      Le (depth cond) (raise 1 p) → heads.length ≤ 1 → FitList (raise 4 p) (j+3) iter →
      LowerResult (j1 before cond heads iter y) (LoopResult p j) := by
    intro before cond heads iter y bFit cFit hLen iFit
    simp -zeta only [j1]
    have start := list_append.mpr ⟨iFit, bodyFit⟩
    split
    · simpa only [pure_bind] using h2 before cond heads _ () bFit cFit hLen start
    · split
      · simpa only [pure_bind] using h2 before cond heads _ () bFit cFit hLen (list_append.mpr ⟨start, updFit⟩)
      · refine obs_bind (notAny_depth exits none) fun e he => ?_
        have guard : Le (depth e) (raise 4 p) := by
          rw [he]; simpa [raise] using raise_le (depth_zero_le p) (n := exits.length - 1) (m := 4) (by omega)
        simpa only [pure_bind] using h2 before cond heads _ () bFit cFit hLen
          (list_append.mpr ⟨start, list_cons.mpr ⟨ite_fit.mpr ⟨guard, updFit, nil_fit⟩, nil_fit⟩⟩)
  clear_value j1
  have h0 : ∀ before cond heads iter y, FitList (raise 4 p) (j+3) before →
      Le (depth cond) (raise 1 p) → heads.length ≤ 1 → FitList (raise 4 p) (j+3) iter →
      LowerResult (j0 before cond heads iter y) (LoopResult p j) := by
    intro before cond heads iter y bFit cFit hLen iFit
    simp only [j0, pure_bind]
    refine obs_any fun fl => ?_
    split
    · exact h1 _ _ _ _ () bFit cFit hLen (list_append.mpr ⟨iFit, list_cons.mpr ⟨flag_decl _ _, nil_fit⟩⟩)
    · exact h1 _ _ _ _ () bFit cFit hLen iFit
  clear_value j0
  have first (f : String) : Le (depth (.binop .or (.name f) c)) (raise 1 p) := by
    rw [first_depth]; exact raise_le hc (Nat.le_refl 1)
  have base := hc.trans (le_raise 1 p)
  simp only [before, iter, cond]
  split
  · refine obs_any fun x => ?_
    simpa only [pure_bind] using h0 _ _ _ _ ()
      (list_append.mpr ⟨initFit, list_cons.mpr ⟨flag_decl _ _, nil_fit⟩⟩) (first (toString x))
      (by change 1 ≤ 1; decide) (list_cons.mpr ⟨flag_set _ _, nil_fit⟩)
  · simpa only [pure_bind] using h0 init c [] [] () initFit base (by decide) nil_fit
private theorem abrupt_union_length (a b : List Abrupt) : (Abrupt.union a b).length ≤ 3 :=
  List.length_filter_le _ _
private theorem parts_fit {p j s} (h : Fits p j s) :
    let (a, c, init, upd, body, _) := LowerKernel.loopParts s
    (∀ e ∈ a.exprs, Le (depth e) p) ∧ a.inv.length ≤ j ∧ Le (depth c) p ∧
      FitList p j init ∧ FitList p j upd ∧ FitList p j body := by
  obtain ⟨⟨own, inv⟩, blocks⟩ := fits_iff.mp h
  have empty : ({} : RawLoopSpec).exprs = [] := rfl
  cases s
  case forLoop c _ _ => cases c <;> simp_all [LowerKernel.loopParts, asks, invCount, invSize,
      RawStmt.exprs, RawStmt.blocks, depth, depth_zero_le]
  all_goals simp_all [LowerKernel.loopParts, asks, invCount, invSize, RawStmt.exprs,
    RawStmt.blocks, depth, depth_zero_le, nil_fit] <;> (rw [empty]; exact nofun)
private theorem rewrite_fit {p j s} (h : LowerKernel.loopGuard s = true) (hs : Fits p j s) :
    Fits p j (LowerKernel.loopRewrite s) := by
  cases s <;> simp only [LowerKernel.loopGuard, LowerKernel.loopParts, Bool.false_and, Bool.false_eq_true] at h
  rename_i a c body
  obtain ⟨own, inv, cond, _, _, bodyFit⟩ := parts_fit hs
  have inner : Fits p j (.ite (.unop .not c) [.brk] []) := by
    refine ite_fit.mpr ⟨cond, List.forall_mem_cons.mpr ⟨?_, nil_fit⟩, nil_fit⟩
    simp [fits_iff, Own, asks, invCount, RawStmt.exprs, RawStmt.blocks]
  have root : Own p j (.whileLoop a (.bool true) []) := by
    refine ⟨List.forall_mem_append.mpr ⟨own, ?_⟩, List.forall_mem_singleton.mpr inv⟩
    exact List.forall_mem_singleton.mpr (depth_zero_le p)
  exact fits_iff.mpr ⟨root,
    List.forall_mem_singleton.mpr (list_cons.mpr ⟨inner, list_cons.mpr ⟨block_fit.mpr bodyFit, nil_fit⟩⟩)⟩
private theorem kernel_fit [FreshNames] (p : Nat × Nat) (j m : Nat) :
    (∀ ss, LowerKernel.listMeasure ss = m → FitList p j ss →
      LowerResult (lowerList none ss) (ListResult p j)) ∧
    (∀ s, LowerKernel.stmtMeasure s = m → Fits p j s →
      LowerResult (lowerStmt none s) (LoopResult p j)) ∧
    (∀ s, LowerKernel.loopMeasure s = m → Fits p j s →
      LowerResult (lowerLoop none s) (LoopResult p j)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro ss hm hn
      subst m
      rw [LowerKernel.fixed.1]
      cases ss with
      | nil => exact obs_pure ⟨nil_fit, by decide⟩
      | cons s ss =>
        obtain ⟨head, tail⟩ := List.forall_mem_cons.mp hn
        have lowerHead := (ih _ (LowerKernel.list_head_lt s ss)).2.1 s rfl head
        have lowerTail := (ih _ (LowerKernel.list_tail_lt s ss)).1 ss rfl tail
        simp only [LowerKernel.listStep]
        refine obs_bind lowerHead ?_
        rintro ⟨out, ab⟩ ⟨hf, al⟩
        dsimp only at hf al ⊢
        split
        · exact obs_bind lowerTail fun ts ht => obs_pure ⟨list_cons.mpr ⟨hf, ht.1⟩, ht.2⟩
        · split
          · exact obs_pure ⟨list_cons.mpr ⟨hf, nil_fit⟩, al⟩
          · refine obs_bind lowerTail fun ts ht => ?_
            split
            · exact obs_pure ⟨list_cons.mpr ⟨hf, nil_fit⟩, al⟩
            · refine obs_bind (notAny_depth ab none) fun e he => obs_pure ⟨?_, abrupt_union_length _ _⟩
              have guard : Le (depth e) (raise 4 p) := by
                rw [he]; simpa [raise] using raise_le (depth_zero_le p) (n := ab.length - 1) (m := 4) (by omega)
              exact list_cons.mpr ⟨hf, list_cons.mpr ⟨ite_fit.mpr ⟨guard, ht.1, nil_fit⟩, nil_fit⟩⟩
    · intro s hm hn
      subst m
      have loop := (ih _ (LowerKernel.loop_phase_lt s)).2.2 s rfl hn
      have recL (b : List RawStmt) (h : LowerKernel.listMeasure b < LowerKernel.stmtMeasure s)
          (hb : FitList p j b) := (ih _ h).1 b rfl hb
      have whole := fit_mono hn (le_raise 4 p) (Nat.le_add_right j 3)
      have blocks := (fits_iff.mp hn).2
      have widened := (fits_iff.mp whole).1
      rw [LowerKernel.fixed.2.1]
      cases s
      all_goals
        simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside,
          bind_assoc, pure_bind, bind_pure]
      all_goals repeat' first
        | exact loop
        | with_reducible exact obs_pure ⟨whole, by decide⟩
        | with_reducible exact obs_throw
        | (with_reducible refine obs_bind (P := ListResult p j) (recL _ ?_ ?_) ?_
           all_goals first
             | (simp only [LowerKernel.listMeasure, LowerKernel.stmtMeasure, LowerKernel.stmtWeight]; omega)
             | (apply blocks; simp [RawStmt.blocks])
             | (intro x hx; have := hx.1; have := hx.2))
        | with_reducible apply obs_outside
        | (with_reducible apply obs_any; intro x)
        | split
      all_goals
        with_reducible apply obs_pure
        first
        | exact ⟨flag_set _ _, (by decide : 1 ≤ 3)⟩
        | refine ⟨fits_iff.mpr ⟨widened, ?_⟩, ?_⟩
          · simp_all [RawStmt.blocks]
          · first | assumption | exact abrupt_union_length _ _ | exact (by decide : 0 ≤ 3)
    · intro s hm hn
      subst m
      rw [LowerKernel.fixed.2.2, ← LowerKernel.factoredStep_eq]
      unfold LowerKernel.factoredStep
      by_cases hg : LowerKernel.loopGuard s = true
      · simp only [hg, if_true, bind_pure]
        exact (ih _ (LowerKernel.loop_rewrite_lt s hg)).2.2 _ rfl (rewrite_fit hg hn)
      · simp only [hg, Bool.false_eq_true, if_false, pure_bind]
        obtain ⟨sa, ja, ca, ini, upd, body⟩ := parts_fit hn
        exact finish_fit _ sa ja ca ini upd
          ((ih _ (LowerKernel.loop_body_lt s)).1 _ rfl body)
/-- Bounds for actual lowering outputs, including nested loops and guarded suffixes. -/
theorem lowers_bounds [FreshNames] {sc : ElabScope} {s : RawStmt} {ss : List RawStmt}
    (low : Lowers sc s ss) {t : RawStmt} (mem : t ∈ ss) :
    Le (deep t) (raise 4 (deep s)) ∧ joined t ≤ joined s + 3 := by
  obtain ⟨_, _, _, _, run⟩ := low
  unfold lowerLoops at run
  obtain ⟨⟨⟨_, _⟩, _⟩, h, eq⟩ := bind_ok run
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h, eq'⟩ := bind_ok h
  cases eq; cases eq'
  have initial : Fits (deep s) (joined s) s := ⟨Le.refl _, Nat.le_refl _⟩
  exact ((kernel_fit _ _ _).1 [s] rfl (List.forall_mem_cons.mpr ⟨initial, nil_fit⟩) _ _ _ _ _ h).1 t mem

reuse Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
  Solidity.ElabKnotLaws.RankClosed.EntryLastComponent constructors order_terms casts byte_terms
reuse Solidity.Correctness.Elab.KnotStable.TryDecreases.Entry Solidity.ElabAgree.TryDecreases mapM_length
private theorem inv_map {f : RawExpr → Except String RawExpr} {s t : RawStmt}
    (source : sourceLoop s = true) (h : s.mapExprsM f = .ok t) :
    (invCount t).map invSize = (invCount s).map invSize := by
  cases s <;> try cases source
  all_goals
    simp only [RawStmt.mapExprsM] at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases h
    unfold RawLoopSpec.mapM at ha
    obtain ⟨_, hi, ha⟩ := bind_ok ha
    obtain ⟨_, _, ha⟩ := bind_ok ha
    cases ha
    simp only [invCount, List.map_cons, invSize, mapM_length hi]
private theorem map_fits {f : RawExpr → Except String RawExpr} {s t p j}
    (source : sourceLoop s = true) (out : sourceLoop t = true)
    (keep : ∀ a b, f a = .ok b → Le (depth b) (depth a))
    (run : RawStmt.mapExprsM f s = .ok t) (h : Fits p j s) : Fits p j t := by
  have asksExpr {s : RawStmt} (h : sourceLoop s = true) : asks s = s.exprs := by
    cases s <;> first | rfl | cases h
  obtain ⟨⟨own, inv⟩, children⟩ := fits_iff.mp h
  refine fits_iff.mpr ⟨⟨?_, ?_⟩, RawStmt.mapExprsM_blocks f s t run ▸ children⟩
  · rw [asksExpr out]
    intro e he
    obtain ⟨a, ha, rfl | eq⟩ := RawStmt.mapExprsM_origin f s t run e he
    · exact own a (asksExpr source ▸ ha)
    · exact (keep a e eq).trans (own a (asksExpr source ▸ ha))
  · intro e he
    have mem : invSize e ∈ (invCount s).map invSize := inv_map source run ▸ List.mem_map.mpr ⟨e, he, rfl⟩
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp mem
    exact eq ▸ inv x hx
private theorem map_source {f : RawExpr → Except String RawExpr} {s t : RawStmt}
    (source : sourceLoop s = true) (h : s.mapExprsM f = .ok t) : sourceLoop t = true := by
  let test : StmtControl → Bool := fun c => c matches .whileLoop .. | .forLoop .. | .doWhile ..
  have read (s : RawStmt) : test s.control = sourceLoop s := by cases s <;> rfl
  rw [← read, mapExprs_control h, read]; exact source
/-- The three preparation passes do not raise either bound. -/
theorem prepared_bounds [FreshNames] {C : Contract} {sc : ElabScope} {Γ : ECtx} {s s' : RawStmt}
    (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    Le (deep s') (deep s) ∧ joined s' ≤ joined s := by
  obtain ⟨s₁, s₂, named, fns, bytes⟩ := prep
  have ordered := map_source source named
  have functions := map_source ordered fns
  have mapped : s₂.mapExprsM (bytesPure C Γ) = .ok s' := by
    cases s₂ <;> try cases functions
    all_goals simpa only [bytesStmt, bind_pure] using bytes
  exact map_fits functions (map_source functions mapped)
    (fun a b run => le_iff.mpr fun _ => LoopPreparationPeak.bytesPure_keep constructors casts byte_terms a b run)
    mapped (map_fits ordered functions (fun a b run => le_iff.mpr fun _ => fn_keep a b run)
      fns (map_fits source ordered
        (fun a b run => le_iff.mpr fun _ => LoopPreparationPeak.orderNamed_keep constructors order_terms _ a b run)
        named ⟨Le.refl _, Nat.le_refl _⟩))
/-- The production edge, measured from the unprepared source statement. -/
theorem edge_bounds [FreshNames] {C : Contract} {i sc' s sc}
    (edge : NestedEdge C .loop i sc' s sc) :
    ∃ t, i = .stmt t ∧ sc' = sc ∧ Le (deep t) (raise 4 (deep s)) ∧ joined t ≤ joined s + 3 := by
  cases edge with
  | loop source prep low mem =>
    have before := prepared_bounds source prep
    have after := lowers_bounds low mem
    exact ⟨_, rfl, rfl, after.1.trans (raise_le before.1 (Nat.le_refl _)),
      Nat.le_trans after.2 (Nat.add_le_add_right before.2 _)⟩
section Transfer
variable [FreshNames] {C : Contract} {α : Type} [WellFoundedRelation α]
  {d : Call → ElabScope → α} {q : Call → ElabScope → Nat}
/-- The strict earlier comparison at the production source-loop field. -/
abbrev LoopPayment (C : Contract) (d : Call → ElabScope → α) : Prop :=
  Holds (NestedEdge C .loop) d
omit [FreshNames] in
private theorem earlier {i : Call} {s : RawStmt} {sc sc'}
    (h : WellFoundedRelation.rel (d i sc') (d (.stmt s) sc)) :
    StatementClosed.Lower (closing d q) i sc' s sc :=
  rel_iff.mpr (.first (Prod.lex_def.mpr (.inl h)))
/-- A strict earlier payment closes the source-loop request at any level. -/
theorem loop_field (payment : LoopPayment C d) :
    Holds (NestedEdge C .loop) (closing d q) :=
  fun i sc' s sc edge => earlier (payment i sc' s sc edge)

omit [FreshNames] in
/-- A level rise requires a strict earlier comparison even with strict trailing payment. -/
theorem earlier_of_rise {i : Call} {s : RawStmt} {sc sc'}
    (stay : Stays d i sc' (d (.stmt s) sc)) (paid : q i sc' < q (.stmt s) sc)
    (rise : ¬ Le (EntryLastComponent.level i) (EntryLastComponent.level (.stmt s))) (drop : StatementClosed.Lower (closing d q) i sc' s sc) :
    WellFoundedRelation.rel (d i sc') (d (.stmt s) sc) :=
  stay.elim id fun tie => False.elim (rise ((keeps_iff tie paid).mp drop))
/-- The trailing payment transfers when the level does not rise. At a rise
the same edge requires strictness before the level. -/
theorem carries_loop
    (stay : ∀ i sc' s sc, NestedEdge C .loop i sc' s sc → Stays d i sc' (d (.stmt s) sc))
    (rise : ∀ i sc' s sc, NestedEdge C .loop i sc' s sc → ¬ Le (EntryLastComponent.level i) (EntryLastComponent.level (.stmt s)) →
      WellFoundedRelation.rel (d i sc') (d (.stmt s) sc)) :
    Carries (NestedEdge C .loop) q (closing d q) := fun i sc' s sc edge paid =>
  (Classical.em (Le (EntryLastComponent.level i) (EntryLastComponent.level (.stmt s)))).elim
    (fun le => keeps (stay i sc' s sc edge) le paid) (fun up => earlier (rise i sc' s sc edge up))
/-- Instance from the existing scoped coding and sliced-payment proof. -/
theorem sliced_payment {w : ElabScope → String → Nat}
    (conditions : ∀ sc, TryPushCodings.Conditions (OutputCodings.count (w sc)))
    (keep : ∀ sc Γ s, sourceLoop s = true → LoopPaymentV2.PassesKeep C sc Γ s) :
    LoopPayment C (StatementLexLift.pair (StatementLoopNested.leadingAt w)
      (SlicePayment.paymentAt (BuiltinCodings.reserve LoopPaymentV2.charges))) := by
  intro i sc' s sc edge
  cases edge with
  | loop source prep low mem =>
    exact rel_iff.mpr (.of_stays (StatementLoopNested.loop_leading_at (conditions _) source prep low _ mem)
      (StatementLoopNested.loop_payment source (keep _ _ _ source) prep low _ mem))
end Transfer
end Solidity.ElabKnotLaws.RankClosed.EntryLastSourceLoop
