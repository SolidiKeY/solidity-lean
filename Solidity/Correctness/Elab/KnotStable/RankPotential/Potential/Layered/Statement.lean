import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Member
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Prepared

/-! `layered` at the statement arm: the inequalities of `StmtBounds` in the lexicographic order, each
in full. `unchecked` and `loop` are in the sibling modules. `layered_stmtBounds`, in
`Looping`, collects them as `StmtBoundsV2`. Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree StmtDecreases HoistBuiltinDecreases

variable {C : Contract} {sc : ElabScope}

/-- `e` counts and nests no more than the statement `s`, whose factor pays for it. -/
def Covers (C : Contract) (sc : ElabScope) (s : RawStmt) (e : RawExpr) : Prop :=
  @codec codecRanks e ≤ @depth codecRanks sc s ∧ @codec powerRanks e ≤ @depth powerRanks sc s ∧
    nest e ≤ height sc s ∧ factor s * layer C (height sc s) e ≤ heavy C sc (height sc s) s

theorem covers_read {s : RawStmt} {e : RawExpr} (h : e ∈ reads sc s) : Covers C sc s e :=
  ⟨Nat.le_trans ((@codecs_le codecRanks _ _).mp (Nat.le_refl _) e h)
      (most_own (f := fun s => @codecs codecRanks (reads sc s)) s),
    Nat.le_trans ((@codecs_le powerRanks _ _).mp (Nat.le_refl _) e h)
      (most_own (f := fun s => @codecs powerRanks (reads sc s)) s),
    Nat.le_trans (nests_le.mp (Nat.le_refl _) e h) (most_own (f := fun s => nests (reads sc s)) s),
    Nat.le_trans (Nat.mul_le_mul_left _ (layers_le.mp (Nat.le_refl _) e h))
      (most_own (f := fun s' => factor s' * layers C (height sc s) (reads sc s')) s)⟩

theorem operand_layers {e a : RawExpr} {N : Nat} (h : a ∈ operands e) (low : nest e ≤ N) :
    nest a ≤ N ∧ layer C N a ≤ layer C N e := by
  have ⟨n, w⟩ := operand_layer (C := C) h
  refine ⟨Nat.le_trans n low, ?_⟩
  rcases Nat.lt_or_eq_of_le low with low | rfl
  · rw [layer_low (Nat.lt_of_le_of_lt n low)]; exact Nat.zero_le _
  · exact Nat.le_of_lt w

theorem Covers.operand {s : RawStmt} {e a : RawExpr} (c : Covers C sc s e) (h : a ∈ operands e) :
    Covers C sc s a :=
  have ⟨n, w⟩ := operand_layers (C := C) h c.2.2.1
  ⟨Nat.le_trans (@operand_codec codecRanks _ _ h) c.1, Nat.le_trans (@operand_codec powerRanks _ _ h) c.2.1,
    n, Nat.le_trans (Nat.mul_le_mul_left _ w) c.2.2.2⟩

theorem factor_big (s : RawStmt) : 64 ≤ factor s := by unfold factor; split <;> decide

/-- **What the passes make of an expression that `s` covers is below `s`.** -/
theorem Covers.below {s : RawStmt} {e e' : RawExpr} (c : Covers C sc s e)
    (pass : ∀ r : Ranks, @Pass r C 35 e e') :
    WellFoundedRelation.rel (layered C (.hoist e') sc) (layered C (.stmt s) sc) := by
  have ⟨a, b, n, w⟩ := c
  have ⟨n', _, w'⟩ := pass codecRanks _ n
  refine rank_lt (Nat.le_trans (@Pass.codecs_le codecRanks _ _ _ _ (pass _)) a)
    (Nat.le_trans (@Pass.codecs_le powerRanks _ _ _ _ (pass _)) b) n' fun _ _ same => .inl ?_
  have low := (@Pass.at codecRanks _ _ _ _ (pass _) _ n).1
  have pos := layer_pos (C := C) (e := e) (N := height sc s) (by omega)
  have := Nat.mul_le_mul_right (layer C (height sc s) e) (factor_big s)
  rw [same]
  omega

/-- What hoisting an expression hands to the knot is the expression or below it. -/
theorem layered_requests (C : Contract) (sc : ElabScope) (e : RawExpr) : ∀ r ∈ requests C e,
    r = e ∨ WellFoundedRelation.rel (layered C (.hoist r) sc) (layered C (.hoist e) sc) := by
  have down {e a r : RawExpr} (h : a ∈ operands e)
      (l : r = a ∨ WellFoundedRelation.rel (layered C (.hoist r) sc) (layered C (.hoist a) sc)) :
      r = e ∨ WellFoundedRelation.rel (layered C (.hoist r) sc) (layered C (.hoist e) sc) := by
    have step := layered_request C sc e a (.operand h)
    rcases l with rfl | l
    · exact .inr step
    · exact .inr (rank_trans l step)
  fun_induction requests C e <;> intro r hr
  case case1 => exact .inl (List.mem_singleton.mp hr)
  case case2 f ns args => cases List.mem_singleton.mp hr; exact .inr (layered_request C sc _ _ (.named f ns args))
  all_goals first
    | cases hr
    | (rename_i ih; exact down (by simp [operands]) (ih r hr))
    | (simp only [List.mem_append] at hr
       rcases hr with hr | hr <;> rename_i ih₂ ih₁ <;>
         first
           | exact down (by simp [operands]) (ih₁ r hr)
           | exact down (by simp [operands]) (ih₂ r hr))
    | (simp only [List.mem_append] at hr
       rename_i ih₁ ih₂ ih₃
       rcases hr with hr | hr | hr <;>
         first
           | exact down (by simp [operands]) (ih₁ r hr)
           | exact down (by simp [operands]) (ih₂ r hr)
           | exact down (by simp [operands]) (ih₃ r hr))

theorem requests_below {s : RawStmt} {e r : RawExpr} (hr : r ∈ requests C e)
    (h : WellFoundedRelation.rel (layered C (.hoist e) sc) (layered C (.stmt s) sc)) :
    WellFoundedRelation.rel (layered C (.hoist r) sc) (layered C (.stmt s) sc) := by
  rcases layered_requests C sc e r hr with rfl | l
  · exact h
  · exact rank_trans l h

/-- A statement covers its own expressions, except the value of an assignment and a call statement,
which it may read as `bare`. -/
theorem covers_own {s : RawStmt} (plain : direct s = false) {e : RawExpr} (h : e ∈ s.exprs) :
    Covers C sc s e := by
  cases s
  case assign | call => cases plain
  case opAssign op l r => exact (covers_read (e := .binop op l r) List.mem_cons_self).operand h
  all_goals exact covers_read h

/-- **The field `own`**: at every statement but an assignment and a call, `quiet` or not. -/
theorem layered_own [FreshNames] {s s' : RawStmt} {Γ : ECtx} (plain : direct s = false)
    (prep : Prepared C sc Γ s s') : ∀ e ∈ s'.exprs, ∀ r ∈ requests C e,
      WellFoundedRelation.rel (layered C (.hoist r) sc) (layered C (.stmt s) sc) := fun _ he _ hr =>
  have ⟨_, h₀, pass⟩ := prepared_origin prep _ he
  requests_below hr ((covers_own plain h₀).below pass)

private theorem andAll_requests (es : List RawExpr) (last : RawExpr) :
    ∀ r ∈ requests C (RawExpr.andAll es last), ∃ e ∈ es ++ [last], r ∈ requests C e := by
  induction es with
  | nil => intro r hr; exact ⟨last, by simp, hr⟩
  | cons e es ih =>
    intro r hr
    change r ∈ requests C e ++ requests C (RawExpr.andAll es last) at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨e, by simp, hr⟩
    · obtain ⟨e', he, hr⟩ := ih r hr
      exact ⟨e', List.mem_cons_of_mem _ he, hr⟩

/-- What a lowered loop's hoists request is requested by one of its own expressions, or by a component
of its variant. -/
private theorem clause_requests {a : RawLoopSpec} {c e r : RawExpr} (he : e ∈ loopHoists a c)
    (hr : r ∈ requests C e) : ∃ e₀ ∈ a.exprs ++ [c],
      r ∈ requests C e₀ ∨ ∃ ds, e₀ = .tuple ds ∧ ∃ d ∈ ds, r ∈ requests C d := by
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨e, by simp, .inl hr⟩
  have dec : (loopNormal a).dec = a.dec := by unfold loopNormal; split <;> rfl
  have qinv : (loopNormal a).qinv = a.qinv := by unfold loopNormal; split <;> rfl
  simp only [clauseHoists, dec, qinv, List.mem_append] at he
  rcases he with he | he | he
  · have inv : (loopNormal a).inv = a.inv ∨ (loopNormal a).inv = [.bool true] := by
      unfold loopNormal; split <;> simp
    rcases inv with inv | inv
    · rw [inv] at he
      cases h : a.inv with
      | nil => rw [h] at he; cases he
      | cons i is =>
        rw [h] at he
        cases List.mem_singleton.mp he
        obtain ⟨e₀, h₀, hr⟩ := andAll_requests _ _ r hr
        have last : ((i :: is).getLast?.getD i) = (i :: is).getLast (by simp) := by
          rw [List.getLast?_eq_getLast (by simp)]; rfl
        rw [last, List.dropLast_concat_getLast] at h₀
        exact ⟨e₀, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (h ▸ h₀))), .inl hr⟩
    · rw [inv] at he
      cases List.mem_singleton.mp he
      cases hr
  · cases h : a.dec with
    | none => rw [h] at he; cases he
    | some d =>
      rw [h] at he
      have hd : d ∈ a.exprs ++ [c] := by simp [RawLoopSpec.exprs, h]
      by_cases tuple : ∃ ds, d = .tuple ds
      · obtain ⟨ds, rfl⟩ := tuple
        exact ⟨_, hd, .inr ⟨ds, rfl, e, he, hr⟩⟩
      · have : e = d := by
          cases d <;> first | exact absurd ⟨_, rfl⟩ tuple | simpa using he
        subst this
        exact ⟨e, hd, .inl hr⟩
  · exact ⟨e, by simp [RawLoopSpec.exprs, List.mem_flatMap.mp he], .inl hr⟩

/-- **The field `clause`**, `quiet` or not. -/
theorem layered_clause [FreshNames] {a a' : RawLoopSpec} {c c' : RawExpr} {ss : List RawStmt} {Γ : ECtx}
    (prep : Prepared C sc Γ (.loop a c ss) (.loop a' c' ss)) : ∀ e ∈ loopHoists a' c', ∀ r ∈ requests C e,
      WellFoundedRelation.rel (layered C (.hoist r) sc) (layered C (.stmt (.loop a c ss)) sc) :=
    fun _ he _ hr => by
  obtain ⟨e₀, h₀, own | ⟨ds, rfl, d, hd, own⟩⟩ := clause_requests he hr
  · exact layered_own rfl prep e₀ h₀ _ own
  · obtain ⟨x, hx, pass⟩ := prepared_origin prep _ h₀
    refine requests_below own (rank_trans ?_ ((covers_own (C := C) (sc := sc) rfl hx).below pass))
    have n := nests_le.mp (Nat.le_refl (nests ds)) d hd
    have w := layers_le.mp (Nat.le_refl (layers C (nests ds) ds)) d hd
    have c (r : Ranks) : codec d ≤ codec (.tuple ds) := by
      simpa only [codec_eqs] using codecs_le.mp (Nat.le_refl _) d hd
    exact Fits.below ⟨c codecRanks, c powerRanks, n, w⟩ (by
        simp only [nest, layer, gate, Nat.lt_irrefl, if_false]; omega)

/-- **The fields `block`, `branch`, `body` and `checked`.** -/
theorem layered_nested (C : Contract) {s t : RawStmt} {b : List RawStmt} {sc' : ElabScope}
    (same : sc'.funs = sc.funs) (hb : b ∈ s.blocks) (ht : t ∈ b) :
    WellFoundedRelation.rel (layered C (.stmt t) sc') (layered C (.stmt s) sc) := by
  rw [layered_scope C (.stmt t) same]; exact layered_child C hb ht

/-- **The field `message`.** -/
theorem layered_message (C : Contract) (c : RawExpr) (m : String) (sc : ElabScope) :
    WellFoundedRelation.rel (layered C (.stmt (.revertMsg m)) {sc with top := false})
      (layered C (.stmt (.requireMsg c m)) sc) := by
  have cover : Covers C sc (.requireMsg c m) c := covers_own rfl List.mem_cons_self
  refine rank_lt (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) fun _ _ same => .inl ?_
  have pos := layer_pos (C := C) (e := c) (N := height sc (.requireMsg c m)) (by
    have := cover.2.2.1; have : 0 = height sc (.requireMsg c m) := same; omega)
  have := cover.2.2.2
  show 0 < _
  simp only [factor] at this
  omega

/-- **The field `reason`**, for any prepared reason: the factor of the statement pays for the passes and
for the factor of the revert. -/
theorem layered_reason [FreshNames] {c c' m m' : RawExpr} {Γ : ECtx}
    (prep : Prepared C sc Γ (.requireReason c m) (.requireReason c' m')) :
    WellFoundedRelation.rel (layered C (.stmt (.revertReason m')) {sc with top := false})
      (layered C (.stmt (.requireReason c m)) sc) := by
  obtain ⟨x, hx, pass⟩ := prepared_origin prep m' (.tail _ (.head _))
  have ⟨a, b, n, w⟩ := covers_own (C := C) (sc := sc) rfl hx
  have ⟨n', _, w'⟩ := pass codecRanks _ n
  have a' := @Pass.codecs_le codecRanks _ _ _ _ (pass _)
  have b' := @Pass.codecs_le powerRanks _ _ _ _ (pass _)
  have low := (@Pass.at codecRanks _ _ _ _ (pass _) _ n).1
  refine rank_lt ?_ ?_ ?_ fun _ _ same => .inl ?_
  · simp only [depth, most, reads, RawStmt.exprs, codecs_eqs] at *; omega
  · simp only [depth, most, reads, RawStmt.exprs, codecs_eqs] at *; omega
  · simp only [height, most, reads, RawStmt.exprs, nests] at *; omega
  · have eq : height {sc with top := false} (.revertReason m') = nest m' := by
      simp only [height, most, reads, RawStmt.exprs, nests]; omega
    have pos := layer_pos (C := C) (e := x) (N := height sc (.requireReason c m)) (by omega)
    have cost : heavy C {sc with top := false} (height sc (.requireReason c m)) (.revertReason m') =
        64 * layer C (height sc (.requireReason c m)) m' := by
      simp only [heavy, most, reads, RawStmt.exprs, layers, factor, Nat.max_zero]
    rw [same, cost]
    have : factor (.requireReason c m) = 4096 := rfl
    rw [this] at w
    omega

/-- `f(args);` of a declared function enters it below the statement, on the prepared arguments. No
interface asks this field; the assignment of a call is not treated. -/
theorem layered_call [FreshNames] {f : String} {args args' : List RawExpr} {Γ : ECtx} {res w t c rn sf}
    (known : sc.funs.any (·.1 == f) = true) (value : f ≠ callValueName)
    (prep : Prepared C sc Γ (.call (.name f) args) (.call (.name f) args')) :
    WellFoundedRelation.rel (layered C (.callRet f args' res w t c rn sf) sc)
      (layered C (.stmt (.call (.name f) args)) sc) := by
  have cover := covers_read (C := C) (sc := sc) (s := .call (.name f) args) (e := bare sc (.call f args)) (.head _)
  rw [bare, if_pos (.inr known)] at cover
  simp only [Covers, codec_eqs, nest, layer, factor] at cover
  obtain ⟨a, b, n, w'⟩ := cover
  have own : ∀ e ∈ args', (∀ r, r = codecRanks ∨ r = powerRanks → @codec r e ≤ @codecs r args) ∧
      nest e ≤ nests args ∧ layer C (nests args) e ≤ 35 * (1 + layers C (nests args) args) := fun e he => by
    obtain ⟨x, hx, pass⟩ := prepared_origin prep e (.tail _ he)
    have small : (∀ r : Ranks, @codec r x ≤ @codecs r args) ∧ nest x ≤ nests args ∧
        layer C (nests args) x ≤ 1 + layers C (nests args) args := by
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨fun _ => Nat.zero_le _, Nat.zero_le _, ?_⟩
        simp only [layer, gate]; split <;> omega
      · exact ⟨fun r => (@codecs_le r _ _).mp (Nat.le_refl _) x hx, nests_le.mp (Nat.le_refl _) x hx,
          Nat.le_trans (layers_le.mp (Nat.le_refl _) x hx) (Nat.le_add_left ..)⟩
    have ⟨n', w'⟩ := (@Pass.at codecRanks _ _ _ _ (pass codecRanks) _ small.2.1)
    exact ⟨fun r _ => Nat.le_trans (@Pass.codecs_le r _ _ _ _ (pass r)) (small.1 r), by have := small.2.1; omega,
      Nat.le_trans w' (Nat.mul_le_mul_left _ small.2.2)⟩
  have low : nests args' ≤ nests args := nests_le.mpr fun e he => (own e he).2.1
  have light : layers C (nests args) args' ≤ 35 * (1 + layers C (nests args) args) :=
    layers_le.mpr fun e he => (own e he).2.2
  simp only [layered]
  rw [if_pos ⟨value, known⟩]
  refine rank_lt (Nat.le_trans ((@codecs_le codecRanks _ _).mpr fun e he => (own e he).1 _ (.inl rfl)) a)
    (Nat.le_trans ((@codecs_le powerRanks _ _).mpr fun e he => (own e he).1 _ (.inr rfl)) b)
    (Nat.le_trans low n) fun _ _ same => .inl ?_
  have level : nests args' = nests args := by omega
  rw [← same, level] at w' ⊢
  simp only [gate, Nat.lt_irrefl, if_false] at w'
  omega
end Solidity.ElabKnotLaws.RankPotential
