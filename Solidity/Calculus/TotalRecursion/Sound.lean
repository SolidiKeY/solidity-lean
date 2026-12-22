import Solidity.Calculus.TotalRecursion.Unroll
import Solidity.Calculus.TotalRecursion.Transfer
import Solidity.Semantics.RunAccel

/-!
# Total correctness of a measured group

From either obligation (`RecGroup.Decreases`, over runs;
`RecGroup.Measured`, in the calculus), a call whose measure weighs less than
the frames it is unrolled to returns with its `ensures`.
-/

namespace Solidity.TotalRecursion

open Solidity (Modality Mutability)
open LoopMetrics (NatTuple)
open LoopLex (UIntTuple)

variable {C : Contract}

/-! ## The measure's formulas -/

private theorem uint_lt (x y : PrimTy.uint.Denote) : x.1 < y.1 ↔ x.1.toNat < y.1.toNat := by
  have hx := PrimTy.uint_nonneg x
  have hy := PrimTy.uint_nonneg y
  omega

private theorem uint_eq (x y : PrimTy.uint.Denote) : x = y ↔ x.1.toNat = y.1.toNat := by
  refine ⟨fun h => by rw [h], fun h => Subtype.ext ?_⟩
  have hx := PrimTy.uint_nonneg x
  have hy := PrimTy.uint_nonneg y
  omega

/-- The components of a defined measure, first and rest. -/
private theorem read_cons {Γ : Ctx} {σ : State C Γ} {n : Nat} {a : Val C Γ .uint}
    {as : LoopMetrics C Γ n} {xs : UIntTuple (n + 1)}
    (h : LoopLex.readMetrics σ (.cons a as) = some xs) :
    a.lower.eval σ = some xs.1 ∧ LoopLex.readMetrics σ as = some xs.2 := by
  simp only [LoopLex.readMetrics, bind, Option.bind] at h
  cases ha : a.lower.eval σ with
  | none => simp only [ha, reduceCtorEq] at h
  | some x =>
    cases ht : LoopLex.readMetrics σ as with
    | none => simp only [ha, ht, reduceCtorEq] at h
    | some ys =>
      simp only [ha, ht, pure, Option.some.injEq] at h
      cases h
      exact ⟨rfl, rfl⟩

/-- `below` is the lexicographic order, at a defined measure. -/
theorem holds_below {Γ : Ctx} (σ : State C Γ) : {n : Nat} → (m : LoopMetrics C Γ n) →
    {xs : UIntTuple n} → (r : UIntTuple n) → LoopLex.readMetrics σ m = some xs →
      (holds σ (below m r) ↔ NatTuple.Lt xs.toNat r.toNat)
  | 0, .nil, _, _, _ => by simp only [below, holds, NatTuple.Lt, not_true_eq_false]
  | n + 1, .cons a as, xs, r, h => by
    obtain ⟨ha, hs⟩ := read_cons h
    have hlt : (Tm.app2 (C := C) (.binop .lt rfl) a.lower (.app0 (.lit r.1))).eval σ =
        some (decide (xs.1.1 < r.1.1)) := by
      show ((a.lower.eval σ).bind fun x => _) = _
      rw [ha]
      rfl
    have heq := holds_eq_of_eval (C := C) (σ := σ) (a := a.lower) (b := .app0 (.lit r.1)) ha rfl
    change (¬ (¬ holds σ (.eq (.app2 (.binop .lt rfl) a.lower (.app0 (.lit r.1)))
        (.app0 (.lit true))) ∧ ¬ (holds σ (.eq a.lower (.app0 (.lit r.1))) ∧
          holds σ (below as r.2)))) ↔ _
    rw [holds_eq_of_eval hlt
      (show (Tm.app0 (C := C) (.lit (p := .bool) true)).eval σ = some true from rfl),
      heq, holds_below σ as r.2 hs]
    have hd : (decide (xs.1.1 < r.1.1) = true) ↔ xs.1.1 < r.1.1 := decide_eq_true_iff
    rw [hd]
    simp only [UIntTuple.toNat, NatTuple.Lt, Prod.lex_def, uint_lt, uint_eq,
      Classical.not_and_iff_not_or_not, Classical.not_not, not_or, Nat.lt_eq]

/-- `equals` holds at a measure's own value. -/
theorem holds_equals {Γ : Ctx} (σ : State C Γ) : {n : Nat} → (m : LoopMetrics C Γ n) →
    {xs : UIntTuple n} → LoopLex.readMetrics σ m = some xs → holds σ (equals m xs)
  | 0, .nil, _, _ => trivial
  | _ + 1, .cons a as, _, h => by
    obtain ⟨ha, hs⟩ := read_cons h
    exact ⟨(holds_eq_of_eval (a := a.lower) (b := .app0 (.lit _)) ha rfl).2 rfl,
      holds_equals σ as hs⟩

/-- A measure is defined within the bound every measure has. -/
theorem inBox_words {Γ : Ctx} (σ : State C Γ) : {n : Nat} → (m : LoopMetrics C Γ n) →
    {v : NatTuple n} → LoopMetrics.eval σ m = .ok v → InBox (words n) v
  | 0, .nil, _, _ => trivial
  | n + 1, .cons a as, v, h => by
    change (a.evalT σ >>= fun x => LoopMetrics.eval σ as >>= fun vs =>
      pure (x.1.toNat, vs)) = .ok v at h
    obtain ⟨x, _, h⟩ := tbind_ok_inv h
    obtain ⟨vs, hs, h⟩ := tbind_ok_inv h
    cases h
    have hx := PrimTy.uint_nonneg x
    have hb := uint_bounds x
    exact ⟨show x.1.toNat < 2 ^ 256 by omega, inBox_words σ as hs⟩

/-- The least value of a measure. -/
def zeros : (n : Nat) → UIntTuple n
  | 0 => ()
  | n + 1 => (⟨0, by decide⟩, zeros n)

theorem weight_zeros : {n : Nat} → (b : NatTuple n) → weight b (zeros n).toNat = 0
  | 0, _ => rfl
  | n + 1, b => by
    show 0 * size b.2 + weight b.2 (zeros n).toNat = 0
    rw [weight_zeros b.2, Nat.zero_mul]

namespace RecGroup

variable {ι : Type} {n : Nat} {F : RecGroup C ι n}

/-- The rank is within the bound where `requires` holds. -/
theorem Defined.rank_inBox (h : F.Defined) {i : ι} {σ : State C (F.ps i)}
    (hr : holds σ (F.requires i)) : InBox F.bound (F.rank i σ) := by
  obtain ⟨v, hv, hb⟩ := h i σ hr
  rwa [RecGroup.rank, LoopMetrics.rank_of_eval _ _ hv]

/-- The measure's value there, as words. -/
theorem Defined.read (h : F.Defined) {i : ι} {σ : State C (F.ps i)}
    (hr : holds σ (F.requires i)) :
    ∃ xs, LoopLex.readMetrics σ (F.measure i) = some xs ∧ xs.toNat = F.rank i σ := by
  obtain ⟨v, hv, _⟩ := h i σ hr
  obtain ⟨xs, hx, he⟩ := LoopLex.readMetrics_of_eval σ _ hv
  exact ⟨xs, hx, by rw [he, RecGroup.rank, LoopMetrics.rank_of_eval _ _ hv]⟩

variable [DecidableEq ι]

/-- **The total rule over runs.** -/
theorem Decreases.returns (h : F.Decreases) (i : ι) (D : Nat) (σ : State C (F.ps i))
    (hr : holds σ (F.requires i)) (hw : weight F.bound (F.rank i σ) < D) :
    F.Returns i (F.callBody D i ()) σ :=
  unroll_induct (F := F) (base := fun _ => Prog.recBase) (base' := fun _ => Prog.recBase) (D := D)
    (fun i m b _ => ∀ σ : State C (F.ps i), holds σ (F.requires i) →
      weight F.bound (F.rank i σ) < m → F.Returns i b σ)
    (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
    (fun hm hP σ hr hw => hP σ hr (Nat.lt_of_lt_of_le hw hm))
    (fun i _ d t _ ih σ hr hw => h.frame i d t σ hr fun j τ hj hlt =>
      ih j τ hj (Nat.lt_of_lt_of_le (weight_lt (h.defined.rank_inBox hj) hlt) (Nat.le_of_lt_succ hw)))
    i σ hr hw

/-- A frame of `i` with `m` frames above a divergent one: the diamond contract
at the states whose measure weighs less than `m`, within its mutability. -/
def DiamondBelow (F : RecGroup C ι n) (μ : ι → Mutability) (i : ι) (m : Nat) (b : F.Body i) :
    Prop :=
  (∀ {Γ Γ' : Ctx} (ret : CallRet Γ (F.rs i) Γ') (σ : State C (F.ps i)), holds σ (F.requires i) →
    weight F.bound (F.rank i σ) < m →
    Modality.diamond.afterRunTR (fun τ => holds (τ.withOlds (F.rs i) σ.net σ.storage) (F.ensures i))
      ((Prog.run (ret.enterT σ).st b).map fun o => o.st.drop b.ext)) ∧
  Prog.within (μ i) b = true ∧ writesRets (F.rs i).length b = true

omit [DecidableEq ι] in
/-- A frame is within its mutability where the frames below are: no call is owed
a contract at the least measure. -/
theorem Measured.within {μ : ι → Mutability} (h : F.Measured μ) (i : ι) (d : ι → Nat)
    (t : (j : ι) → Unit → F.Body j) (ht : ∀ j, Prog.within (μ j) (t j ()) = true ∧
      writesRets (F.rs j).length (t j ()) = true) :
    Prog.within (μ i) (F.body i d t) = true ∧ writesRets (F.rs i).length (F.body i d t) = true :=
  (h.frame i d t (zeros n) fun j => ⟨fun _ τ hτ => by
    obtain ⟨xs, hx, he⟩ := h.defined.read hτ.1
    have hlt := weight_lt (he ▸ h.defined.rank_inBox hτ.1) ((holds_below τ _ _ hx).1 hτ.2)
    rw [weight_zeros] at hlt
    exact absurd hlt (Nat.not_lt_zero _), ht j⟩).2

theorem Measured.diamond {μ : ι → Mutability} (h : F.Measured μ) (i : ι) (D : Nat) :
    F.DiamondBelow μ i D (F.bodyOn (fun _ => diverges) D i ()) := by
  refine unroll_induct (F := F) (base := fun _ => diverges) (base' := fun _ => diverges) (D := D)
    (fun i m b _ => F.DiamondBelow μ i m b) (fun i => ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      by cases μ i <;> rfl, rfl⟩)
    (fun hm hP => ⟨fun ret σ hr hw => hP.1 ret σ hr (Nat.lt_of_lt_of_le hw hm), hP.2⟩)
    (fun i m d t _ ih => ?_) i
  -- a frame entered at `r` by the contracts of the frames below, at smaller measures
  have frame : ∀ r : UIntTuple n, weight F.bound r.toNat ≤ m →
      RecContract (μ i) (F.body i d t) (.and (F.requires i) (equals (F.measure i) r))
        (F.ensures i) .diamond := fun r hm =>
    h.frame i d t r fun j => ⟨fun ret τ hτ => by
      obtain ⟨xs, hx, he⟩ := h.defined.read hτ.1
      have hlt := (holds_below τ _ r hx).1 hτ.2
      rw [he] at hlt
      exact (ih j).1 ret τ hτ.1
        (Nat.lt_of_lt_of_le (weight_lt (h.defined.rank_inBox hτ.1) hlt) hm), (ih j).2⟩
  refine ⟨fun ret σ hr hw => ?_, h.within i d t fun j => (ih j).2⟩
  obtain ⟨xs, hx, he⟩ := h.defined.read hr
  exact (frame xs (by rw [he]; exact Nat.le_of_lt_succ hw)).1 ret σ ⟨hr, holds_equals σ _ hx⟩

/-- The two unrollings differ at their bottom frames only. -/
theorem Measured.callBody_unbounded {μ : ι → Mutability} (h : F.Measured μ) (i : ι) (D : Nat) :
    Unbounded (F.bodyOn (fun _ => diverges) D i ()) (F.callBody D i ()) :=
  unroll_induct (F := F) (base := fun _ => diverges) (base' := fun _ => Prog.recBase) (D := D)
    (fun _ _ b b' => Unbounded b b') (fun _ => .bottom) (fun _ hP => hP)
    (fun i _ d t t' ih => h.unbounded i d t t' ih) i

/-- **The total rule in the calculus.** -/
theorem Measured.returns {μ : ι → Mutability} (h : F.Measured μ) (i : ι) (D : Nat)
    (σ : State C (F.ps i)) (hr : holds σ (F.requires i))
    (hw : weight F.bound (F.rank i σ) < D) : F.Returns i (F.callBody D i ()) σ := by
  intro Γ Γ' ret
  have hu := h.callBody_unbounded i D
  obtain ⟨o, ho, hp⟩ := hu.returns ((h.diamond i D).1 ret σ hr hw)
  exact ⟨o, ho, by rw [← hu.ext]; exact hp⟩

end RecGroup

/-- A call of a body that returns is a statement that returns. -/
theorem returns_call {ι : Type} [DecidableEq ι] {n : Nat} {F : RecGroup C ι n} {i : ι} {D : Nat}
    {Γ Γ' : Ctx} (f : Name) {args : Args C Γ (F.ps i)} (ret : CallRet Γ (F.rs i) Γ')
    {σ : State C Γ} {a : TEnv C σ.H (F.ps i)} (ha : args.evalT σ = .ok a)
    (h : F.Returns i (F.callBody D i ()) (σ.withEnv a)) :
    ∃ b : Out C (ret.enterT (σ.withEnv a)).st.H (F.rs i ++ F.ps i),
      Prog.run (ret.enterT (σ.withEnv a)).st (F.callBody D i ()) = .ok b ∧
      holds ((b.st.drop (F.callBody D i ()).ext).withOlds (F.rs i) σ.net σ.storage)
        (F.ensures i) ∧
      Stmt.run σ (.callRec f D args ret (F.callBody D i)) = .ok
        ⟨b.st.withEnv (ret.leaveT
          (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans b.ext) Γ σ.env)
          (TEnv.take (F.rs i) (TEnv.drop (F.callBody D i ()).ext b.st.env))),
          (ret.enterT (σ.withEnv a)).ext.trans b.ext⟩ := by
  obtain ⟨b, hb, he⟩ := h ret
  refine ⟨b, hb, he, ?_⟩
  show TRun.call args ret (F.callBody D i ()).ext (F.callBody D i ()).runR σ = _
  rw [TRun.call_eq, ha]
  show TRun.callFrom ret _ _ σ _ = _
  unfold TRun.callFrom
  rw [show (F.callBody D i ()).runR _ = _ from hb]
  rfl

end Solidity.TotalRecursion
