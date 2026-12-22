import Solidity.Examples.SpecCollections.Runs
import Solidity.Examples.SpecCollections.Contracts

/-!
# A sort that preserves its array's multiset

An exchange sort in place on a memory `uint[]` of any length: position `i`
receives the least element of the rest.  The run always ends; the loops keep the
array's multiset by `List.set_set_perm` (`seqSwapPreservesMultiset`).
-/

namespace Solidity.Examples.SpecCollections.Sort

open Solidity.SpecCollections Solidity.Examples.SpecCollections.Contracts Solidity.Examples.SpecCollections.Runs

/-! ## Lists -/

/-- The first `i` elements are in order, and no larger than any after them. -/
def Settled (l : List U) (i : Nat) : Prop :=
  ∀ p q x y, p < i → p < q → l[p]? = some x → l[q]? = some y → x.1 ≤ y.1

/-- The element at `i` is no larger than those after it, up to `j`. -/
def LeastTo (l : List U) (i j : Nat) : Prop :=
  ∀ q x y, i < q → q < j → l[i]? = some x → l[q]? = some y → x.1 ≤ y.1

/-- One more position is settled once it holds the least element of the rest. -/
theorem Settled.succ {l : List U} {i : Nat} (h : Settled l i) (h' : LeastTo l i l.length) :
    Settled l (i + 1) := by
  intro p q x y hp hq hx hy
  by_cases e : p = i
  · subst e; exact h' q x y hq (List.getElem?_eq_some_iff.1 hy).1 hx hy
  · exact h p q x y (by omega) hq hx hy

variable {l : List U} {i j : Nat} {x y : U}

/-- The next element is no smaller. -/
theorem LeastTo.keep (h : LeastTo l i j) (hx : l[i]? = some x) (hy : l[j]? = some y)
    (hle : ¬ y.1 < x.1) : LeastTo l i (j + 1) := by
  intro q x' y' hq hj hx' hy'
  by_cases e : q = j
  · subst e; cases hx.symm.trans hx'; cases hy.symm.trans hy'; omega
  · exact h q x' y' hq (by omega) hx' hy'

/-- The exchanged list. -/
theorem get_swap (hij : i < j) (hx : l[i]? = some x) (hy : l[j]? = some y) (q : Nat) :
    ((l.set i y).set j x)[q]? = if q = j then some x else if q = i then some y else l[q]? := by
  have hi := (List.getElem?_eq_some_iff.1 hx).1
  have hj := (List.getElem?_eq_some_iff.1 hy).1
  rw [List.getElem?_set, List.getElem?_set, List.length_set]
  by_cases e : q = j
  · subst e; rw [if_pos rfl, if_pos rfl, if_pos hj]
  · rw [if_neg (Ne.symm e), if_neg e]
    by_cases e : q = i
    · subst e; rw [if_pos rfl, if_pos rfl, if_pos hi]
    · rw [if_neg (Ne.symm e), if_neg e]

/-- An exchange past `i` keeps the settled positions. -/
theorem Settled.swap (h : Settled l i) (hij : i < j) (hx : l[i]? = some x)
    (hy : l[j]? = some y) : Settled ((l.set i y).set j x) i := by
  intro p q a b hp hq ha hb
  rw [get_swap hij hx hy] at ha hb
  rw [if_neg (by omega), if_neg (by omega)] at ha
  split at hb
  · cases hb; exact h p i a x hp hp ha hx
  · split at hb
    · cases hb; exact h p j a y hp (by omega) ha hy
    · exact h p q a b hp hq ha hb

/-- After an exchange the smaller element is at `i`. -/
theorem LeastTo.swap (h : LeastTo l i j) (hij : i < j) (hx : l[i]? = some x)
    (hy : l[j]? = some y) (hlt : y.1 < x.1) : LeastTo ((l.set i y).set j x) i (j + 1) := by
  intro q a b hq hj ha hb
  rw [get_swap hij hx hy] at ha hb
  rw [if_neg (by omega), if_pos rfl] at ha
  cases ha
  split at hb
  · cases hb; omega
  · rw [if_neg (by omega)] at hb
    have := h q x b hq (by omega) hx hb
    omega

/-- An exchange permutes the list. -/
theorem perm_swap (hx : l[i]? = some x) (hy : l[j]? = some y) :
    ((l.set i y).set j x).Perm l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  exact List.set_set_perm hi hj

/-! ## The loops -/

/-- The callee's locals: `j`, `i` and `a`. -/
abbrev InnerCtx : Ctx := [.val .uint, .val .uint, .mem WordArray]

/-- What the inner loop keeps at `i`. -/
def Inner {C : Contract} (l₀ : List U) (k : Nat) (i : U) (t : State C InnerCtx) : Prop :=
  ∃ l, Holds t (.there (.there .here)) k l ∧ l.Perm l₀ ∧ (TEnv.get (.there .here) t.env : U) = i ∧
    Settled l i.1.toNat ∧ i.1.toNat < (TEnv.get .here t.env : U).1.toNat ∧
    (TEnv.get .here t.env : U).1.toNat ≤ l.length ∧
    LeastTo l i.1.toNat (TEnv.get .here t.env : U).1.toNat

/-- What the outer loop keeps. -/
def Outer {C : Contract} (l₀ : List U) (k : Nat) (t : State C [.val .uint, .mem WordArray]) : Prop :=
  ∃ l, Holds t (.there .here) k l ∧ l.Perm l₀ ∧ Settled l (TEnv.get .here t.env : U).1.toNat ∧
    (TEnv.get .here t.env : U).1.toNat ≤ l.length

/-- `sort(a)` ends with `a` a permutation of itself, in order. -/
theorem sort_ends {s : State ExchangeSort [.mem WordArray]} {k : Nat} {l₀ : List U}
    (h : Holds s .here k l₀) :
    Ends s sortCall.runC fun t => ∃ l, Holds t (.there .here) k l ∧ l.Perm l₀ ∧
      Settled l l.length := by
  refine .seq (.declAlias (hm' := rfl) h fun s h h' => .seq (.mono (.callWords h h' fun s h => ?_)
    fun t ht => .nil ht))
  refine .seq (.declLocal rfl (.seq (.loop (Outer l₀ k)
    (fun t => l₀.length - (TEnv.get .here t.env : U).1.toNat) ?_ ?_)))
  · exact ⟨l₀, h, .refl _, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), Nat.zero_le _⟩
  intro t ⟨l, ht, hp, hs, hle⟩
  have hlen := hp.length_eq
  obtain ⟨n, hn, hne⟩ := eval_mlen ht
  refine Or.imp ?_ ?_ (Decidable.em (¬ (TEnv.get .here t.env : U).1 < n.1))
  · intro hc
    refine ⟨(eval_lt rfl hn).trans (congrArg _ (decide_eq_false hc)), .nil ⟨l, ht, hp, ?_⟩⟩
    have := PrimTy.uint_nonneg (TEnv.get .here t.env)
    rwa [show (TEnv.get .here t.env : U).1.toNat = l.length by omega] at hs
  · intro hc
    have hc := Decidable.not_not.1 hc
    refine ⟨(eval_lt rfl hn).trans (congrArg _ (decide_eq_true hc)), ?_⟩
    generalize hi₀ : (TEnv.get .here t.env : U) = i at *
    have hi0 := PrimTy.uint_nonneg i
    have hb := ht.length_lt
    obtain ⟨j₀, hj, hj₀⟩ := eval_addOne (a := .simple (.local (.here (Γ := [.mem WordArray]))))
      (b := Val.simple (.lit 1 rfl)) (s := t) (ha := rfl) (hr := rfl) (x := i) (y := ⟨1, rfl⟩)
      (congrArg _ hi₀) rfl (by show i.1 + 1 < _; omega)
    have hj₀ : j₀.1 = i.1 + 1 := hj₀
    refine .seq (.declLocal hj (.seq (.loop (Inner l₀ k i)
      (fun t => l₀.length - (TEnv.get .here t.env : U).1.toNat) ?_ ?_)))
    · refine ⟨l, ht, hp, hi₀, hs, ?_, ?_, ?_⟩
      · show _ < j₀.1.toNat; omega
      · show j₀.1.toNat ≤ _; omega
      · intro q _ _ h1 h2
        exfalso
        have h2 : q < j₀.1.toNat := h2
        omega
    have hir : i.1.toNat < l₀.length := by omega
    have hr : ∀ i' : U, i'.1 = i.1 + 1 →
        l₀.length - i'.1.toNat < l₀.length - (TEnv.get .here t.env : U).1.toNat := by
      intro i' h; rw [hi₀]; omega
    clear hj
    clear hn hne hc hs hp hlen hb ht hle
    intro t ⟨l, ht, hp, hi, hs, hij, hle, hl⟩
    have hlen := hp.length_eq
    have hb := ht.length_lt
    have hj0 := PrimTy.uint_nonneg (TEnv.get .here t.env)
    obtain ⟨n, hn, hne⟩ := eval_mlen ht
    obtain ⟨j, hj⟩ : ∃ j : U, TEnv.get .here t.env = j := ⟨_, rfl⟩
    rw [hj] at hij hle hl hj0
    by_cases hc : j.1 < n.1
    · refine .inr ⟨(eval_lt (congrArg _ hj) hn).trans (congrArg _ (decide_eq_true hc)), .seq ?_⟩
      have hil : i.1.toNat < l.length := by omega
      have hjl : j.1.toNat < l.length := by omega
      have hx := List.getElem?_eq_getElem hil
      have hy := List.getElem?_eq_getElem hjl
      generalize l[i.1.toNat] = x at hx
      generalize l[j.1.toNat] = y at hy
      have next : ∀ (u : State ExchangeSort InnerCtx) l', Holds u (.there (.there .here)) k l' →
          l'.Perm l → (TEnv.get (.there .here) u.env : U) = i → (TEnv.get .here u.env : U) = j →
          Settled l' i.1.toNat → LeastTo l' i.1.toNat (j.1.toNat + 1) →
          Ends u (TRun.seq (TRun.incDec .postInc (.local (p := .uint) .here)) TRun.nil) fun u =>
            Inner l₀ k i (u.drop .refl) ∧ l₀.length - (TEnv.get .here (u.drop .refl).env : U).1.toNat <
              l₀.length - (TEnv.get .here t.env : U).1.toNat := by
        intro u l' hu hp' hi' hj' hs' hl'
        have hlen' := hp'.length_eq
        refine .seq (.incLocal (by rw [hj']; omega) fun j' h => .nil ⟨⟨l', hu, hp'.trans hp, hi', hs', ?_, ?_, ?_⟩, ?_⟩)
        all_goals rw [hj'] at h
        · show _ < j'.1.toNat; omega
        · show j'.1.toNat ≤ _; omega
        · show LeastTo l' _ j'.1.toNat
          rwa [show j'.1.toNat = j.1.toNat + 1 by omega]
        · show _ - j'.1.toNat < _; rw [hj]; omega
      have hyv := eval_elem (hm := rfl) (i := .local .here) ht (by
        show l[(TEnv.get .here t.env : U).1.toNat]? = _; rw [hj]; exact hy)
      have hxv := eval_elem (hm := rfl) (i := .local (.there .here)) ht (by
        show l[(TEnv.get (.there .here) t.env : U).1.toNat]? = _; rw [hi]; exact hx)
      refine .ite (eval_lt hyv hxv) ?_
      by_cases hlt : y.1 < x.1
      · rw [decide_eq_true hlt]
        refine (if_pos rfl).mpr (.seq (.declLocal hxv (.seq (.assignElem (k := k) (l := l) (x := y)
          (m := .there (.there (.there .here))) ht ?_ ?_ fun hp' hu =>
          .seq (.assignElem (k := k) hu ?_ (x := x) rfl fun hp'' hu' => .nil ?_)))))
        · show (TEnv.get (.there .here) t.env : U).1.toNat < _; rw [hi]; exact hil
        · exact eval_elem (hm := rfl) (i := .local (.there .here)) (s := t.push (t := .val .uint) x)
            (m := .there (.there (.there .here))) ht (by
              show l[(TEnv.get .here t.env : U).1.toNat]? = _; rw [hj]; exact hy)
        · show (TEnv.get .here t.env : U).1.toNat < _; rw [hj, List.length_set]; exact hjl
        · change Holds _ _ k ((l.set (TEnv.get (.there .here) t.env : U).1.toNat y).set
            (TEnv.get .here t.env : U).1.toNat x) at hu'
          rw [hi, hj] at hu'
          exact next ((t.withHeap hp').withHeap hp'') _ hu' (perm_swap hx hy) hi hj
            (hs.swap hij hx hy) (hl.swap hij hx hy hlt)
      · rw [decide_eq_false hlt]
        refine (if_neg Bool.false_ne_true).mpr (.nil ?_)
        exact (next t _ ht (.refl _) hi hj hs (hl.keep hx hy hlt))
    · refine .inl ⟨(eval_lt (congrArg _ hj) hn).trans (congrArg _ (decide_eq_false hc)),
        .seq (.incLocal (by rw [hi]; omega) fun i' hi' => .nil ⟨⟨l, ht, hp, ?_, ?_⟩, ?_⟩)⟩
      all_goals rw [hi] at hi'
      · show Settled l i'.1.toNat
        rw [show i'.1.toNat = i.1.toNat + 1 by omega]
        refine hs.succ ?_
        rwa [show j.1.toNat = l.length by omega] at hl
      · show i'.1.toNat ≤ _; omega
      · exact hr i' hi'

/-- A list settled throughout is in order. -/
theorem Settled.le {l : List U} (h : Settled l l.length) {p q : Nat} {x y : U} (hpq : p < q)
    (hx : l[p]? = some x) (hy : l[q]? = some y) : x.1 ≤ y.1 :=
  h p q x y (List.getElem?_eq_some_iff.1 hx).1 hpq hx hy

/-- `sortSpec` under both modalities. -/
theorem sort_spec (m : Modality) (s : State ExchangeSort [.mem WordArray]) :
    (sortSpec m).sat s () := by
  intro hw
  obtain ⟨l₀, h₀⟩ := sat_wd.1 hw
  obtain ⟨k, hk⟩ := holds_iff.1 h₀
  refine ⟨MSet.ofList l₀, eval_app1.2 ⟨l₀, h₀, rfl⟩, ((sort_ends hk).mono ?_).sat m⟩
  rintro t ⟨l, hl, hp, hs⟩
  refine ⟨sat_eq.2 ⟨MSet.ofList l₀, eval_app1.2 ⟨l, holds_iff.2 ⟨k, hl⟩, MSet.ofList_eq.2 hp⟩, rfl⟩,
    fun i j hij => ?_⟩
  have hl : Holds ((t.push (t := .val .uint) i).push (t := .val .uint) j)
    (.there (.there (.there .here))) k l := hl
  have hl := holds_iff (Δ := [.mset .uint]) (ρ := (MSet.ofList l₀, ())).2 ⟨k, hl⟩
  obtain ⟨h₁, h₂⟩ := sat_and.1 hij
  obtain ⟨_, ha, _, hb, h₁⟩ := sat_lt.1 h₁
  obtain ⟨_, hc, _, hd, h₂⟩ := sat_lt.1 h₂
  obtain ⟨_, ha', rfl⟩ := eval_index.1 ha
  obtain ⟨_, hb', rfl⟩ := eval_index.1 hb
  obtain ⟨_, hc', rfl⟩ := eval_index.1 hc
  obtain ⟨_, hd', rfl⟩ := eval_len.1 hd
  cases ha'; cases hb'; cases hc'
  cases hl.symm.trans hd'
  have h₁ : i.1 < j.1 := h₁
  have h₂ : j.1 < (l.length : Int) := h₂
  have hi := PrimTy.uint_nonneg i
  have hj := PrimTy.uint_nonneg j
  have hx := List.getElem?_eq_getElem (l := l) (i := i.1.toNat) (by omega)
  have hy := List.getElem?_eq_getElem (l := l) (i := j.1.toNat) (by omega)
  exact sat_le.2 ⟨_, eval_app1.2 ⟨_, eval_get.2 ⟨l, hl, i.1, eval_index.2 ⟨i, rfl, rfl⟩, hi, hx⟩, rfl⟩,
    _, eval_app1.2 ⟨_, eval_get.2 ⟨l, hl, j.1, eval_index.2 ⟨j, rfl, rfl⟩, hj, hy⟩, rfl⟩,
    hs.le (by omega) hx hy⟩

end Solidity.Examples.SpecCollections.Sort
