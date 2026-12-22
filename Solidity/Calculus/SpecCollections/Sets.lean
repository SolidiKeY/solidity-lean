import Solidity.Calculus.SpecCollections.Definedness

/-!
# The laws of finite sets and multisets

Sets follow KeY's `locSetsRules.key` (`elementOfUnion`, `equalityToElementOf`,
…).  KeY has no multiset; its `seqPerm` is equality of two sequences' multisets,
and `seqSwapPreservesMultiset` is its `seqPermFromSwap`.
-/

namespace Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {p : PrimTy}

theorem elems_mem {s : CSrt} (d : Dom s p) (a : p.Denote) (S : s.Den) :
    (FSet.ofMSet (d.elems S)).Mem a ↔ (d.elems S).Mem a := FSet.mem_ofMSet

/-! ## Sets -/

/-- `elementOfEmpty`. -/
theorem elementOfEmpty (x : CTm C Γ Δ (.val p)) :
    dl{cterm x ∈ set[(.seq : Dom (.seq p) p)](seqEmpty) ⇝ false} := by
  intro σ ρ v
  coll_cases x
  refine fun h => h ▸ congrArg some (decide_eq_false ?_).symm
  exact fun h => List.not_mem_nil (FSet.mem_ofMSet.1 h)

/-- `elementOfSingleton`. -/
theorem elementOfSingleton (x y : CTm C Γ Δ (.val p)) : dl{cterm x ∈ set([y]) ⇝ x == y} := by
  intro σ ρ v
  coll_cases x, y
  exact fun h => h ▸ congrArg some
    (decide_eq_decide.2 (FSet.mem_ofMSet.trans List.mem_singleton)).symm

/-- A member of the set of a collection is a member of it. -/
theorem elementOfSetOf {s : CSrt} (d : Dom s p) (x : CTm C Γ Δ (.val p)) (S : CTm C Γ Δ s) :
    dl{cterm x ∈ set[d](S) ⇝ x ∈[d] S} := by
  intro σ ρ v
  coll_cases x, S
  exact fun h => h ▸ congrArg some (decide_eq_decide.2 FSet.mem_ofMSet).symm

/-- `elementOfUnion`. -/
theorem elementOfUnion (x : CTm C Γ Δ (.val p)) (s t : CTm C Γ Δ (.set p)) :
    dl{cterm x ∈ (s ∪ t) ⇝ (x ∈ s) ∨ (x ∈ t)} := by
  intro σ ρ v h
  obtain ⟨a, ha, _, h, e⟩ := eval_app2.1 h
  obtain ⟨l, hl, l', hl', h⟩ := eval_app2.1 h
  cases h
  refine eval_or (eval_app2.2 ⟨a, ha, l, hl, rfl⟩) (eval_app2.2 ⟨a, ha, l', hl', rfl⟩) ?_
  refine Eq.trans ?_ (Option.some.inj e)
  exact (Bool.decide_or _ _).symm.trans (decide_eq_decide.2 FSet.mem_union.symm)

/-- `elementOfIntersect`. -/
theorem elementOfIntersect (x : CTm C Γ Δ (.val p)) (s t : CTm C Γ Δ (.set p)) :
    dl{cterm x ∈ (s ∩ t) ⇝ (x ∈ s) ∧ (x ∈ t)} := by
  intro σ ρ v h
  obtain ⟨a, ha, _, h, e⟩ := eval_app2.1 h
  obtain ⟨l, hl, l', hl', h⟩ := eval_app2.1 h
  cases h
  refine eval_and (eval_app2.2 ⟨a, ha, l, hl, rfl⟩) (eval_app2.2 ⟨a, ha, l', hl', rfl⟩) ?_
  refine Eq.trans ?_ (Option.some.inj e)
  exact (Bool.decide_and _ _).symm.trans (decide_eq_decide.2 FSet.mem_inter.symm)

/-- `elementOfSetMinus`. -/
theorem elementOfSetMinus (x : CTm C Γ Δ (.val p)) (s t : CTm C Γ Δ (.set p)) :
    dl{cterm x ∈ (s \ t) ⇝ (x ∈ s) ∧ ¬(x ∈ t)} := by
  intro σ ρ v h
  obtain ⟨a, ha, _, h, e⟩ := eval_app2.1 h
  obtain ⟨l, hl, l', hl', h⟩ := eval_app2.1 h
  cases h
  refine eval_and (eval_app2.2 ⟨a, ha, l, hl, rfl⟩) (eval_not (eval_app2.2 ⟨a, ha, l', hl', rfl⟩)) ?_
  refine Eq.trans ?_ (Option.some.inj e)
  rw [← decide_not]
  exact (Bool.decide_and _ _).symm.trans (decide_eq_decide.2 FSet.mem_diff.symm)

/-- `subsetToElementOf`. -/
theorem subsetToElementOf (s t : CTm C Γ Δ (.set p)) :
    dl{cfml s ⊆ t ⇝ wd(s) & wd(t) & (∀ x : p; x ∈ ‹s.up› -> x ∈ ‹t.up›)} := by
  intro σ ρ
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, h⟩ := eval_app2.1 h
    refine ⟨sat_wd.2 ⟨a, ha⟩, sat_wd.2 ⟨b, hb⟩, fun v hv => ?_⟩
    obtain ⟨w, hw, a', ha', hm⟩ := sat_mem.1 hv
    cases hw; cases ha.symm.trans ((CTm.eval_up ρ σ v s).symm.trans ha')
    exact sat_mem.2 ⟨v, rfl, b, (CTm.eval_up ρ σ v t).trans hb,
      of_decide_eq_true (MSet.all_iff.1 (Option.some.inj h) v hm)⟩
  · rintro ⟨hs, ht, h⟩
    obtain ⟨a, ha⟩ := sat_wd.1 hs
    obtain ⟨b, hb⟩ := sat_wd.1 ht
    refine eval_app2.2 ⟨a, ha, b, hb, congrArg some (MSet.all_iff.2 fun v hv => ?_)⟩
    obtain ⟨w, hw, b', hb', hm⟩ :=
      sat_mem.1 (h v (sat_mem.2 ⟨v, rfl, a, (CTm.eval_up ρ σ v s).trans ha, hv⟩))
    cases hw; cases hb.symm.trans ((CTm.eval_up ρ σ v t).symm.trans hb')
    exact decide_eq_true hm

/-- `equalityToElementOf`: two sets are equal iff they have the same members. -/
theorem equalityToElementOf (s t : CTm C Γ Δ (.set p)) :
    dl{cfml s == t ⇝ (s ⊆ t) & (t ⊆ s)} := by
  intro σ ρ
  refine Iff.trans ?_ (and_congr (subsetToElementOf s t σ ρ) (subsetToElementOf t s σ ρ)).symm
  constructor
  · intro h
    obtain ⟨a, ha, hb⟩ := sat_eq.1 h
    have key : ∀ {s t : CTm C Γ Δ (.set p)}, s.eval ρ σ = some a → t.eval ρ σ = some a →
        (dl{cfml wd(s) & wd(t) & (∀ x : p; x ∈ ‹s.up› -> x ∈ ‹t.up›)}).sat σ ρ :=
      fun {s t} ha hb => (subsetToElementOf s t σ ρ).1 (eval_app2.2 ⟨a, ha, a, hb,
        congrArg some (MSet.all_iff.2 fun v hv => decide_eq_true hv)⟩)
    exact ⟨key ha hb, key hb ha⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨a, ha, b, hb, h₁⟩ := eval_app2.1 ((subsetToElementOf s t σ ρ).2 h₁)
    obtain ⟨b', hb', a', ha', h₂⟩ := eval_app2.1 ((subsetToElementOf t s σ ρ).2 h₂)
    cases ha.symm.trans ha'; cases hb.symm.trans hb'
    refine sat_eq.2 ⟨a, ha, hb.trans (congrArg some (FSet.ext fun v => ⟨?_, ?_⟩))⟩
    · exact fun hv => of_decide_eq_true (MSet.all_iff.1 (Option.some.inj h₂) v hv)
    · exact fun hv => of_decide_eq_true (MSet.all_iff.1 (Option.some.inj h₁) v hv)

/-- Inclusion–exclusion. -/
theorem cardOfUnion (s t : CTm C Γ Δ (.set p)) : dl{cterm |s ∪ t| + |s ∩ t| ⇝ |s| + |t|} := by
  intro σ ρ v
  coll_cases s, t
  rename_i a b
  refine fun h => h ▸ congrArg some ?_
  have := FSet.card_union a b
  exact (congrArg Int.ofNat this).symm

/-- A set grown by one element: larger by one exactly where the element is new. -/
theorem cardOfInsert (s : CTm C Γ Δ (.set p)) (x : CTm C Γ Δ (.val p)) :
    dl{cterm |s ∪ set([x])| ⇝ (x ∈ s) ? |s| : |s| + 1} := by
  intro σ ρ v h
  obtain ⟨_, hs, rfl⟩ := eval_app1.1 h
  obtain ⟨a, ha, _, hs, h⟩ := eval_app2.1 hs
  obtain ⟨_, hx, rfl⟩ := eval_app1.1 hs
  obtain ⟨u, hu, rfl⟩ := eval_singleton.1 hx
  cases h
  have hc := eval_app1 (o := .card .set).2 ⟨a, ha, rfl⟩
  refine eval_ite.2 ⟨decide (FSet.Mem u a), eval_app2.2 ⟨u, hu, a, ha, rfl⟩, ?_⟩
  have e := FSet.card_insert a u
  by_cases hm : FSet.Mem u a
  · rw [if_pos hm] at e
    rw [decide_eq_true hm]
    exact hc.trans (congrArg some (congrArg Int.ofNat e).symm)
  · rw [if_neg hm] at e
    rw [decide_eq_false hm]
    exact (eval_arith hc (m := 1) rfl).1 (congrArg Int.ofNat e).symm

/-- A collection's set is no larger than it. -/
theorem cardOfSetOf {s : CSrt} (d : Dom s p) (S : CTm C Γ Δ s) :
    dl{cfml |set[d](S)| <= |S|[d] ⇝ wd(S)} := by
  intro σ ρ
  constructor
  · intro h
    obtain ⟨_, _, _, h, _⟩ := sat_le.1 h
    obtain ⟨a, ha, _⟩ := eval_app1.1 h
    exact sat_wd.2 ⟨a, ha⟩
  · intro h
    obtain ⟨a, ha⟩ := sat_wd.1 h
    exact sat_le.2 ⟨_, eval_app1.2 ⟨_, eval_app1.2 ⟨a, ha, rfl⟩, rfl⟩, _, eval_app1.2 ⟨a, ha, rfl⟩,
      Int.ofNat_le.2 (FSet.card_ofMSet_le _)⟩

/-! ## Multisets -/

/-- `m`'s elements are the values that occur in it. -/
theorem elementOfMset (x : CTm C Γ Δ (.val p)) (m : CTm C Γ Δ (.mset p)) :
    dl{cterm x ∈ m ⇝ 0 < count(m, x)} := by
  intro σ ρ v
  coll_cases x, m
  exact fun h => h ▸ congrArg some
    (decide_eq_decide.2 (MSet.mem_iff_count.trans Int.natCast_pos.symm)).symm

/-- A member of the multiset of a collection is a member of it. -/
theorem elementOfMsetOf {s : CSrt} (d : Dom s p) (x : CTm C Γ Δ (.val p)) (S : CTm C Γ Δ s) :
    dl{cterm x ∈ multiset[d](S) ⇝ x ∈[d] S} := by
  intro σ ρ v
  coll_cases x, S
  exact fun h => h

/-- The multiset of a collection has its cardinality. -/
theorem cardOfMsetOf {s : CSrt} (d : Dom s p) (S : CTm C Γ Δ s) :
    dl{cterm |multiset[d](S)| ⇝ |S|[d]} := by
  intro σ ρ v
  coll_cases S
  exact fun h => h

theorem cardOfMsetUnion (m n : CTm C Γ Δ (.mset p)) : dl{cterm |m ⊎ n| ⇝ |m| + |n|} := by
  intro σ ρ v
  coll_cases m, n
  exact fun h => h ▸ congrArg some (congrArg Int.ofNat (MSet.card_add _ _)).symm

theorem msetOfSeqConcat (s t : CTm C Γ Δ (.seq p)) :
    dl{cterm multiset(s ++ t) ⇝ multiset(s) ⊎ multiset(t)} := by
  intro σ ρ v
  coll_cases s, t
  exact fun h => h

theorem countOfSingleton (x y : CTm C Γ Δ (.val p)) :
    dl{cterm count(multiset([x]), y) ⇝ (x == y) ? 1 : 0} := by
  intro σ ρ v h
  obtain ⟨_, h, b, hb, e⟩ := eval_app2.1 h
  obtain ⟨_, hs, rfl⟩ := eval_app1.1 h
  obtain ⟨a, ha, rfl⟩ := eval_singleton.1 hs
  cases e
  refine eval_ite.2 ⟨decide (a = b), eval_app2.2 ⟨a, ha, b, hb, rfl⟩, ?_⟩
  show _ = some (((List.count b [a] : Nat) : Int))
  rw [List.count_singleton]
  by_cases h : a = b
  · subst h; rw [decide_eq_true rfl, beq_self_eq_true]; rfl
  · rw [decide_eq_false h, beq_false_of_ne h]; rfl

theorem countOfMsetUnion (m n : CTm C Γ Δ (.mset p)) (x : CTm C Γ Δ (.val p)) :
    dl{cterm count(m ⊎ n, x) ⇝ count(m, x) + count(n, x)} := by
  intro σ ρ v
  coll_cases m, n, x
  exact fun h => h ▸ congrArg some (congrArg Int.ofNat (MSet.count_add _ _ _)).symm

theorem countOfMsetInter (m n : CTm C Γ Δ (.mset p)) (x : CTm C Γ Δ (.val p)) :
    dl{cterm count(m ⊓ n, x) ⇝ (count(m, x) <= count(n, x)) ? count(m, x) : count(n, x)} := by
  intro σ ρ v h
  obtain ⟨_, h, a, ha, e⟩ := eval_app2.1 h
  obtain ⟨m, hm, n, hn, h⟩ := eval_app2.1 h
  cases h; cases e
  have h₁ := eval_app2 (o := .count).2 ⟨m, hm, a, ha, rfl⟩
  have h₂ := eval_app2 (o := .count).2 ⟨n, hn, a, ha, rfl⟩
  refine eval_ite.2 ⟨decide ((MSet.count a m : Int) ≤ MSet.count a n),
    eval_app2.2 ⟨_, h₁, _, h₂, rfl⟩, ?_⟩
  have e : (MSet.count a (MSet.inter m n) : Int) = _ := congrArg Int.ofNat (MSet.count_inter a m n)
  by_cases h : (MSet.count a m : Int) ≤ MSet.count a n
  · rw [decide_eq_true h]
    exact h₁.trans (congrArg some (e.trans (congrArg Int.ofNat (Nat.min_eq_left (Int.ofNat_le.1 h)))).symm)
  · rw [decide_eq_false h]
    exact h₂.trans (congrArg some (e.trans (congrArg Int.ofNat (Nat.min_eq_right (by omega)))).symm)

theorem countOfMsetMinus (m n : CTm C Γ Δ (.mset p)) (x : CTm C Γ Δ (.val p)) :
    dl{cterm count(m ∸ n, x) ⇝ (count(n, x) <= count(m, x)) ? count(m, x) - count(n, x) : 0} := by
  intro σ ρ v h
  obtain ⟨_, h, a, ha, e⟩ := eval_app2.1 h
  obtain ⟨m, hm, n, hn, h⟩ := eval_app2.1 h
  cases h; cases e
  have h₁ := eval_app2 (o := .count).2 ⟨m, hm, a, ha, rfl⟩
  have h₂ := eval_app2 (o := .count).2 ⟨n, hn, a, ha, rfl⟩
  refine eval_ite.2 ⟨decide ((MSet.count a n : Int) ≤ MSet.count a m),
    eval_app2.2 ⟨_, h₂, _, h₁, rfl⟩, ?_⟩
  have e : (MSet.count a (MSet.diff m n) : Int) = _ := congrArg Int.ofNat (MSet.count_diff a m n)
  by_cases h : (MSet.count a n : Int) ≤ MSet.count a m
  · rw [decide_eq_true h]
    refine (eval_arith h₁ h₂).2 (Eq.trans ?_ e.symm)
    exact (Int.ofNat_sub (Int.ofNat_le.1 h)).symm
  · rw [decide_eq_false h]
    refine congrArg some (Eq.trans ?_ e.symm)
    exact (congrArg Int.ofNat (Nat.sub_eq_zero_of_le (by omega))).symm

theorem countOfMsetUpd (m : CTm C Γ Δ (.mset p)) (x y : CTm C Γ Δ (.val p)) (i : CTm C Γ Δ .int) :
    dl{cterm count(msetUpdate(m, x, i), y) ⇝ (y == x) ? i : count(m, y)} := by
  intro σ ρ v h
  obtain ⟨_, h, b, hb, e⟩ := eval_app2.1 h
  obtain ⟨m, hm, a, ha, n, hn, h⟩ := eval_app3.1 h
  obtain ⟨h0, rfl⟩ := ite_some h
  cases e
  refine eval_ite.2 ⟨decide (b = a), eval_app2.2 ⟨b, hb, a, ha, rfl⟩, ?_⟩
  have e : (MSet.count b (MSet.update m a (Int.toNat n)) : Int) = _ :=
    congrArg Int.ofNat (MSet.count_update m a b (Int.toNat n))
  by_cases h : b = a
  · rw [if_pos h] at e
    rw [decide_eq_true h]
    exact hn.trans (congrArg some (e.trans (Int.toNat_of_nonneg h0)).symm)
  · rw [if_neg h] at e
    rw [decide_eq_false h]
    exact eval_app2.2 ⟨m, hm, b, hb, congrArg some e.symm⟩

/-- Two multisets are equal iff every value occurs in both equally often. -/
theorem equalityToCount (m n : CTm C Γ Δ (.mset p)) :
    dl{cfml m == n ⇝ wd(m) & wd(n) & (∀ x : p; count(‹m.up›, x) == count(‹n.up›, x))} := by
  intro σ ρ
  constructor
  · intro h
    obtain ⟨a, ha, hb⟩ := sat_eq.1 h
    exact ⟨sat_wd.2 ⟨a, ha⟩, sat_wd.2 ⟨a, hb⟩, fun v => sat_eq.2 ⟨_,
      eval_app2.2 ⟨a, (CTm.eval_up ρ σ v m).trans ha, v, rfl, rfl⟩,
      eval_app2.2 ⟨a, (CTm.eval_up ρ σ v n).trans hb, v, rfl, rfl⟩⟩⟩
  · rintro ⟨hm, hn, h⟩
    obtain ⟨a, ha⟩ := sat_wd.1 hm
    obtain ⟨b, hb⟩ := sat_wd.1 hn
    refine sat_eq.2 ⟨a, ha, hb.trans (congrArg some (MSet.ext fun v => ?_).symm)⟩
    obtain ⟨k, h₁, h₂⟩ := sat_eq.1 (h v)
    obtain ⟨a', ha', _, e, h₁⟩ := eval_app2.1 h₁
    obtain ⟨b', hb', _, e', h₂⟩ := eval_app2.1 h₂
    cases e; cases e'
    cases ha.symm.trans ((CTm.eval_up ρ σ v m).symm.trans ha')
    cases hb.symm.trans ((CTm.eval_up ρ σ v n).symm.trans hb')
    exact Int.ofNat.inj (Option.some.inj (h₁.trans h₂.symm))

/-- The multiset of an updated sequence: the old value gone, the new one in. -/
theorem countOfSeqUpd (s : CTm C Γ Δ (.seq p)) (i : CTm C Γ Δ .int) (x y : CTm C Γ Δ (.val p)) :
    dl{cterm count(multiset(s[i := x]), y) ⇝
      (count(multiset(s), y) - ((s[i] == y) ? 1 : 0)) + ((x == y) ? 1 : 0)} := by
  intro σ ρ v h
  obtain ⟨_, h, b, hb, e⟩ := eval_app2.1 h
  obtain ⟨_, hs, rfl⟩ := eval_app1.1 h
  obtain ⟨l, hl, n, hn, a, ha, ⟨h0, h1⟩, rfl⟩ := eval_upd.1 hs
  have hlt : n.toNat < l.length := by omega
  have hg := eval_get.2 ⟨l, hl, n, hn, h0, List.getElem?_eq_getElem hlt⟩
  have hbit : ∀ {x : CTm C Γ Δ (.val p)} {a : p.Denote}, x.eval ρ σ = some a →
      (dl{cterm (x == y) ? 1 : 0}).eval ρ σ = some ((if a == b then 1 else 0 : Nat) : Int) := by
    intro x a hx
    refine eval_ite.2 ⟨decide (a = b), eval_app2.2 ⟨a, hx, b, hb, rfl⟩, ?_⟩
    by_cases h : a = b
    · subst h; rw [decide_eq_true rfl, beq_self_eq_true]; rfl
    · rw [decide_eq_false h, beq_false_of_ne h]; rfl
  have hc := eval_app2 (o := .count).2 ⟨_, eval_app1 (o := .msetOf .seq).2 ⟨l, hl, rfl⟩, b, hb, rfl⟩
  refine (eval_arith ((eval_arith hc (hbit hg)).2 rfl) (hbit ha)).1 ?_
  refine Eq.trans ?_ (Option.some.inj e)
  show ((List.count b l : Nat) : Int) - _ + _ = ((List.count b (l.set n.toNat a) : Nat) : Int)
  have hle : (if l[n.toNat] == b then 1 else 0) ≤ List.count b l := by
    split
    · rename_i h
      rw [← eq_of_beq h]
      exact List.count_pos_iff.2 (List.getElem_mem hlt)
    · exact Nat.zero_le _
  rw [List.count_set hlt]
  omega

/-- KeY's `seqPermFromSwap`: two elements exchanged leave the multiset as it is. -/
theorem seqSwapPreservesMultiset (s : CTm C Γ Δ (.seq p)) (i j : CTm C Γ Δ .int) :
    dl{cterm multiset(s[i := s[j]][j := s[i]]) ⇝ multiset(s)} := by
  intro σ ρ v h
  obtain ⟨_, hs, rfl⟩ := eval_app1.1 h
  obtain ⟨_, ht, m, hm, a, ha, h2, rfl⟩ := eval_upd.1 hs
  obtain ⟨l, hl, n, hn, b, hb, h1, rfl⟩ := eval_upd.1 ht
  obtain ⟨l', hl', n', hn', _, ha⟩ := eval_get.1 ha
  obtain ⟨l'', hl'', m', hm', _, hb⟩ := eval_get.1 hb
  cases hl.symm.trans hl'; cases hl.symm.trans hl''
  cases hn.symm.trans hn'; cases hm.symm.trans hm'
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  exact eval_app1.2 ⟨l, hl, (MSet.ofList_eq.2 (List.set_set_perm hn hm)).symm⟩

end Solidity.SpecCollections
