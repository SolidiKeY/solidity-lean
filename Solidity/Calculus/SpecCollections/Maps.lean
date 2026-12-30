import Solidity.Calculus.SpecCollections.Definedness

/-!
# The laws of finite maps

KeY's `map.key` by name (`inDomainOfMapUpdate`, `getOfMapUpdate`, …).  KeY's
`mapGet` answers `mapUndef` at a key without a value; here the lookup is not
defined there, so a lookup rule needs no domain guard.  `getOfMapFilter` is
Lean-only.
-/

namespace Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {k v : PrimTy}

/-! ## Domains -/

/-- `inDomainOfMapEmpty`. -/
theorem inDomainOfMapEmpty (x : CTm C Γ Δ (.val k)) :
    dl{cterm x ∈[(.map : Dom (.map k v) k)] mapEmpty ⇝ false} := by
  intro σ ρ w
  coll_cases x
  exact fun h => h ▸ congrArg some (decide_eq_false fun h => List.not_mem_nil h).symm

/-- `inDomainOfMapUpdate`. -/
theorem inDomainOfMapUpdate (m : CTm C Γ Δ (.map k v)) (x a : CTm C Γ Δ (.val k))
    (y : CTm C Γ Δ (.val v)) : dl{cterm a ∈ mapUpdate(m, x, y) ⇝ (a == x) ∨ (a ∈ m)} := by
  intro σ ρ w h
  obtain ⟨a, ha, _, h, e⟩ := eval_app2.1 h
  obtain ⟨m, hm, x, hx, y, hy, h⟩ := eval_app3.1 h
  cases h
  refine eval_or (eval_app2.2 ⟨a, ha, x, hx, rfl⟩) (eval_app2.2 ⟨a, ha, m, hm, rfl⟩) ?_
  refine Eq.trans ?_ (Option.some.inj e)
  refine (Bool.decide_or _ _).symm.trans (decide_eq_decide.2 ?_)
  refine Iff.trans ?_ (FSet.mem_union (s := FMap.dom m) (t := .ofList [x])).symm
  exact or_comm.trans (or_congr_right (FSet.mem_ofList.trans List.mem_singleton).symm)

/-- `inDomainOfMapRemove`. -/
theorem inDomainOfMapRemove (m : CTm C Γ Δ (.map k v)) (x a : CTm C Γ Δ (.val k)) :
    dl{cterm a ∈ mapRemove(m, x) ⇝ (a ∈ m) ∧ ¬(a == x)} := by
  intro σ ρ w h
  obtain ⟨a, ha, _, h, e⟩ := eval_app2.1 h
  obtain ⟨m, hm, x, hx, h⟩ := eval_app2.1 h
  cases h
  refine eval_and (eval_app2.2 ⟨a, ha, m, hm, rfl⟩) (eval_not (eval_app2.2 ⟨a, ha, x, hx, rfl⟩)) ?_
  refine Eq.trans ?_ (Option.some.inj e)
  rw [← decide_not]
  refine (Bool.decide_and _ _).symm.trans (decide_eq_decide.2 ?_)
  refine Iff.trans ?_ (FSet.mem_diff (s := FMap.dom m) (t := .ofList [x])).symm
  exact and_congr_right fun _ => not_congr (FSet.mem_ofList.trans List.mem_singleton).symm

/-- `inDomainOfMapOverride`. -/
theorem inDomainOfMapOverride (m n : CTm C Γ Δ (.map k v)) (a : CTm C Γ Δ (.val k)) :
    dl{cterm a ∈ mapOverride(m, n) ⇝ (a ∈ m) ∨ (a ∈ n)} := by
  intro σ ρ w h
  obtain ⟨a, ha, _, h, e⟩ := eval_app2.1 h
  obtain ⟨m, hm, n, hn, h⟩ := eval_app2.1 h
  cases h
  refine eval_or (eval_app2.2 ⟨a, ha, m, hm, rfl⟩) (eval_app2.2 ⟨a, ha, n, hn, rfl⟩) ?_
  refine Eq.trans ?_ (Option.some.inj e)
  exact (Bool.decide_or _ _).symm.trans (decide_eq_decide.2
    (FSet.mem_union (s := FMap.dom m) (t := FMap.dom n)).symm)

/-! ## Lookups -/

/-- `getOfMapUpdate`. -/
theorem getOfMapUpdate (m : CTm C Γ Δ (.map k v)) (x a : CTm C Γ Δ (.val k))
    (y : CTm C Γ Δ (.val v)) :
    dl{cterm mapGet(mapUpdate(m, x, y), a) ⇝ (a == x) ? y : mapGet(m, a)} := by
  intro σ ρ w h
  obtain ⟨_, h, a, ha, e⟩ := eval_app2.1 h
  obtain ⟨m, hm, x, hx, y, hy, h⟩ := eval_app3.1 h
  cases h
  refine eval_ite.2 ⟨decide (a = x), eval_app2.2 ⟨a, ha, x, hx, rfl⟩, ?_⟩
  change (if a = x then some y else FMap.get? m a) = some w at e
  by_cases h : a = x
  · rw [if_pos h] at e
    rw [decide_eq_true h]
    exact hy.trans e
  · rw [if_neg h] at e
    rw [decide_eq_false h]
    exact eval_app2.2 ⟨m, hm, a, ha, e⟩

/-- `getOfMapRemove`. -/
theorem getOfMapRemove (m : CTm C Γ Δ (.map k v)) (x a : CTm C Γ Δ (.val k)) :
    dl{cterm mapGet(mapRemove(m, x), a) ⇝ mapGet(m, a)} := by
  intro σ ρ w h
  obtain ⟨_, h, a, ha, e⟩ := eval_app2.1 h
  obtain ⟨m, hm, x, hx, h⟩ := eval_app2.1 h
  cases h
  change (if a = x then none else FMap.get? m a) = some w at e
  split at e
  · cases e
  · exact eval_app2.2 ⟨m, hm, a, ha, e⟩

/-- `getOfMapOverride`. -/
theorem getOfMapOverride (m n : CTm C Γ Δ (.map k v)) (a : CTm C Γ Δ (.val k)) :
    dl{cterm mapGet(mapOverride(m, n), a) ⇝ (a ∈ n) ? mapGet(n, a) : mapGet(m, a)} := by
  intro σ ρ w h
  obtain ⟨_, h, a, ha, e⟩ := eval_app2.1 h
  obtain ⟨m, hm, n, hn, h⟩ := eval_app2.1 h
  cases h
  refine eval_ite.2 ⟨decide ((FMap.dom n).Mem a), eval_app2.2 ⟨a, ha, n, hn, rfl⟩, ?_⟩
  change (FMap.get? n a).or (FMap.get? m a) = some w at e
  by_cases h : (FMap.dom n).Mem a
  · rw [decide_eq_true h]
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((FMap.isSome_iff n a).2 h)
    rw [hu] at e
    exact eval_app2.2 ⟨n, hn, a, ha, hu.trans e⟩
  · rw [decide_eq_false h]
    rw [Option.not_isSome_iff_eq_none.1 (mt (FMap.isSome_iff n a).1 h)] at e
    exact eval_app2.2 ⟨m, hm, a, ha, e⟩

/-- A lookup in a map's restriction is one in the map. -/
theorem getOfMapFilter (z : Var) (m : CTm C Γ Δ (.map k v))
    (g : CTm C (.val k :: Γ) Δ (.val .bool)) (a : CTm C Γ Δ (.val k)) :
    dl{cterm mapGet({‹z› ∈ m | g}, a) ⇝ mapGet(m, a)} := by
  intro σ ρ w h
  obtain ⟨_, h, a, ha, e⟩ := eval_app2.1 h
  obtain ⟨m, hm, _, rfl⟩ := eval_filter.1 h
  change (if _ then FMap.get? m a else none) = some w at e
  split at e
  · exact eval_app2.2 ⟨m, hm, a, ha, e⟩
  · cases e

/-! ## Equality -/

/-- `defMapEquality`: two maps are equal iff they have the same domain and the same
value at each key of it. -/
theorem defMapEquality (m n : CTm C Γ Δ (.map k v)) :
    dl{cfml m == n ⇝ (set(m) == set(n)) &
      (∀ x : k; x ∈ ‹m.up› -> mapGet(‹m.up›, x) == mapGet(‹n.up›, x))} := by
  intro σ ρ
  have hdom : ∀ {a b : FMap k.Denote v.Denote},
      FSet.ofMSet a.dom.val = FSet.ofMSet b.dom.val → a.dom = b.dom := fun h =>
    FSet.ext fun x => FSet.mem_ofMSet.symm.trans ((iff_of_eq (congrArg (FSet.Mem x) h)).trans FSet.mem_ofMSet)
  constructor
  · intro h
    obtain ⟨a, ha, hb⟩ := sat_eq.1 h
    refine ⟨sat_eq.2 ⟨_, eval_app1.2 ⟨a, ha, rfl⟩, eval_app1.2 ⟨a, hb, rfl⟩⟩, fun x hx => ?_⟩
    obtain ⟨_, e, a', ha', hm⟩ := sat_mem.1 hx
    cases e; cases ha.symm.trans ((CTm.eval_up ρ σ x m).symm.trans ha')
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((FMap.isSome_iff a x).2 hm)
    exact sat_eq.2 ⟨u, eval_app2.2 ⟨a, ha', x, rfl, hu⟩,
      eval_app2.2 ⟨a, (CTm.eval_up ρ σ x n).trans hb, x, rfl, hu⟩⟩
  · rintro ⟨hd, h⟩
    obtain ⟨_, h₁, h₂⟩ := sat_eq.1 hd
    obtain ⟨a, ha, rfl⟩ := eval_app1.1 h₁
    obtain ⟨b, hb, e⟩ := eval_app1.1 h₂
    have hd : FMap.dom a = FMap.dom b := (hdom (a := b) (b := a) e).symm
    refine sat_eq.2 ⟨a, ha, hb.trans (congrArg some (FMap.ext fun x => ?_).symm)⟩
    by_cases hx : (FMap.dom a).Mem x
    · obtain ⟨u, h₁, h₂⟩ :=
        sat_eq.1 (h x (sat_mem.2 ⟨x, rfl, a, (CTm.eval_up ρ σ x m).trans ha, hx⟩))
      obtain ⟨a', ha', _, e₁, h₁⟩ := eval_app2.1 h₁
      obtain ⟨b', hb', _, e₂, h₂⟩ := eval_app2.1 h₂
      cases e₁; cases e₂
      cases ha.symm.trans ((CTm.eval_up ρ σ x m).symm.trans ha')
      cases hb.symm.trans ((CTm.eval_up ρ σ x n).symm.trans hb')
      exact h₁.trans h₂.symm
    · rw [Option.not_isSome_iff_eq_none.1 (mt (FMap.isSome_iff a x).1 hx),
        Option.not_isSome_iff_eq_none.1 (mt (FMap.isSome_iff b x).1 (hd ▸ hx))]

end Solidity.SpecCollections
