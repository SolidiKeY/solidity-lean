import Solidity.Calculus.SpecCollections.Definedness

/-!
# The laws of comprehensions and bounded quantifiers

Each comprehension is reduced to quantification over the primitive type of its
elements.  A comprehension is defined only where its body is at each element
(`wdFilter`, …), so a rule that drops one keeps its `wd`.
-/

namespace Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {s s' : CSrt} {p q k v : PrimTy}
  {σ : State C Γ} {ρ : CEnv Δ}

theorem sat_ex {x : Var} {φ : CFml C (.val p :: Γ) Δ} :
    (CFml.ex x p φ).sat σ ρ ↔ ∃ v : p.Denote, φ.sat (σ.push (t := .val p) v) ρ := by
  show ¬ (∀ v : p.Denote, ¬ _) ↔ _
  exact Classical.not_forall_not

/-- An element of `S` under a binder. -/
theorem sat_memUp {d : Dom s p} {S : CTm C Γ Δ s} {b : p.Denote} {a : s.Den}
    (ha : S.eval ρ σ = some a) :
    (dl{cfml #0 ∈[d] ‹S.up›}).sat (σ.push (t := .val p) b) ρ ↔ (d.elems a).Mem b := by
  refine sat_mem.trans ⟨?_, fun h => ⟨b, rfl, a, (CTm.eval_up ρ σ b S).trans ha, h⟩⟩
  rintro ⟨_, e, a', ha', h⟩
  cases e; cases ha.symm.trans ((CTm.eval_up ρ σ b S).symm.trans ha')
  exact h

/-! ## Quantifiers -/

/-- A bounded quantifier: the domain defined, and the condition holding at each
element. -/
theorem allToForall (d : Dom s p) (x : Var) (S : CTm C Γ Δ s)
    (g : CTm C (.val p :: Γ) Δ (.val .bool)) :
    dl{cfml (∀ ‹x› ∈[d] S, g) ⇝ wd(S) & (∀ ‹x› : p; #0 ∈[d] ‹S.up› -> g)} := by
  intro σ ρ
  refine eval_all.trans ⟨?_, ?_⟩
  · rintro ⟨a, ha, _, h⟩
    refine ⟨sat_wd.2 ⟨a, ha⟩, fun b hb => ?_⟩
    exact isTrue_iff.1 (MSet.all_iff.1 h b ((sat_memUp ha).1 hb))
  · rintro ⟨hS, h⟩
    obtain ⟨a, ha⟩ := sat_wd.1 hS
    have h : ∀ b, (d.elems a).Mem b → g.eval ρ (σ.push (t := .val p) b) = some (true : Bool) :=
      fun b hb => h b ((sat_memUp ha).2 hb)
    exact ⟨a, ha, fun b hb => by rw [h b hb]; rfl,
      MSet.all_iff.2 fun b hb => isTrue_iff.2 (h b hb)⟩

/-- A condition's negation, inverted. -/
theorem eval_not_iff {g : CTm C Γ Δ (.val .bool)} {b : Bool} :
    g.not.eval ρ σ = some b ↔ g.eval ρ σ = some (!b : Bool) := by
  constructor
  · intro h
    obtain ⟨c, hc, h⟩ := eval_ite.1 h
    cases c <;> cases h <;> exact hc
  · intro h
    exact (eval_not h).trans (congrArg some (Bool.not_not b))

/-- A bounded existential: defined, and the condition holding at some element. -/
theorem existsToExists (d : Dom s p) (x : Var) (S : CTm C Γ Δ s)
    (g : CTm C (.val p :: Γ) Δ (.val .bool)) :
    dl{cfml (∃ ‹x› ∈[d] S, g) ⇝
      wd((∃ ‹x› ∈[d] S, g)) & (∃ ‹x› : p; #0 ∈[d] ‹S.up› & g)} := by
  intro σ ρ
  constructor
  · intro h
    refine ⟨sat_wd.2 ⟨_, h⟩, sat_ex.2 (Classical.byContradiction fun hn => ?_)⟩
    obtain ⟨a, ha, hd, he⟩ := eval_all.1 (eval_not_iff.1 h)
    refine Bool.false_ne_true (he.symm.trans (MSet.all_iff.2 fun b hb => ?_))
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hd b hb)
    cases (c : Bool) with
    | true => exact isTrue_iff.2 hc
    | false => exact absurd ⟨b, (sat_memUp ha).2 hb, eval_not_iff.1 hc⟩ hn
  · rintro ⟨hw, h⟩
    obtain ⟨c, hc⟩ := sat_wd.1 hw
    obtain ⟨b, hb, hg⟩ := sat_ex.1 h
    cases (c : Bool) with
    | true => exact hc
    | false =>
      obtain ⟨a, ha, hd, he⟩ := eval_all.1 (eval_not_iff.1 hc)
      have h₁ := isTrue_iff.1 (MSet.all_iff.1 he b ((sat_memUp ha).1 hb))
      cases (eval_not_iff.1 h₁).symm.trans hg

/-! ## Filters -/

theorem elems_filter (d : Dom s p) (f : p.Denote → Bool) (a : s.Den) :
    d.elems (d.filter f a) = (d.elems a).filter f := by cases d <;> rfl

/-- An element of a filter: one of the collection that meets the condition. -/
theorem elementOfFilter (d : Dom s p) (x : Var) (S : CTm C Γ Δ s)
    (g : CTm C (.val p :: Γ) Δ (.val .bool)) (e : CTm C Γ Δ (.val p)) :
    dl{cfml e ∈[d] {‹x› ∈[d] S | g} ⇝
      wd({‹x› ∈[d] S | g}) & (∃ ‹x› : p; #0 == ‹e.up› & #0 ∈[d] ‹S.up› & g)} := by
  intro σ ρ
  refine sat_mem.trans ⟨?_, ?_⟩
  · rintro ⟨b, hb, _, h, hm⟩
    refine ⟨sat_wd.2 ⟨_, h⟩, sat_ex.2 ⟨b, ?_⟩⟩
    obtain ⟨a, ha, _, rfl⟩ := eval_filter.1 h
    rw [elems_filter, MSet.mem_filter] at hm
    exact ⟨sat_eq.2 ⟨b, rfl, (CTm.eval_up ρ σ b e).trans hb⟩, (sat_memUp ha).2 hm.1,
      isTrue_iff.1 hm.2⟩
  · rintro ⟨hw, h⟩
    obtain ⟨_, h'⟩ := sat_wd.1 hw
    obtain ⟨b, he, hb, hg⟩ := sat_ex.1 h
    obtain ⟨_, e₁, he⟩ := sat_eq.1 he
    cases e₁
    obtain ⟨a, ha, _, rfl⟩ := eval_filter.1 h'
    refine ⟨b, (CTm.eval_up ρ σ b e).symm.trans he, _, h', ?_⟩
    rw [elems_filter, MSet.mem_filter]
    exact ⟨(sat_memUp ha).1 hb, isTrue_iff.2 hg⟩

/-- What a filter keeps and what it drops make up the collection. -/
theorem cardOfFilter (d : Dom s p) (x : Var) (S : CTm C Γ Δ s)
    (g : CTm C (.val p :: Γ) Δ (.val .bool)) :
    dl{cterm |{‹x› ∈[d] S | g}|[d] + |{‹x› ∈[d] S | ¬g}|[d] ⇝ |S|[d]} := by
  intro σ ρ w h
  obtain ⟨_, h₁, _, h₂, h⟩ := eval_app2.1 h
  cases h
  obtain ⟨_, h₃, rfl⟩ := eval_app1.1 h₁
  obtain ⟨_, h₄, rfl⟩ := eval_app1.1 h₂
  obtain ⟨a, ha, hd, rfl⟩ := eval_filter.1 h₃
  obtain ⟨a', ha', hd', rfl⟩ := eval_filter.1 h₄
  cases ha.symm.trans ha'
  refine eval_app1.2 ⟨a, ha, congrArg Int.ofNat (Eq.symm ?_)⟩
  have e : (d.elems a).filter (fun b => isTrue (g.not.eval ρ (σ.push (t := .val p) b))) =
      (d.elems a).filter (fun b => !isTrue (g.eval ρ (σ.push (t := .val p) b))) :=
    MSet.filter_congr fun b hb => by
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hd b hb)
      rw [eval_not hc, hc]; rfl
  rw [elems_filter, elems_filter, e]
  exact MSet.card_filter_not _ _

/-! ## Images -/

theorem elems_apply (d : Img s p s' q) (f : p.Denote → q.Denote) (a : s.Den) (b : q.Denote) :
    (d.cod.elems (d.apply f a)).Mem b ↔ ∃ c, (d.dom.elems a).Mem c ∧ f c = b := by
  cases d
  · exact FSet.mem_image
  · exact List.mem_map
  · exact MSet.mem_map

/-- An element of an image: the body's value at some element. -/
theorem elementOfImage (d : Img s p s' q) (x : Var) (S : CTm C Γ Δ s)
    (t : CTm C (.val p :: Γ) Δ (.val q)) (e : CTm C Γ Δ (.val q)) :
    dl{cfml e ∈[d.cod] {‹x› ∈[d] S ↦ t} ⇝
      wd({‹x› ∈[d] S ↦ t}) & (∃ ‹x› : p; #0 ∈[d.dom] ‹S.up› & t == ‹e.up›)} := by
  intro σ ρ
  refine sat_mem.trans ⟨?_, ?_⟩
  · rintro ⟨b, hb, _, h, hm⟩
    refine ⟨sat_wd.2 ⟨_, h⟩, sat_ex.2 ?_⟩
    obtain ⟨a, ha, hd, rfl⟩ := eval_image.1 h
    obtain ⟨c, hc, rfl⟩ := (elems_apply ..).1 hm
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hd c hc)
    refine ⟨c, (sat_memUp ha).2 hc, sat_eq.2 ⟨u, hu, (CTm.eval_up ρ σ c e).trans ?_⟩⟩
    rw [hb, hu]; rfl
  · rintro ⟨hw, h⟩
    obtain ⟨_, h'⟩ := sat_wd.1 hw
    obtain ⟨c, hc, h⟩ := sat_ex.1 h
    obtain ⟨u, hu, he⟩ := sat_eq.1 h
    obtain ⟨a, ha, _, rfl⟩ := eval_image.1 h'
    refine ⟨u, (CTm.eval_up ρ σ c e).symm.trans he, _, h',
      (elems_apply ..).2 ⟨c, (sat_memUp ha).1 hc, ?_⟩⟩
    rw [hu]; rfl

/-- `lenOfSeqDef`. -/
theorem lenOfSeqDef (x : Var) (S : CTm C Γ Δ (.seq p)) (t : CTm C (.val p :: Γ) Δ (.val q)) :
    dl{cterm |{‹x› ∈[(.seq : Img _ _ (.seq q) q)] S ↦ t}| ⇝ |S|} := by
  intro σ ρ w h
  obtain ⟨_, hs, rfl⟩ := eval_app1.1 h
  obtain ⟨a, ha, _, rfl⟩ := eval_image.1 hs
  exact eval_app1.2 ⟨a, ha, congrArg Int.ofNat (List.length_map _).symm⟩

/-- `getOfSeqDef`: the element at `i` is the body at the domain's element there. -/
theorem getOfSeqDef (x : Var) (S : CTm C Γ Δ (.seq p)) (t : CTm C (.val p :: Γ) Δ (.val q))
    (i : CTm C Γ Δ .int) (e : CTm C Γ Δ (.val q)) :
    dl{cfml {‹x› ∈[(.seq : Img _ _ (.seq q) q)] S ↦ t}[i] == e ⇝
      wd({‹x› ∈[(.seq : Img _ _ (.seq q) q)] S ↦ t}) &
        (∃ ‹x› : p; ‹S.up›[‹i.up›] == #0 & t == ‹e.up›)} := by
  intro σ ρ
  constructor
  · intro h
    obtain ⟨b, h, hb⟩ := sat_eq.1 h
    obtain ⟨_, h, n, hn, h0, hg⟩ := eval_get.1 h
    refine ⟨sat_wd.2 ⟨_, h⟩, sat_ex.2 ?_⟩
    obtain ⟨a, ha, hd, rfl⟩ := eval_image.1 h
    change (List.map _ a)[_]? = _ at hg
    rw [List.getElem?_map, Option.map_eq_some_iff] at hg
    obtain ⟨c, hc, rfl⟩ := hg
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hd c (List.mem_of_getElem? hc))
    refine ⟨c, sat_eq.2 ⟨c, eval_get.2 ⟨a, (CTm.eval_up ρ σ c S).trans ha, n,
      (CTm.eval_up ρ σ c i).trans hn, h0, hc⟩, rfl⟩,
      sat_eq.2 ⟨u, hu, (CTm.eval_up ρ σ c e).trans ?_⟩⟩
    rw [hb, hu]; rfl
  · rintro ⟨hw, h⟩
    obtain ⟨_, h'⟩ := sat_wd.1 hw
    obtain ⟨c, hc, h⟩ := sat_ex.1 h
    obtain ⟨u, hu, he⟩ := sat_eq.1 h
    obtain ⟨_, hc, e'⟩ := sat_eq.1 hc
    cases e'
    obtain ⟨a', ha', n, hn, h0, hc⟩ := eval_get.1 hc
    obtain ⟨a, ha, _, rfl⟩ := eval_image.1 h'
    cases ha.symm.trans ((CTm.eval_up ρ σ c S).symm.trans ha')
    refine sat_eq.2 ⟨u, eval_get.2 ⟨_, h', n, (CTm.eval_up ρ σ c i).symm.trans hn, h0, ?_⟩,
      (CTm.eval_up ρ σ c e).symm.trans he⟩
    show (List.map _ a')[_]? = _
    rw [List.getElem?_map, hc]
    exact congrArg some (congrArg (Option.getD · (PrimTy.dflt q)) hu)

/-! ## Map comprehensions -/

/-- `inDomainOfMapForeach`. -/
theorem inDomainOfMapForeach (x : Var) (S : CTm C Γ Δ (.set k))
    (t : CTm C (.val k :: Γ) Δ (.val v)) (a : CTm C Γ Δ (.val k)) :
    dl{cterm a ∈ map{‹x› ∈ S ↦ t} ⇝ a ∈ S} := by
  intro σ ρ w h
  obtain ⟨b, hb, _, h, e⟩ := eval_app2.1 h
  obtain ⟨m, hm, _, rfl⟩ := eval_mapForeach.1 h
  exact eval_app2.2 ⟨b, hb, m, hm, e⟩

/-- `getOfMapForeach`. -/
theorem getOfMapForeach (x : Var) (S : CTm C Γ Δ (.set k)) (t : CTm C (.val k :: Γ) Δ (.val v))
    (a : CTm C Γ Δ (.val k)) (e : CTm C Γ Δ (.val v)) :
    dl{cfml mapGet(map{‹x› ∈ S ↦ t}, a) == e ⇝
      wd(map{‹x› ∈ S ↦ t}) & (∃ ‹x› : k; #0 == ‹a.up› & #0 ∈ ‹S.up› & t == ‹e.up›)} := by
  intro σ ρ
  constructor
  · intro h
    obtain ⟨u, h, he⟩ := sat_eq.1 h
    obtain ⟨_, h, b, hb, hg⟩ := eval_app2.1 h
    refine ⟨sat_wd.2 ⟨_, h⟩, sat_ex.2 ⟨b, ?_⟩⟩
    obtain ⟨m, hm, hd, rfl⟩ := eval_mapForeach.1 h
    obtain ⟨hmb, rfl⟩ := ite_some hg
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hd b hmb)
    refine ⟨sat_eq.2 ⟨b, rfl, (CTm.eval_up ρ σ b a).trans hb⟩, (sat_memUp hm).2 hmb,
      sat_eq.2 ⟨u, hu, (CTm.eval_up ρ σ b e).trans ?_⟩⟩
    exact he.trans (congrArg some (congrArg (Option.getD · (PrimTy.dflt v)) hu))
  · rintro ⟨hw, h⟩
    obtain ⟨_, h'⟩ := sat_wd.1 hw
    obtain ⟨b, ha, hb, h⟩ := sat_ex.1 h
    obtain ⟨_, e', ha⟩ := sat_eq.1 ha
    cases e'
    obtain ⟨u, hu, he⟩ := sat_eq.1 h
    obtain ⟨m, hm, _, rfl⟩ := eval_mapForeach.1 h'
    refine sat_eq.2 ⟨u, eval_app2.2 ⟨_, h', b, (CTm.eval_up ρ σ b a).symm.trans ha,
      (if_pos ((sat_memUp hm).1 hb)).trans (congrArg some ?_)⟩, (CTm.eval_up ρ σ b e).symm.trans he⟩
    exact congrArg (Option.getD · (PrimTy.dflt v)) hu

end Solidity.SpecCollections
