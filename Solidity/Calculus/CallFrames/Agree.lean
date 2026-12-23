import Solidity.Calculus.CallFrames.Locals

/-!
# Storages that agree on a location set

Agreement on `R` (`AgreeOn`) is on every value in `R`, and on the length of
every array on the way to one: `values[i]` also reads `values.length`.  A frame
that shares no storage with `R` leaves such a storage (`AgreeOn.ofFrame`), and
`LocSet.disjoint` decides that from the patterns.
-/

namespace Solidity.CallFrames

open Semantics (Selector lookupBy structDef)

variable {C : Contract} {ps : Ctx}

/-! ## Storages that agree on a location set -/

/-- `st` and `st'` agree on the locations `S`: every value in `S`, and the
length of every array in `S` or above a location of `S`. -/
structure AgreeOn (S : List Shape) (st st' : Storage C) : Prop where
  find : ∀ {U : Ty} (r : SRef C U), (∃ s ∈ S, s.Covers r) → st'.find r = st.find r
  size : ∀ {U : Ty} (r : SRef C U), (∃ s ∈ S, ¬ s.Apart r) →
    (st'.find r).map size = (st.find r).map size

/-- The steps of two locations part at a common position. -/
def PartsS : List (Option Selector) → List (Option Selector) → Prop
  | a :: s, b :: t => (∃ x y, a = some x ∧ b = some y ∧ x ≠ y) ∨ PartsS s t
  | _, _ => False

/-- Two locations share no storage: `balances[a]` and `balances[b]` with
`a ≠ b`, or two state variables. -/
def Shape.Disjoint (s t : Shape) : Prop := s.root ≠ t.root ∨ PartsS s.steps t.steps

/-- No location of `S` shares storage with one of `T`. -/
def DisjointShapes (S T : List Shape) : Prop := ∀ s ∈ S, ∀ t ∈ T, s.Disjoint t

theorem parts_of_covers {s t : List (Option Selector)} {l : List Selector}
    (h : PartsS s t) (hc : CoversL t l) : PartsL s l := by
  induction s generalizing t l with
  | nil => exact h.elim
  | cons a s ih =>
    cases t with
    | nil => exact h.elim
    | cons b t =>
      cases l with
      | nil => exact hc.elim
      | cons x l =>
        rcases h with ⟨u, v, rfl, rfl, hne⟩ | h
        · exact .inl fun hh => hne ((hh u rfl).trans (hc.1 v rfl).symm)
        · exact .inr (ih h hc.2)

theorem not_covers_of_disjoint {s t : List (Option Selector)} {l : List Selector}
    (h : PartsS s t) (hn : ¬ PartsL t l) : ¬ CoversL s l := by
  induction s generalizing t l with
  | nil => exact h.elim
  | cons a s ih =>
    cases t with
    | nil => exact h.elim
    | cons b t =>
      cases l with
      | nil => exact id
      | cons x l =>
        intro hc
        have hb : Hit b x := Classical.byContradiction fun h => hn (.inl h)
        rcases h with ⟨u, v, rfl, rfl, hne⟩ | h
        · exact hne ((hc.1 u rfl).trans (hb v rfl).symm)
        · exact ih h (fun h => hn (.inr h)) hc.2

/-- **What a frame leaves alone, it agrees on**: past a call that is framed
by `S`, the storage agrees with the one before on any `T` disjoint from `S`. -/
theorem AgreeOn.ofFrame {S T : List Shape} {st st' : Storage C} (hd : DisjointShapes S T)
    (h : FramedBy S st st') : AgreeOn T st st' := by
  refine ⟨fun r ⟨t, ht, hr, hc⟩ => h.find r fun s hs => ?_,
    fun r ⟨t, ht, hr⟩ => h.size r fun s hs hc => ?_⟩
  · by_cases e : s.root = t.root
    · exact .inr (parts_of_covers ((hd s hs t ht).resolve_left fun h => h e) hc)
    · exact .inl fun h => e (h.trans hr.symm)
  · have e : t.root = r.root := Classical.byContradiction fun h => hr (.inl h)
    exact not_covers_of_disjoint
      ((hd s hs t ht).resolve_left fun h => h (hc.1.trans e.symm)) (fun h => hr (.inr h)) hc.2

/-- Agreement past a run that writes nothing. -/
theorem AgreeOn.keep {S : List Shape} {st st' st₁ : Storage C} (h : AgreeOn S st st')
    (hk : FramedBy [] st st₁) : AgreeOn S st₁ st' :=
  ⟨fun r hr => (h.find r hr).trans (hk.find r fun _ h => by cases h).symm,
    fun r hr => (h.size r hr).trans (by rw [hk.find r fun _ h => by cases h])⟩

/-! ### The static disjointness -/

theorem litParts_sound {σ : State C ps} {p q : PrimTy} (a : Simple C ps p) (b : Simple C ps q)
    (h : Step.parts.litParts (keyCode a) (keyCode b) = true) :
    (⟨p, a.evalT σ⟩ : (p : PrimTy) × p.Denote) ≠ ⟨q, b.evalT σ⟩ := by
  cases a <;> cases b <;>
    simp only [keyCode, Step.parts.litParts, Bool.false_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
  · obtain ⟨rfl, h⟩ := h
    intro he
    rename_i hn _ hm
    cases p with
    | uint => cases he; exact h rfl
    | int => cases he; exact h rfl
    | bool => simp only [PrimTy.inRange, Bool.false_eq_true] at hn
  · intro he
    cases he
    simp only [bne_self_eq_false, Bool.false_eq_true] at h

theorem Step.parts_sound {σ : State C ps} {d e : Step C ps} (h : d.parts e = true) :
    ∃ x y, d.label σ = some x ∧ e.label σ = some y ∧ x ≠ y := by
  cases d <;> cases e <;> simp only [Step.parts, Bool.false_eq_true, decide_eq_true_eq] at h
  · exact ⟨_, _, rfl, rfl, fun he => h (by cases he; rfl)⟩
  · exact ⟨_, _, rfl, rfl, fun he => litParts_sound _ _ h (by injection he)⟩
  · exact ⟨_, _, rfl, rfl, fun he => litParts_sound _ _ h (by injection he with he; rw [he])⟩

theorem Step.partsAll_sound {σ : State C ps} : (ds es : List (Step C ps)) →
    Step.partsAll ds es = true → PartsS (ds.map (Step.label σ)) (es.map (Step.label σ))
  | [], _, h => by cases h
  | _ :: _, [], h => by cases h
  | d :: ds, e :: es, h => by
    simp only [Step.partsAll, Bool.or_eq_true] at h
    exact h.imp Step.parts_sound (Step.partsAll_sound ds es)

theorem partsS_append_left : (l : List (Option Selector)) → {s t : List (Option Selector)} →
    PartsS s t → PartsS (l ++ s) (l ++ t)
  | [], _, _, h => h
  | _ :: l, _, _, h => .inr (partsS_append_left l h)

/-- Two locations on one base whose steps part share no storage. -/
theorem Sym.disjoint_of_parts {Γ : Ctx} {σ : State C Γ} {d e : Sym C Γ}
    (hb : d.base.same e.base = true)
    (hp : PartsS (d.steps.map (Step.label σ)) (e.steps.map (Step.label σ))) {s t : Shape}
    (hs : d.shape σ = some s) (ht : e.shape σ = some t) : s.Disjoint t := by
  obtain ⟨b, h₁, rfl⟩ := Sym.shape_some.1 hs
  obtain ⟨b', h₂, rfl⟩ := Sym.shape_some.1 ht
  rw [Base.same_sound hb, h₂] at h₁
  cases h₁
  exact .inr (partsS_append_left _ hp)

/-- **The static check of disjointness** (`LocSet.disjoint`) holds in every
state. -/
theorem LocSet.disjoint_sound {L R : LocSet C ps} (h : L.disjoint R = true) (σ : State C ps) :
    DisjointShapes (L.shapes σ) (R.shapes σ) := by
  intro s hs t ht
  obtain ⟨d, hd, hds⟩ := List.mem_filterMap.1 hs
  obtain ⟨e, he, het⟩ := List.mem_filterMap.1 ht
  have hde := List.all_eq_true.1 (List.all_eq_true.1 h d hd) e he
  obtain ⟨db, ds⟩ := d
  obtain ⟨eb, es⟩ := e
  unfold Sym.disjoint at hde
  cases db with
  | root r =>
    cases eb with
    | root r' =>
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hde
      cases hds
      cases het
      exact hde.imp id (Step.partsAll_sound ds es)
    | alias => cases hde
  | alias T i =>
    cases eb with
    | root => cases hde
    | alias T' j =>
      simp only [Bool.and_eq_true] at hde
      exact Sym.disjoint_of_parts (d := ⟨.alias T i, ds⟩) (e := ⟨.alias T' j, es⟩) hde.1
        (Step.partsAll_sound ds es hde.2) hds het

end Solidity.CallFrames
