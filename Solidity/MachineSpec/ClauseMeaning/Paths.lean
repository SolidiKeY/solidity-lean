import Solidity.MachineSpec.ClauseMeaning.Agree

/-!
# Storage paths and reads that agree in two states

A path from a persistent root, by fields and indices, is `Good`, and so are the
value and the array length read through it.
-/

namespace Solidity.MachineSpec.Clause

open Lifetime Semantics

variable {C : Contract} {F : Prop} {N : List String}

theorem good_root {r : Name} (h : r ∉ C.transientRoots) : Good F N (NPTerm.root (C := C) r) :=
  .syn rfl fun _ hx => by
    cases hT : C.rootType r with
    | some T =>
      cases (root_resolve hT).symm.trans hx
      exact ⟨_, root_resolve hT, fun _ _ _ => ⟨rfl, _, rfl, h⟩⟩
    | none =>
      simp only [NPTerm.root, NTm.syn] at hx
      split at hx
      · cases hT.symm.trans ‹C.rootType r = some _›
      · cases hx

/-- Below a persistent root every path stays below it. -/
private theorem same_app {U W : Ty} {d d' : SLoc C U} (h : SameDen C (.path U) d d')
    (q : Path U W) : SameDen C (.path W) (ObsLoc.app d q) (ObsLoc.app d' q) := by
  obtain ⟨rfl, r, rfl, hr⟩ := h
  exact ⟨rfl, _, rfl, hr⟩

theorem good_field {p : NPTerm C} {f : Name} (g : Good F N p) : Good F N (p.field f) :=
  .syn rfl fun hs hx => by
    simp only [NPTerm.field, NTm.syn, bind_eq_ok] at hx ⊢
    obtain ⟨⟨s, x'⟩, hx', hx⟩ := hx
    obtain ⟨y, hy, r⟩ := g.resolve hs hx'
    cases s with
    | path T =>
      cases T with
      | ref R =>
        cases R with
        | struct s =>
          simp only [bind_eq_ok] at hx
          obtain ⟨⟨T, ⟨h⟩⟩, hf, hx⟩ := hx
          cases hx
          refine ⟨.app1 (.field h) y, ⟨_, hy, by simp only [hf]; rfl⟩, fun σ τ a => ?_⟩
          change SameDen C (.path T) _ _
          simp only [Tm.denote, Op1.denote]
          exact same_app (r σ τ a) (.field h .nil)
        | _ => cases hx
      | prim => cases hx
    | spath S T =>
      cases T with
      | ref R =>
        cases R with
        | struct s =>
          simp only [bind_eq_ok] at hx
          obtain ⟨⟨T, ⟨h⟩⟩, hf, hx⟩ := hx
          cases hx
          exact ⟨_, ⟨_, hy, by simp only [hf]; rfl⟩, fun _ _ _ => trivial⟩
        | _ => cases hx
      | prim => cases hx
    | _ => cases hx

theorem good_at {p : NPTerm C} {i : NTerm C} (g : Good F N p) (gi : Good F N i) :
    Good F N (p.at i) :=
  .syn rfl fun hs hx => by
    simp only [NPTerm.at, NTm.syn, bind_eq_ok] at hx ⊢
    obtain ⟨⟨s, x'⟩, hx', hx⟩ := hx
    obtain ⟨y, hy, r⟩ := g.resolve hs hx'
    cases s with
    | path T =>
      cases T with
      | ref R =>
        simp only at hx
        cases hi : R.indexTy? with
        | none => simp only [hi] at hx; cases hx
        | some it =>
          simp only [hi, bind_eq_ok] at hx
          obtain ⟨i', hi', hx⟩ := hx
          cases hx
          obtain ⟨j, hj, rj⟩ := gi.check hs hi'
          refine ⟨_, ⟨_, hy, by simp only [hi, NTm.idxAt, hj]; rfl⟩, fun σ τ a => ?_⟩
          have e : i'.denote σ = j.denote τ := rj σ τ a
          have := same_app (r σ τ a) (Path.index it.2.2 ((i'.denote σ).getD (PrimTy.dflt _)))
          simp only [Tm.denote, Op2.denote, ← e]
          exact this
      | prim => cases hx
    | _ => cases hx

theorem good_find {p : NPTerm C} (g : Good F N p) : Good F N (NTerm.find .storage p) :=
  .syn rfl fun hs hx => by
    simp only [NTerm.find, NTm.syn, bind_eq_ok] at hx ⊢
    obtain ⟨_, e, ⟨s, x'⟩, hx', hx⟩ := hx
    cases e
    obtain ⟨y, hy, r⟩ := g.resolve hs hx'
    cases s with
    | path T =>
      cases T with
      | prim p =>
        cases hx
        refine ⟨_, ⟨_, rfl, _, hy, rfl⟩, fun σ τ a => ?_⟩
        obtain ⟨e, l, hl, hr⟩ := r σ τ a
        change some (σ.storage.obs.word _) = some (τ.storage.obs.word _)
        rw [← e, hl, a.word l hr]
      | ref => cases hx
    | _ => cases hx

theorem good_len {p : NPTerm C} (g : Good F N p) : Good F N (NTerm.len .storage p) :=
  .syn rfl fun hs hx => by
    simp only [NTerm.len, NTm.syn, NTm.topStorage, NTm.arrayPath, bind_eq_ok] at hx ⊢
    obtain ⟨_, e, ⟨E, p'⟩, ⟨⟨s, x'⟩, hx', hp⟩, hx⟩ := hx
    cases e
    obtain ⟨y, hy, r⟩ := g.resolve hs hx'
    cases s with
    | path T =>
      cases T with
      | ref R =>
        cases R with
        | array E =>
          cases hp
          cases hx
          refine ⟨_, ⟨_, rfl, _, ⟨_, hy, rfl⟩, rfl⟩, fun σ τ a => ?_⟩
          obtain ⟨e, l, hl, hr⟩ := r σ τ a
          change lenW (σ.storage.obs.len _) = lenW (τ.storage.obs.len _)
          rw [← e, hl, a.len l hr]
        | _ => cases hp
      | prim => cases hp
    | _ => cases hp

end Solidity.MachineSpec.Clause
