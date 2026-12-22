import Solidity.Calculus.CallFrames.LocSet

/-!
# The frame of a location set

`FramedBy S st st'` is the frame: every value apart from `S` is kept,
and every array not covered by `S` keeps its length, so a write of
`values[i]` keeps `values.length`.  A save at a covered reference is framed
(`FramedBy.save`), which the checker (`CallFrames/Check.lean`) lifts
to programs.

The symbolic comparison is sound for shapes: `Sym.covers_sound`.
-/

namespace Solidity.CallFrames

open Semantics (Selector lookupBy structDef)

variable {C : Contract} {Γ : Ctx}

/-! ## Saves -/

/-- Two typed paths whose labels part, part (`Path.Diverges`). -/
theorem diverges_of_partL : {T U W : Ty} → (p : Path T U) → (q : Path T W) →
    PartL p.labels q.labels → Path.Diverges p q
  | _, _, _, .nil, q, h => by rw [Path.labels_nil] at h; exact h.elim
  | _, _, _, .field hf p, .nil, h | _, _, _, .at _ p, .nil, h | _, _, _, .atF _ p, .nil, h
  | _, _, _, .key _ p, .nil, h => by
    simp only [Path.labels_nil, Path.labels_field, Path.labels_at, Path.labels_atF,
      Path.labels_key, PartL] at h
  | _, _, _, @Path.field s f T U hf p, @Path.field _ g T' _ hg q, h => by
    rw [Path.labels_field, Path.labels_field] at h
    by_cases e : f = g
    · subst e
      have hT : T = T' := Option.some.inj (hf.symm.trans hg)
      subst hT
      exact .fieldIn hf (diverges_of_partL p q (h.resolve_left fun h => h rfl))
    · exact .field hf hg p q e
  | _, _, _, .at i p, .at j q, h => by
    rw [Path.labels_at, Path.labels_at] at h
    by_cases e : i = j
    · subst e; exact .atIn i (diverges_of_partL p q (h.resolve_left fun h => h rfl))
    · exact .at p q e
  | _, _, _, .atF i p, .atF j q, h => by
    rw [Path.labels_atF, Path.labels_atF] at h
    by_cases e : i = j
    · subst e; exact .atFIn i (diverges_of_partL p q (h.resolve_left fun h => h rfl))
    · exact .atF p q e
  | _, _, _, .key i p, .key j q, h => by
    rw [Path.labels_key, Path.labels_key] at h
    by_cases e : i = j
    · subst e; exact .keyIn i (diverges_of_partL p q (h.resolve_left fun h => h rfl))
    · exact .key p q e

/-- The live length of an array, `0` at the other types: the part of a value
a write below it keeps. -/
def size : {T : Ty} → SVal T → Nat
  | _, @SVal.array _ n _ _ _ => n
  | _, _ => 0

/-- **A save strictly below a value keeps its length**: `values[i] = v;`
keeps `values.length`. -/
theorem size_saveM_below : {T U W : Ty} → (p : Path T U) → (q : Path T W) → (x x' : SVal T) →
    (v : SVal U) → (∃ a t, p.labels = q.labels ++ a :: t) → x.saveM p v = some x' →
    (x'.findM q).map size = (x.findM q).map size
  | _, _, _, .nil, q, _, _, _, h, _ => by
    obtain ⟨a, t, h⟩ := h
    rw [Path.labels_nil] at h
    exact absurd h.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | _, _, _, .field hf p, .nil, .struct fs, x', v, _, hs => by
    simp only [SVal.saveM, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
    obtain ⟨_, _, rfl⟩ := hs
    simp only [SVal.findM, Option.map_some, size]
  | _, _, _, .at i p, .nil, .array e sh hn, x', v, _, hs => by
    simp only [SVal.saveM] at hs
    split at hs
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, _, rfl⟩ := hs
      simp only [SVal.findM, Option.map_some, size, List.length_take, List.length_set,
        List.length_append, SVec.length_toList]
      congr 1
      omega
    · simp only [reduceCtorEq] at hs
  | _, _, _, .atF i p, .nil, .fixed e, x', v, _, hs => by
    simp only [SVal.saveM] at hs
    split at hs
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, _, rfl⟩ := hs
      simp only [SVal.findM, Option.map_some, size]
    · simp only [reduceCtorEq] at hs
  | _, _, _, .key k p, .nil, .map m d, x', v, _, hs => by
    simp only [SVal.saveM] at hs
    split at hs <;>
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, _, rfl⟩ := hs
      simp only [SVal.findM, Option.map_some, size]
  | _, _, _, @Path.field s f T U hf p, @Path.field _ g T' _ hg q, .struct fs, x', v, h, hs => by
    obtain ⟨a, t, h⟩ := h
    rw [Path.labels_field, Path.labels_field, List.cons_append] at h
    injection h with h₁ h₂
    cases h₁
    have hT : T = T' := Option.some.inj (hf.symm.trans hg)
    subst hT
    simp only [SVal.saveM, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
    obtain ⟨y, hy, rfl⟩ := hs
    simp only [SVal.findM, SFields.get_set_same]
    exact size_saveM_below p q _ _ v ⟨a, t, h₂⟩ hy
  | _, _, _, .at i p, .at j q, .array e sh hn, x', v, h, hs => by
    obtain ⟨a, t, h⟩ := h
    rw [Path.labels_at, Path.labels_at, List.cons_append] at h
    injection h with h₁ h₂
    cases h₁
    simp only [SVal.saveM] at hs
    split at hs
    · rename_i x0 hx
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, hy, rfl⟩ := hs
      have hl : i.1.toNat < (e.toList ++ sh.toList).length := (List.getElem?_eq_some_iff.mp hx).1
      simp only [SVal.findM, SVec.toList_ofList, SList.toList_ofList, List.take_append_drop,
        List.getElem?_set_self hl, hx]
      exact size_saveM_below p q _ _ v ⟨a, t, h₂⟩ hy
    · simp only [reduceCtorEq] at hs
  | _, _, _, .atF i p, .atF j q, .fixed e, x', v, h, hs => by
    obtain ⟨a, t, h⟩ := h
    rw [Path.labels_atF, Path.labels_atF, List.cons_append] at h
    injection h with h₁ h₂
    cases h₁
    simp only [SVal.saveM] at hs
    split at hs
    · rename_i x0 hx
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, hy, rfl⟩ := hs
      have hl : i.1.toNat < e.toList.length := (List.getElem?_eq_some_iff.mp hx).1
      simp only [SVal.findM, SVec.toList_set, List.getElem?_set_self hl, hx]
      exact size_saveM_below p q _ _ v ⟨a, t, h₂⟩ hy
    · simp only [reduceCtorEq] at hs
  | _, _, _, .key k p, .key j q, .map m d, x', v, h, hs => by
    obtain ⟨a, t, h⟩ := h
    rw [Path.labels_key, Path.labels_key, List.cons_append] at h
    injection h with h₁ h₂
    cases h₁
    simp only [SVal.saveM] at hs
    split at hs
    · rename_i x0 hx
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, hy, rfl⟩ := hs
      simp only [SVal.findM, SMap.toList_ofList, Semantics.lookupBy_setBy_self, hx]
      exact size_saveM_below p q _ _ v ⟨a, t, h₂⟩ hy
    · rename_i hx
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨y, hy, rfl⟩ := hs
      simp only [SVal.findM, SMap.toList_ofList, Semantics.lookupBy_setBy_self, hx]
      exact size_saveM_below p q _ _ v ⟨a, t, h₂⟩ hy

/-! ## The storage frame -/

/-- **`st'` is `st` outside the locations `S`**: every value that shares no
storage with `S` is the same, and so is the length of every array `S` does
not cover (`values.length` past a write of `values[i]`). -/
structure FramedBy (S : List Shape) (st st' : Storage C) : Prop where
  find : ∀ {U : Ty} (r : SRef C U), Outside S r → st'.find r = st.find r
  size : ∀ {U : Ty} (r : SRef C U), (∀ s ∈ S, ¬ s.Covers r) →
    (st'.find r).map size = (st.find r).map size

namespace FramedBy

variable {S : List Shape} {st st₁ st₂ : Storage C}

theorem refl (S : List Shape) (st : Storage C) : FramedBy S st st :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem trans (h : FramedBy S st st₁) (h' : FramedBy S st₁ st₂) : FramedBy S st st₂ :=
  ⟨fun r hr => (h'.find r hr).trans (h.find r hr), fun r hr => (h'.size r hr).trans (h.size r hr)⟩

/-- **A save at a covered location is framed**: `balances[to] = v;` by
`assignable balances[to]`. -/
theorem save {U : Ty} {r : SRef C U} {v : SVal U} (hr : ∃ s ∈ S, s.Covers r)
    (h : st.save r v = some st₁) : FramedBy S st st₁ := by
  obtain ⟨s, hs, hroot, hsteps⟩ := hr
  unfold Storage.save at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, hx, rfl⟩ := h
  rw [SVal.save_eq_saveM] at hx
  have key : ∀ {W : Ty} (q : SRef C W), (r.root = q.root → PartL r.path.labels q.path.labels) →
      Storage.find (SFields.set st r.hroot x) q = st.find q := by
    intro W q hq
    unfold Storage.find
    by_cases e : r.root = q.root
    · obtain ⟨n, hn, p⟩ := r
      obtain ⟨m, hm, q⟩ := q
      cases e
      have hT := Option.some.inj (hn.symm.trans hm)
      subst hT
      rw [SFields.get_set_same, SVal.find_eq_findM, SVal.find_eq_findM]
      exact SVal.findM_saveM_diverges (diverges_of_partL p q (hq rfl)) _ v hx
    · rw [SFields.get_set_ne _ _ _ e]
  refine ⟨fun q hq => key q fun e => ?_, fun q hq => ?_⟩
  · exact partL_of_covers _ _ _ hsteps ((hq s hs).resolve_left fun hn => hn (hroot.trans e))
  · by_cases e : r.root = q.root
    · rcases part_or_above _ _ q.path.labels hsteps
        (fun hc => hq s hs ⟨hroot.trans e, hc⟩) with hp | ha
      · rw [key q fun _ => hp]
      · obtain ⟨n, hn, p⟩ := r
        obtain ⟨m, hm, q⟩ := q
        cases e
        have hT := Option.some.inj (hn.symm.trans hm)
        subst hT
        unfold Storage.find
        rw [SFields.get_set_same, SVal.find_eq_findM, SVal.find_eq_findM]
        exact size_saveM_below p q _ _ v ha hx
    · rw [key q fun h => absurd h e]

/-- An assignment at a covered location is framed. -/
theorem write {U : Ty} {r : SRef C U} {v : SVal U} (hr : ∃ s ∈ S, s.Covers r)
    (h : st.write r v = some st₁) : FramedBy S st st₁ := by
  unfold Storage.write at h
  split at h
  · exact save hr h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    exact save hr h

/-- `delete balances[a];` at a covered location is framed. -/
theorem delete {U : Ty} {r : SRef C U} (hr : ∃ s ∈ S, s.Covers r)
    (h : st.delete r = some st₁) : FramedBy S st st₁ := by
  unfold Storage.delete at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  exact save hr h

/-- `values.push(v);` with `values` covered is framed. -/
theorem push {E : Ty} {r : SRef C (.ref (.array E))} {val : SVal E → Option (SVal E)}
    (hr : ∃ s ∈ S, s.Covers r) (h : st.push r val = some st₁) : FramedBy S st st₁ := by
  unfold Storage.push at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · exact save hr h
  · cases h

/-- `values.push()` as a place, with `values` covered, is framed. -/
theorem pushPlace {E : Ty} {r : SRef C (.ref (.array E))} {n : PrimTy.uint.Denote}
    (hr : ∃ s ∈ S, s.Covers r) (h : st.pushPlace r = some (st₁, n)) : FramedBy S st st₁ :=
  push hr (Storage.push_of_pushPlace h)

/-- `values.pop();` with `values` covered is framed. -/
theorem pop {E : Ty} {r : SRef C (.ref (.array E))} {keep : Bool}
    (hr : ∃ s ∈ S, s.Covers r) (h : st.pop keep r = some st₁) : FramedBy S st st₁ := by
  unfold Storage.pop at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · cases h
  · exact save hr h

end FramedBy

/-! ## Symbolic comparison is sound -/

/-- A step below another denotes at least its labels. -/
theorem Step.le_sound (σ : State C Γ) {d w : Step C Γ} (h : d.le w = true) {b : Selector}
    (hw : Hit (w.label σ) b) : Hit (d.label σ) b := by
  cases d <;> cases w <;> simp only [Step.le, Bool.false_eq_true, decide_eq_true_eq] at h
  · subst h; exact hw
  · cases keyCode_inj _ _ h; exact hw
  · cases keyCode_inj _ _ h; exact hw
  all_goals exact fun _ h => by cases h

theorem Step.prefixes_sound (σ : State C Γ) : (ds ws : List (Step C Γ)) → (l : List Selector) →
    Step.prefixes ds ws = true → FitsL (ws.map (Step.label σ)) l →
    CoversL (ds.map (Step.label σ)) l
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => h.elim
  | d :: ds, w :: ws, b :: l, h, hf => by
    simp only [Step.prefixes, Bool.and_eq_true] at h
    exact ⟨Step.le_sound σ h.1 hf.1, Step.prefixes_sound σ ds ws l h.2 hf.2⟩

theorem Step.touches_sound (σ : State C Γ) : (ds ws : List (Step C Γ)) → (l : List Selector) →
    Step.touches ds ws = true → FitsL (ws.map (Step.label σ)) l →
    ¬ PartsL (ds.map (Step.label σ)) l
  | [], _, _, _, _ => id
  | _ :: _, _, [], _, _ => id
  | _ :: _, [], _ :: _, _, h => h.elim
  | d :: ds, w :: ws, b :: l, h, hf => by
    simp only [Step.touches, Bool.and_eq_true] at h
    exact fun hp => hp.elim (· (Step.le_sound σ h.1 hf.1))
      (Step.touches_sound σ ds ws l h.2 hf.2)

theorem Base.same_sound {a b : Base C Γ} (h : a.same b = true) : a = b := by
  cases a <;> cases b <;> simp only [Base.same, Bool.false_eq_true, decide_eq_true_eq] at h
  · rw [h]
  · rename_i R i R' j
    have h' := i.getElem?_toNat.symm.trans ((congrArg (Γ[·]?) h).trans j.getElem?_toNat)
    cases h'
    rw [Idx.toNat_inj _ _ h]

/-- `r` is a location `y` names, past the base `y` starts at. -/
theorem fits_split {σ : State C Γ} {y : Sym C Γ} {s b : Shape} {U : Ty} {r : SRef C U}
    (hs : y.shape σ = some s) (hb : y.base.shape σ = some b) (hf : s.Fits r) :
    ∃ l m, r.path.labels = l ++ m ∧ b.steps = l.map some ∧ b.root = r.root ∧
      FitsL (y.steps.map (Step.label σ)) m := by
  unfold Sym.shape at hs
  rw [hb] at hs
  cases hs
  have hex : ∃ l : List Selector, b.steps = l.map some := by
    cases hy : y.base with
    | root r => rw [hy] at hb; cases hb; exact ⟨[], rfl⟩
    | alias R i =>
      rw [hy] at hb
      simp only [Base.shape, Option.map_eq_some_iff] at hb
      obtain ⟨r, _, rfl⟩ := hb
      exact ⟨r.path.labels, rfl⟩
  obtain ⟨l, hl⟩ := hex
  have hf2 : FitsL (b.steps ++ y.steps.map (Step.label σ)) r.path.labels := hf.2
  rw [hl] at hf2
  obtain ⟨m, hm, hm'⟩ := fitsL_some_append l _ _ hf2
  exact ⟨l, m, hm, hl, hf.1, hm'⟩

/-- A location the symbolic check covers is covered in every state. -/
theorem Sym.covers_sound {σ : State C Γ} {d w : Sym C Γ} (h : d.covers w = true) {s : Shape}
    (hs : w.shape σ = some s) {U : Ty} {r : SRef C U} (hf : s.Fits r) :
    ∃ s', d.shape σ = some s' ∧ s'.Covers r := by
  simp only [Sym.covers, Bool.and_eq_true] at h
  have hb := Base.same_sound h.1
  cases hbs : w.base.shape σ with
  | none => unfold Sym.shape at hs; rw [hbs] at hs; cases hs
  | some b =>
    obtain ⟨l, m, hl, hbl, hr, hm⟩ := fits_split hs hbs hf
    refine ⟨⟨b.root, b.steps ++ d.steps.map (Step.label σ)⟩, ?_, hr, ?_⟩
    · unfold Sym.shape; rw [hb, hbs]; rfl
    · rw [hl]
      refine coversL_append ?_ (Step.prefixes_sound σ _ _ _ h.2 hm)
      rw [hbl]
      exact (fitsL_some l l).2 rfl

/-- A location the symbolic check meets is met in every state. -/
theorem Sym.meets_sound {σ : State C Γ} {d w : Sym C Γ} (h : d.meets w = true) {s : Shape}
    (hs : w.shape σ = some s) {U : Ty} {r : SRef C U} (hf : s.Fits r) :
    ∃ s', d.shape σ = some s' ∧ ¬ s'.Apart r := by
  simp only [Sym.meets, Bool.and_eq_true] at h
  have hb := Base.same_sound h.1
  cases hbs : w.base.shape σ with
  | none => unfold Sym.shape at hs; rw [hbs] at hs; cases hs
  | some b =>
    obtain ⟨l, m, hl, hbl, hr, hm⟩ := fits_split hs hbs hf
    refine ⟨⟨b.root, b.steps ++ d.steps.map (Step.label σ)⟩, ?_, ?_⟩
    · unfold Sym.shape; rw [hb, hbs]; rfl
    · rintro (hp | hp)
      · exact hp hr
      · rw [hl, hbl] at hp
        revert hp
        show ¬ PartsL (l.map some ++ _) (l ++ m)
        clear hl hbl hf hs
        induction l with
        | nil => exact Step.touches_sound σ _ _ _ h.2 hm
        | cons a l ih => exact fun hp => hp.elim (fun h => h fun _ e => (Option.some.inj e).symm) ih

end Solidity.CallFrames
