import Solidity.Correctness.Lowering.Total.Decode.FullDomain.Overflow

/-! Positional laws for independently supplied Source frames. No association
between that frame and the actual decoder request is assumed or established. -/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.Overflow.SourceLocationProjection

open V2 ReferenceLocation

/-- Filtering out primitive slots retains strictly increasing original indices. -/
theorem locations_ordered (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) :
    (locations base a).Pairwise (fun e f => e.index < f.index) := by
  have hz : a.before.zipIdx.Pairwise (fun x y => x.2 < y.2) := by
    apply List.pairwise_map.mp
    simpa only [List.zipIdx_map_snd] using
      (List.pairwise_lt_range' (s := 0) (n := a.before.length))
  apply List.pairwise_filterMap.mpr
  apply hz.imp
  intro x y h e he f hf
  obtain ⟨l, _, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp hf
  exact h

/-- Membership pins the requested owner and original position, including gaps. -/
theorem mem_selected (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (owner : LocalOwner) (index : Nat)
    (e : Packet.Entry) :
    e ∈ Packet.selected (input base a) owner index ↔
      e.owner = owner ∧ e.index = index ∧
      owner = FrameReading.owner base.request ∧
      ∃ ty, a.before[index]? = some ty ∧ ty.loc? = some e.location := by
  simp only [Packet.selected, List.mem_filter, decide_eq_true_eq]
  change (e ∈ locations base a ∧ _) ↔ _
  rw [mem_locations]
  constructor
  · rintro ⟨⟨ho, ty, hi, hl⟩, he, hx⟩
    exact ⟨he, hx, he ▸ ho, ty, hx ▸ hi, hl⟩
  · rintro ⟨he, hx, ho, ty, hi, hl⟩
    exact ⟨⟨he.trans ho, ty, hx.symm ▸ hi, hl⟩, he, hx⟩

/-- At most one annotation is selected at any original position. -/
theorem selected_shape (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (owner : LocalOwner) (index : Nat) :
    Packet.selected (input base a) owner index = [] ∨
      ∃ e, Packet.selected (input base a) owner index = [e] := by
  have hp := (locations_ordered base a).filter
    (fun e => decide (e.owner = owner ∧ e.index = index))
  change (Packet.selected (input base a) owner index).Pairwise _ at hp
  cases hs : Packet.selected (input base a) owner index with
  | nil => exact Or.inl rfl
  | cons e rest =>
    cases rest with
    | nil => exact Or.inr ⟨e, rfl⟩
    | cons f tail =>
      have he := (mem_selected base a owner index e).mp (by rw [hs]; simp)
      have hf := (mem_selected base a owner index f).mp (by rw [hs]; simp)
      rw [hs] at hp
      have hlt := (List.pairwise_cons.mp hp).1 f (by simp)
      omega

/-- Exact singleton criterion; equal types at other positions are retained. -/
theorem selected_eq_singleton (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (owner : LocalOwner) (index : Nat)
    (e : Packet.Entry) :
    Packet.selected (input base a) owner index = [e] ↔
      e.owner = owner ∧ e.index = index ∧
      owner = FrameReading.owner base.request ∧
      ∃ ty, a.before[index]? = some ty ∧ ty.loc? = some e.location := by
  rw [← mem_selected]
  constructor
  · intro h; rw [h]; simp
  · intro h
    rcases selected_shape base a owner index with hn | ⟨f, hf⟩
    · rw [hn] at h; cases h
    · rw [hf] at h
      simpa only [List.mem_singleton.mp h] using hf

/-- Empty selection is exactly the absence of a matching owner and Source slot. -/
theorem selected_eq_nil (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (owner : LocalOwner) (index : Nat) :
    Packet.selected (input base a) owner index = [] ↔
      ¬ (owner = FrameReading.owner base.request ∧
        ∃ ty loc, a.before[index]? = some ty ∧ ty.loc? = some loc) := by
  constructor
  · intro hn ⟨ho, ty, loc, hi, hl⟩
    have hm := (mem_selected base a owner index ⟨owner, index, loc⟩).mpr
      ⟨rfl, rfl, ho, ty, hi, hl⟩
    rw [hn] at hm; cases hm
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨_, _, ho, ty, hi, hl⟩ := (mem_selected base a owner index e).mp he
    exact h ⟨ho, ty, e.location, hi, hl⟩

/-- Reader success combines the actual request table, independent Source slot,
and unchanged constructor compatibility check. It asserts no frame association. -/
theorem read_eq_some (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (owner : LocalOwner) (index : Nat)
    (loc : Source.DataLoc) :
    Packet.read (input base a) owner index = some loc ↔
      owner = FrameReading.owner base.request ∧
      ∃ L name original ty, localTable base.request owner = some L ∧
        L[index]? = some (name, original) ∧ a.before[index]? = some ty ∧
        ty.loc? = some loc ∧ Packet.fits original loc = true := by
  constructor
  · intro h
    obtain ⟨L, name, original, e, ht, hi, hs, hf, he⟩ :=
      (Packet.read_eq_some _ _ _ _).mp h
    have ho := ((selected_eq_singleton base a owner index e).mp hs).2.2.1
    obtain ⟨ty, hty, hl⟩ := read_source base a owner index loc h
    exact ⟨ho, L, name, original, ty, ht, hi, hty, hl, he ▸ hf⟩
  · rintro ⟨ho, L, name, original, ty, ht, hi, hty, hl, hf⟩
    apply (Packet.read_eq_some _ _ _ _).mpr
    exact ⟨L, name, original, ⟨owner, index, loc⟩, ht, hi,
      (selected_eq_singleton base a owner index _).mpr ⟨rfl, rfl, ho, ty, hty, hl⟩,
      hf, rfl⟩

/-- The exact refusal criterion is the negation of the successful witnesses. -/
theorem read_eq_none (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (owner : LocalOwner) (index : Nat) :
    Packet.read (input base a) owner index = none ↔
      ¬ ∃ loc, owner = FrameReading.owner base.request ∧
        ∃ L name original ty, localTable base.request owner = some L ∧
          L[index]? = some (name, original) ∧ a.before[index]? = some ty ∧
          ty.loc? = some loc ∧ Packet.fits original loc = true := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, read_eq_some, not_exists]

/-- An annotation for the active request owner cannot serve another owner. -/
theorem read_wrong_owner (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (owner : LocalOwner) (index : Nat)
    (h : owner ≠ FrameReading.owner base.request) :
    Packet.read (input base a) owner index = none := by
  apply (read_eq_none base a owner index).mpr
  rintro ⟨_, ho, _⟩
  exact h ho

/-- No runtime table means no location can be consumed. -/
theorem read_no_table (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (owner : LocalOwner) (index : Nat)
    (h : localTable base.request owner = none) :
    Packet.read (input base a) owner index = none := by
  apply (read_eq_none base a owner index).mpr
  rintro ⟨_, _, L, _, _, _, ht, _⟩
  rw [h] at ht
  cases ht

/-- A present Source annotation does not fill a missing original local index. -/
theorem read_absent_local (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (owner : LocalOwner) (index : Nat)
    (L : ECtx) (ht : localTable base.request owner = some L) (hi : L[index]? = none) :
    Packet.read (input base a) owner index = none := by
  apply (read_eq_none base a owner index).mpr
  rintro ⟨_, _, L', name, original, _, ht', hi', _⟩
  have he : L' = L := Option.some.inj (ht'.symm.trans ht)
  subst L'
  rw [hi] at hi'
  cases hi'

/-- An absent independent Source index contributes no annotation. -/
theorem read_absent_source (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (owner : LocalOwner) (index : Nat)
    (h : a.before[index]? = none) :
    Packet.read (input base a) owner index = none := by
  apply (read_eq_none base a owner index).mpr
  rintro ⟨_, _, _, _, _, _, _, _, hi, _⟩
  rw [h] at hi
  cases hi

/-- Primitive and all other location-free Source types cause refusal. -/
theorem read_without_location (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (owner : LocalOwner) (index : Nat)
    (ty : Source.STy) (hi : a.before[index]? = some ty) (hl : ty.loc? = none) :
    Packet.read (input base a) owner index = none := by
  apply (read_eq_none base a owner index).mpr
  rintro ⟨_, _, _, _, _, ty', _, _, hi', hl', _⟩
  have he : ty' = ty := Option.some.inj (hi'.symm.trans hi)
  subst ty'
  rw [hl] at hl'
  cases hl'

/-- The supplied Source location must still fit the actual original local. -/
theorem read_incompatible (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (owner : LocalOwner) (index : Nat)
    (L : ECtx) (name : String) (original : LocalTy) (ty : Source.STy) (loc : Source.DataLoc)
    (ht : localTable base.request owner = some L)
    (hi : L[index]? = some (name, original))
    (hs : a.before[index]? = some ty) (hl : ty.loc? = some loc)
    (hf : Packet.fits original loc = false) :
    Packet.read (input base a) owner index = none := by
  apply (read_eq_none base a owner index).mpr
  rintro ⟨loc', _, L', name', original', ty', ht', hi', hs', hl', hf'⟩
  have he : L' = L := Option.some.inj (ht'.symm.trans ht)
  subst L'
  have he := Option.some.inj (hi'.symm.trans hi)
  cases he
  have he : ty' = ty := Option.some.inj (hs'.symm.trans hs)
  subst ty'
  have he : loc' = loc := Option.some.inj (hl'.symm.trans hl)
  subst loc'
  rw [hf] at hf'
  cases hf'

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.Overflow.SourceLocationProjection
