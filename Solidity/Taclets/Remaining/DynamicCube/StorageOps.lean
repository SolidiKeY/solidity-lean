import Solidity.Taclets.Remaining.DynamicCube.Storage

/-! A dynamic-cube root pushed onto and copied over.  A length past which nothing is live is
all that is said of an old slot: `delete` keeps the slots past the end, so an empty push
exposes whatever the storage held (`Obs.extend`). -/

namespace Solidity.DynamicCube

open Semantics

variable {C : Contract}

/-! ## Observations of a cube -/

theorem find_cell_len (o : TVal Cube) (i j : PrimTy.uint.Denote) :
    (o.find (.at i (.atF j .nil)) : TVal Cell).len .nil = o.len (.at i (.atF j .nil)) := by
  simp only [Obs.find_len, ObsLoc.app_path, Path.append_at, Path.append_atF, Path.append_nil]
theorem find_cell_word (o : TVal Cube) (i j k : PrimTy.uint.Denote) :
    (o.find (.at i (.atF j .nil)) : TVal Cell).word (.at k .nil) =
      o.word (.at i (.atF j (.at k .nil))) := by
  simp only [Obs.find_word, ObsLoc.app_path, Path.append_at, Path.append_atF, Path.append_nil]

theorem uintOfNat_toNat_ne {n : Nat} (hn : n < 2 ^ 256) {c : PrimTy.uint.Denote}
    (h : c.1.toNat < n) : uintOfNat n ≠ c := fun e => by
  rw [← e, uintOfNat_val hn] at h
  exact Nat.lt_irrefl _ (by simpa only [Int.toNat_natCast] using h)

/-- One more live element of a cell, `x` in its slot. -/
theorem cell_push {v v' : SVal Cube} {i j : PrimTy.uint.Denote} {x : TVal (.prim .uint)}
    (hn : cellLen v i j < 2 ^ 256)
    (h : v'.obs = v.obs.save (.at i (.atF j .nil)) (TVal.pushA (v.obs.find (.at i (.atF j .nil))) x)) :
    len v' = len v ∧ cellLen v' i j = cellLen v i j + 1 ∧
      (∀ a b, ¬ (i = a ∧ j = b) → cellLen v' a b = cellLen v a b) ∧
      (∀ a b c, c.1.toNat < cellLen v a b → word v' a b c = word v a b c) := by
  refine ⟨?_, ?_, fun a b hne => ?_, fun a b c hc => ?_⟩
  · show v'.obs.len _ = _; rw [h]; rfl
  · show v'.obs.len _ = _; rw [h]
    simp only [Obs.save, ObsLoc.strip?_path, Path.strip?, if_true]
    exact congrArg (· + 1) (find_cell_len v.obs i j)
  · show v'.obs.len _ = _; rw [h]
    refine Obs.save_len_frame _ _ ?_
    simp only [ObsLoc.strip?_path, Path.strip?]
    split <;> (try rfl)
    split <;> (try rfl)
    exact absurd ⟨‹_›, ‹_›⟩ hne
  · show v'.obs.word _ = _; rw [h]
    simp only [Obs.save, ObsLoc.strip?_path, Path.strip?]
    by_cases e₁ : i = a
    · by_cases e₂ : j = b
      · subst e₁ e₂
        simp only [if_true]
        refine Eq.trans ?_ (find_cell_word v.obs i j c)
        refine (Obs.save_word_frame (p := (Path.at (uintOfNat _) .nil : Path Cell (.prim .uint))) _ _ ?_ :)
        rw [find_cell_len]
        simp only [ObsLoc.strip?_path, Path.strip?]
        exact if_neg (uintOfNat_toNat_ne hn hc)
      · simp only [if_neg e₂, ite_self]; rfl
    · simp only [if_neg e₁]; rfl

/-- One more live row, whatever its slot holds: the rows before keep. -/
theorem row_push {v v' : SVal Cube} {x : TVal Row} (hn : len v < 2 ^ 256)
    (h : v'.obs = TVal.pushA v.obs x) :
    len v' = len v + 1 ∧
      (∀ a b, a.1.toNat < len v → cellLen v' a b = cellLen v a b) ∧
      (∀ a b c, a.1.toNat < len v → word v' a b c = word v a b c) ∧
      (∀ b, cellLen v' (uintOfNat (len v)) b = x.len (.atF b .nil)) ∧
      (∀ b c, word v' (uintOfNat (len v)) b c = x.word (.atF b (.at c .nil))) := by
  refine ⟨?_, fun a b ha => ?_, fun a b c ha => ?_, fun b => ?_, fun b c => ?_⟩
  · show v'.obs.len _ = _; rw [h]; rfl
  · show v'.obs.len _ = _; rw [h]
    refine (Obs.save_len_frame (p := (Path.at (uintOfNat (len v)) .nil : Path Cube Row)) _ _ ?_ :)
    simp only [ObsLoc.strip?_path, Path.strip?]
    rw [if_neg (uintOfNat_toNat_ne hn ha)]
  · show v'.obs.word _ = _; rw [h]
    refine (Obs.save_word_frame (p := (Path.at (uintOfNat (len v)) .nil : Path Cube Row)) _ _ ?_ :)
    simp only [ObsLoc.strip?_path, Path.strip?]
    rw [if_neg (uintOfNat_toNat_ne hn ha)]
  · show v'.obs.len _ = _; rw [h]
    show (Obs.save v.obs (Path.at (uintOfNat (len v)) .nil : Path Cube Row) x).len
      (.at (uintOfNat (len v)) (.atF b .nil)) = _
    simp only [Obs.save, ObsLoc.strip?_path, Path.strip?, if_true]
  · show v'.obs.word _ = _; rw [h]
    show (Obs.save v.obs (Path.at (uintOfNat (len v)) .nil : Path Cube Row) x).word
      (.at (uintOfNat (len v)) (.atF b (.at c .nil))) = _
    simp only [Obs.save, ObsLoc.strip?_path, Path.strip?, if_true]

theorem row_setLen {v v' : SVal Cube} (h : v'.obs = TVal.setLen v.obs (len v + 1)) :
    len v' = len v + 1 ∧
      (∀ a b, cellLen v' a b = cellLen v a b) ∧ (∀ a b c, word v' a b c = word v a b c) := by
  refine ⟨?_, fun a b => ?_, fun a b c => ?_⟩
  · show v'.obs.len _ = _; rw [h]; rfl
  · show v'.obs.len _ = _; rw [h]; rfl
  · show v'.obs.word _ = _; rw [h]; rfl

theorem row_extend {v v' : SVal Cube} (hn : len v < 2 ^ 256) (h : v'.obs = TVal.extendA v.obs) :
    len v' = len v + 1 ∧
      (∀ a b, a.1.toNat < len v → cellLen v' a b = cellLen v a b) ∧
      (∀ a b c, a.1.toNat < len v → word v' a b c = word v a b c) := by
  unfold TVal.extendA at h
  split at h
  · have := row_push hn h; exact ⟨this.1, this.2.1, this.2.2.1⟩
  · have := row_setLen h; exact ⟨this.1, fun a b _ => this.2.1 a b, fun a b c _ => this.2.2 a b c⟩

/-- A cube copied over another shows the copy's live part. -/
theorem overlay_live {v v' w : SVal Cube} (h : v'.obs = v.obs.overlay w.obs) :
    len v' = len w ∧
      (∀ a b, a.1.toNat < len w → cellLen v' a b = cellLen w a b) ∧
      (∀ a b c, a.1.toNat < len w → c.1.toNat < cellLen w a b → word v' a b c = word w a b c) := by
  have hh : w.obs.has .nil = true := by show (w.findM .nil).isSome = _; rw [SVal.findM_nil']; rfl
  have fl : ∀ a b, ((w.obs.find (.at a .nil) : TVal Row).find (.atF b .nil) : TVal Cell).len .nil =
      cellLen w a b := fun a b => by
    simp only [Obs.find_len, ObsLoc.app_path, Path.append_at, Path.append_atF, Path.append_nil]; rfl
  refine ⟨?_, fun a b ha => ?_, fun a b c ha hc => ?_⟩
  · show v'.obs.len _ = _; rw [h]; rfl
  · show v'.obs.len _ = _; rw [h]
    refine (if_pos hh).trans ((if_pos ha).trans ?_)
    exact fl a b
  · have hcell : ((w.obs.find (.at a .nil) : TVal Row).find (.atF b .nil) : TVal Cell).has .nil =
        true := by
      show w.obs.has _ = _
      simp only [ObsLoc.app_path, Path.append_at, Path.append_atF, Path.append_nil]
      have hc' : c.1.toNat < SVal.lenOf (w.findM (.at a (.atF b .nil))) := hc
      show (w.findM (.at a (.atF b .nil))).isSome = true
      cases hx : w.findM (.at a (.atF b .nil)) with
      | none => rw [hx] at hc'; exact absurd hc' (Nat.not_lt_zero _)
      | some _ => rfl
    show v'.obs.word _ = _; rw [h]
    refine (if_pos hh).trans ((if_pos ha).trans ((if_pos hcell).trans
      ((if_pos (by rw [fl]; exact hc)).trans ?_)))
    show w.obs.word _ = _
    simp only [ObsLoc.app_path, Path.append_at, Path.append_atF, Path.append_nil]; rfl

theorem cellLen_lt (v : SVal Cube) (i j : PrimTy.uint.Denote) : cellLen v i j < 2 ^ 256 := by
  show SVal.lenOf (v.findM (.at i (.atF j .nil))) < _
  cases v.findM (.at i (.atF j .nil)) with
  | none => exact Nat.two_pow_pos _
  | some x => exact (SVal.view x : ArrView (.prim .uint)).hn
theorem len_lt (v : SVal Cube) : len v < 2 ^ 256 := by
  show SVal.lenOf (v.findM .nil) < _
  rw [SVal.findM_nil']
  exact (SVal.view v : ArrView Row).hn

theorem cell_some {v : SVal Cube} {i j : PrimTy.uint.Denote} (hi : i.1.toNat < len v)
    (hj : j.1.toNat < 2) :
    ∃ x : SVal Cell, v.findM (.at i (.atF j .nil)) = some x := by
  obtain ⟨x, hx⟩ := row_some hi
  have : v.findM (.at i (.atF j .nil)) = x.findM (.atF j .nil) := by
    have := SVal.findM_append v (.at i .nil) (.atF j .nil : Path Row Cell)
    rw [hx, Path.append_at, Path.append_nil] at this; exact this
  rw [this]
  cases x with
  | fixed f =>
  have hl : j.1.toNat < f.toList.length := by rw [SVec.length_toList]; exact hj
  exact ⟨_, by rw [SVal.findM_atF', List.getElem?_eq_getElem hl, Option.bind_some, SVal.findM_nil']⟩

/-! ## A cube root in storage -/

section Root

variable {r : Name} (hr : C.rootType r = some Cube) {st : Storage C}

theorem find_cell {i j : PrimTy.uint.Denote} (hi : i.1.toNat < len (st.get hr)) (hj : j.1.toNat < 2) :
    ∃ x : SVal Cell, st.find (cellRef hr i j) = some x := by
  obtain ⟨x, hx⟩ := cell_some hi hj
  exact ⟨x, (SVal.find_eq_findM _ _).trans hx⟩

theorem find_ref {U : Ty} (p : Path Cube U) :
    st.obs.find (.ref ⟨r, hr, p⟩) = (st.get hr).obs.find p := by
  have e : (SLoc.ref ⟨r, hr, p⟩ : SLoc C U) = ObsLoc.app (SLoc.ref (SRef.ofRoot r hr)) p := by
    show _ = SLoc.ref ⟨r, hr, Path.nil.append p⟩
    rw [Path.append_nil]
  rw [e, ← Obs.find_find, Storage.obs_find_root]

theorem find_nil_obs (v : SVal Cube) : v.obs.find .nil = v.obs := TVal.find_nil_self _

/-- `r = v`, a cube. -/
theorem write_root (v : SVal Cube) :
    ∃ st', st.write (SRef.ofRoot r hr) v = some st' ∧ Others st st' r ∧
      len (st'.get hr) = len v ∧
      (∀ a b, a.1.toNat < len v → cellLen (st'.get hr) a b = cellLen v a b) ∧
      ∀ a b c, a.1.toNat < len v → c.1.toNat < cellLen v a b →
        word (st'.get hr) a b c = word v a b c := by
  obtain ⟨st', h⟩ := write_of_find (find_root hr (st := st)) v
  have := save_root hr (Storage.obs_write h)
  refine ⟨st', h, this.2, overlay_live (v := st.get hr) ?_⟩
  rw [this.1, find_ref, find_nil_obs]; rfl

/-- `r.push()`. -/
theorem push_root {st' : Storage C} (h : st.push (SRef.ofRoot r hr) some = some st') :
    Others st st' r ∧ len (st'.get hr) = len (st.get hr) + 1 ∧
      (∀ a b, a.1.toNat < len (st.get hr) → cellLen (st'.get hr) a b = cellLen (st.get hr) a b) ∧
      ∀ a b c, a.1.toNat < len (st.get hr) → word (st'.get hr) a b c = word (st.get hr) a b c := by
  have := save_root hr (Storage.obs_push_slot h)
  refine ⟨this.2, row_extend (len_lt _) ?_⟩
  rw [this.1, find_ref, find_nil_obs]
  rfl

/-- `r.push(x)`, a row. -/
theorem push_row {st' : Storage C} {x : SVal Row}
    (h : st.push (SRef.ofRoot r hr) (fun _ => some x.strip) = some st') :
    Others st st' r ∧ len (st'.get hr) = len (st.get hr) + 1 ∧
      (∀ b, cellLen (st'.get hr) (uintOfNat (len (st.get hr))) b = x.obs.len (.atF b .nil)) ∧
      ∀ b c, c.1.toNat < x.obs.len (.atF b .nil) →
        word (st'.get hr) (uintOfNat (len (st.get hr))) b c = x.obs.word (.atF b (.at c .nil)) := by
  have := save_root hr (Storage.obs_push h)
  rw [find_ref, find_nil_obs] at this
  have hp := row_push (len_lt (st.get hr)) (v' := st'.get hr) (x := x.strip.obs) (by rw [this.1]; rfl)
  refine ⟨this.2, hp.1, fun b => (hp.2.2.2.1 b).trans ?_, fun b c hc => (hp.2.2.2.2 b c).trans ?_⟩
  · rw [SVal.obs_strip]
    show ((x.obs.find (.atF b .nil)) : TVal Cell).len .nil = _
    simp only [Obs.find_len, ObsLoc.app_path, Path.append_atF, Path.append_nil]
  · rw [SVal.obs_strip]
    have fl : ((x.obs.find (.atF b .nil)) : TVal Cell).len .nil = x.obs.len (.atF b .nil) := by
      simp only [Obs.find_len, ObsLoc.app_path, Path.append_atF, Path.append_nil]
    refine (if_pos (by rw [fl]; exact hc)).trans ?_
    show x.obs.word _ = _
    simp only [ObsLoc.app_path, Path.append_at, Path.append_atF, Path.append_nil]

theorem extendA_prim (a : TVal Cell) : a.extendA = a.pushA (SVal.dflt (.prim .uint)).obs := rfl

/-- `r[i][j].push()`. -/
theorem push_cell {st' : Storage C} {i j : PrimTy.uint.Denote}
    (h : st.push (cellRef hr i j) some = some st') :
    Others st st' r ∧ len (st'.get hr) = len (st.get hr) ∧
      cellLen (st'.get hr) i j = cellLen (st.get hr) i j + 1 ∧
      (∀ a b, ¬ (i = a ∧ j = b) → cellLen (st'.get hr) a b = cellLen (st.get hr) a b) ∧
      ∀ a b c, c.1.toNat < cellLen (st.get hr) a b → word (st'.get hr) a b c = word (st.get hr) a b c := by
  have := save_root hr (Storage.obs_push_slot h)
  refine ⟨this.2, cell_push (cellLen_lt _ _ _) (x := (SVal.dflt (.prim .uint)).obs) ?_⟩
  rw [this.1, find_ref, extendA_prim]

/-- What another root shows is kept. -/
theorem Others.keep {st' : Storage C} {r' : Name} (h : Others st st' r') (hne : r ≠ r') :
    len (st'.get hr) = len (st.get hr) ∧
      (∀ a b, cellLen (st'.get hr) a b = cellLen (st.get hr) a b) ∧
      ∀ a b c, word (st'.get hr) a b c = word (st.get hr) a b c := by
  have e := h hr hne
  refine ⟨?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
  · show (st'.get hr).obs.len _ = _; rw [e]; rfl
  · show (st'.get hr).obs.len _ = _; rw [e]; rfl
  · show (st'.get hr).obs.word _ = _; rw [e]; rfl

end Root

end Solidity.DynamicCube
