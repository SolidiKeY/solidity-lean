import Solidity.Taclets.Remaining.DynamicCube.Memory

/-! Storage at a dynamic-cube root (`uint[][2][]`): what each operation the four functions
make leaves of its length, its cells' lengths and its words.  A length past which nothing is
live is all that is said of an old slot: `delete` keeps the slots past the end, so an empty
push exposes whatever the storage held (`Obs.extend`). -/

namespace Solidity.DynamicCube

open Semantics

variable {C : Contract}

/-! ## Observations of a cube -/

theorem len_eq (v : SVal Cube) : len v = v.obs.len .nil := rfl

theorem find_cell_len (o : TVal Cube) (i j : PrimTy.uint.Denote) :
    (o.find (.at i (.atF j .nil)) : TVal Cell).len .nil = o.len (.at i (.atF j .nil)) := by
  simp only [Obs.find_len, ObsLoc.app_path, Path.append_at, Path.append_atF, Path.append_nil]
theorem find_cell_word (o : TVal Cube) (i j k : PrimTy.uint.Denote) :
    (o.find (.at i (.atF j .nil)) : TVal Cell).word (.at k .nil) =
      o.word (.at i (.atF j (.at k .nil))) := by
  simp only [Obs.find_word, ObsLoc.app_path, Path.append_at, Path.append_atF, Path.append_nil]

/-- The word of a cell saved into: its own elsewhere. -/
theorem word_save {v v' : SVal Cube} {i j k : PrimTy.uint.Denote} {x : TVal (.prim .uint)}
    (h : v'.obs = v.obs.save (.at i (.atF j (.at k .nil))) x) :
    len v' = len v ∧ (∀ a b, cellLen v' a b = cellLen v a b) ∧
      word v' i j k = x.word .nil ∧
      ∀ a b c, ¬ (i = a ∧ j = b ∧ k = c) → word v' a b c = word v a b c := by
  refine ⟨?_, fun a b => ?_, ?_, fun a b c hne => ?_⟩
  · show v'.obs.len _ = _; rw [h]; rfl
  · show v'.obs.len _ = _; rw [h]
    refine Obs.save_len_frame _ _ ?_
    simp only [ObsLoc.strip?_path, Path.strip?]
    split <;> (try rfl)
    split <;> rfl
  · show v'.obs.word _ = _; rw [h]; exact Obs.save_word_same _ _ _
  · show v'.obs.word _ = _; rw [h]
    refine Obs.save_word_frame _ _ ?_
    simp only [ObsLoc.strip?_path, Path.strip?]
    split <;> (try rfl)
    split <;> (try rfl)
    split <;> (try rfl)
    exact absurd ⟨‹_›, ‹_›, ‹_›⟩ hne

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

/-! ## A cube's values -/

theorem row_some {v : SVal Cube} {i : PrimTy.uint.Denote} (hi : i.1.toNat < len v) :
    ∃ x : SVal Row, v.findM (.at i .nil) = some x := by
  cases v with
  | array e sh hn =>
  have hl : i.1.toNat < e.toList.length := by rw [SVec.length_toList]; exact hi
  exact ⟨_, by rw [SVal.findM_at_nil, List.getElem?_append_left hl, List.getElem?_eq_getElem hl]⟩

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

theorem word_some {v : SVal Cube} {i j k : PrimTy.uint.Denote} (hk : k.1.toNat < cellLen v i j) :
    ∃ x : SVal (.prim .uint), v.findM (.at i (.atF j (.at k .nil))) = some x ∧ x.view = word v i j k := by
  have hc := SVal.findM_append v (.at i (.atF j .nil)) (.at k .nil : Path Cell (.prim .uint))
  rw [Path.append_at, Path.append_atF, Path.append_nil] at hc
  have hL : cellLen v i j = SVal.lenOf (v.findM (.at i (.atF j .nil))) := rfl
  rw [hL] at hk
  cases hx : v.findM (.at i (.atF j .nil)) with
  | none => rw [hx] at hk; exact absurd hk (Nat.not_lt_zero _)
  | some x =>
    rw [hx] at hk hc
    cases x with
    | array e sh hn =>
    have hl : k.1.toNat < e.toList.length := by rw [SVec.length_toList]; exact hk
    have hw : v.findM (.at i (.atF j (.at k .nil))) = some e.toList[k.1.toNat] := by
      refine hc.trans ?_
      show (SVal.array e sh hn).findM (.at k .nil) = _
      rw [SVal.findM_at_nil, List.getElem?_append_left hl, List.getElem?_eq_getElem hl]
    exact ⟨_, hw, (congrArg SVal.wordOf hw).symm⟩

theorem cellLen_lt (v : SVal Cube) (i j : PrimTy.uint.Denote) : cellLen v i j < 2 ^ 256 := by
  show SVal.lenOf (v.findM (.at i (.atF j .nil))) < _
  cases v.findM (.at i (.atF j .nil)) with
  | none => exact Nat.two_pow_pos _
  | some x => exact (SVal.view x : ArrView (.prim .uint)).hn
theorem len_lt (v : SVal Cube) : len v < 2 ^ 256 := by
  show SVal.lenOf (v.findM .nil) < _
  rw [SVal.findM_nil']
  exact (SVal.view v : ArrView Row).hn

/-! ## A cube root in storage -/

section Root

variable {r : Name} (hr : C.rootType r = some Cube)

/-- `r[i]`, `r[i][j]`, `r[i][j][k]`. -/
def rowRef (i : PrimTy.uint.Denote) : SRef C Row := ⟨r, hr, .at i .nil⟩
def cellRef (i j : PrimTy.uint.Denote) : SRef C Cell := ⟨r, hr, .at i (.atF j .nil)⟩
def wordRef (i j k : PrimTy.uint.Denote) : SRef C (.prim .uint) := ⟨r, hr, .at i (.atF j (.at k .nil))⟩

variable {st : Storage C}

theorem find_root : st.find (SRef.ofRoot r hr) = some (st.get hr) := by
  show (st.get hr).find .nil = _; rw [SVal.find_eq_findM, SVal.findM_nil']

theorem find_row {i : PrimTy.uint.Denote} (hi : i.1.toNat < len (st.get hr)) :
    ∃ x : SVal Row, st.find (rowRef hr i) = some x ∧
      (∀ j, x.obs.len (.atF j .nil) = cellLen (st.get hr) i j) ∧
      ∀ j k, x.obs.word (.atF j (.at k .nil)) = word (st.get hr) i j k := by
  obtain ⟨x, hx⟩ := row_some hi
  have key : ∀ {W : Ty} (p : Path Row W), (st.get hr).findM (.at i p) = x.findM p := fun p => by
    have := SVal.findM_append (st.get hr) (.at i .nil) p
    rw [hx, Path.append_at, Path.append_nil] at this; exact this
  exact ⟨x, (SVal.find_eq_findM _ _).trans hx, fun j => congrArg SVal.lenOf (key _).symm,
    fun j k => congrArg SVal.wordOf (key _).symm⟩

theorem find_cell {i j : PrimTy.uint.Denote} (hi : i.1.toNat < len (st.get hr)) (hj : j.1.toNat < 2) :
    ∃ x : SVal Cell, st.find (cellRef hr i j) = some x := by
  obtain ⟨x, hx⟩ := cell_some hi hj
  exact ⟨x, (SVal.find_eq_findM _ _).trans hx⟩

theorem find_word {i j k : PrimTy.uint.Denote} (hk : k.1.toNat < cellLen (st.get hr) i j) :
    ∃ x : SVal (.prim .uint), st.find (wordRef hr i j k) = some x ∧ x.view = word (st.get hr) i j k := by
  obtain ⟨x, hx, h⟩ := word_some hk
  exact ⟨x, (SVal.find_eq_findM _ _).trans hx, h⟩

theorem len_root : ∃ n, st.len (SRef.ofRoot r hr) = some n ∧ n.1.toNat = len (st.get hr) := by
  refine ⟨_, by unfold Storage.len; rw [find_root]; rfl, ?_⟩
  show SVal.lenOf (some (st.get hr)) = SVal.lenOf ((st.get hr).findM .nil)
  rw [SVal.findM_nil']

theorem uint_ext {a b : PrimTy.uint.Denote} (h : a.1.toNat = b.1.toNat) : a = b :=
  Subtype.ext (by
    rw [← Int.toNat_of_nonneg (uintNonneg a), ← Int.toNat_of_nonneg (uintNonneg b), h])

/-- `r.length`, known. -/
theorem read_len {n : PrimTy.uint.Denote} (h : len (st.get hr) = n.1.toNat) :
    st.len (SRef.ofRoot r hr) = some n := by
  obtain ⟨k, hk, e⟩ := len_root hr (st := st)
  rw [hk, uint_ext (e.trans h)]

/-- `r[i][j][k]`, known. -/
theorem read_word {i j k x : PrimTy.uint.Denote} (hk : k.1.toNat < cellLen (st.get hr) i j)
    (h : word (st.get hr) i j k = x) :
    ∃ w : SVal (.prim .uint), st.find (wordRef hr i j k) = some w ∧ w.view = x := by
  obtain ⟨w, hw, e⟩ := find_word hr hk
  exact ⟨w, hw, e.trans h⟩

theorem at_row {i : PrimTy.uint.Denote} (hi : i.1.toNat < len (st.get hr)) :
    st.atT (.arr .dyn) (SRef.ofRoot r hr) i = some (rowRef hr i) := by
  have hl : i.1.toNat < (SVal.view (st.get hr) : ArrView Row).n := by
    have : len (st.get hr) = SVal.lenOf (some (st.get hr)) := congrArg SVal.lenOf (SVal.findM_nil' _)
    rw [this] at hi; exact hi
  have hc : st.checkIndex (SRef.ofRoot r hr) (.arr .dyn) i = some () := by
    unfold Storage.checkIndex
    rw [find_root]; exact if_pos hl
  unfold Storage.atT
  rw [hc]
  show some ((SRef.ofRoot r hr).index (.arr .dyn) i) = _
  simp only [SRef.index, SRef.append, SRef.ofRoot, rowRef, Path.index, Path.append_nil]

theorem at_cell {i j : PrimTy.uint.Denote} (hi : i.1.toNat < len (st.get hr)) (hj : j.1.toNat < 2) :
    st.atT (.arr (.fixed (n := 2))) (rowRef hr i) j = some (cellRef hr i j) := by
  obtain ⟨x, hx, -⟩ := find_row hr hi
  have hc : st.checkIndex (rowRef hr i) (.arr (.fixed (n := 2))) j = some () := by
    unfold Storage.checkIndex
    rw [hx]; exact if_pos hj
  unfold Storage.atT
  rw [hc]
  show some ((rowRef hr i).index (.arr (.fixed (n := 2))) j) = _
  simp only [SRef.index, SRef.append, rowRef, cellRef, Path.index, Path.append_at,
    Path.append_nil]

theorem at_word {i j k : PrimTy.uint.Denote} (hk : k.1.toNat < cellLen (st.get hr) i j) :
    st.atT (.arr .dyn) (cellRef hr i j) k = some (wordRef hr i j k) := by
  have hc : st.checkIndex (cellRef hr i j) (.arr .dyn) k = some () := by
    unfold Storage.checkIndex
    have hk' : k.1.toNat < SVal.lenOf ((st.get hr).findM (.at i (.atF j .nil))) := hk
    have hf : st.find (cellRef hr i j) = (st.get hr).findM (.at i (.atF j .nil)) :=
      SVal.find_eq_findM _ _
    rw [hf]
    cases hx : (st.get hr).findM (.at i (.atF j .nil)) with
    | none => rw [hx] at hk'; exact absurd hk' (Nat.not_lt_zero _)
    | some x => rw [hx] at hk'; exact if_pos (c := k.1.toNat < (SVal.view x : ArrView (.prim .uint)).n) hk'
  unfold Storage.atT
  rw [hc]
  show some ((cellRef hr i j).index (.arr .dyn) k) = _
  simp only [SRef.index, SRef.append, cellRef, wordRef, Path.index, Path.append_at,
    Path.append_atF, Path.append_nil]

/-! ### Operations: each is a save below one root -/

/-- A value found can be replaced. -/
theorem save_of_find {U : Ty} {q : SRef C U} {w : SVal U} (h : st.find q = some w)
    (v : SVal U) : ∃ st', st.save q v = some st' := by
  obtain ⟨x, hx⟩ := SVal.saveM_of_findM (st.get q.hroot) q.path
    ((SVal.find_eq_findM _ _).symm.trans h) v
  exact ⟨_, by rw [Storage.save, SVal.save_eq_saveM, hx]; rfl⟩

theorem write_of_find {U : Ty} {q : SRef C U} {w : SVal U} (h : st.find q = some w)
    (v : SVal U) : ∃ st', st.write q v = some st' := by
  unfold Storage.write
  split
  · exact save_of_find h v
  · rw [h]; exact save_of_find h (w.overlay v)

theorem delete_of_find {U : Ty} {q : SRef C U} {w : SVal U} (h : st.find q = some w) :
    ∃ st', st.delete q = some st' := by
  unfold Storage.delete
  rw [h]; exact save_of_find h w.defaultOf

/-- The other roots after a save below `r`. -/
def Others (st st' : Storage C) (r : Name) : Prop :=
  ∀ {r' : Name} (hr' : C.rootType r' = some Cube), r' ≠ r → (st'.get hr').obs = (st.get hr').obs

theorem save_root {st' : Storage C} {U : Ty} {p : Path Cube U} {x : TVal U}
    (h : st'.obs = st.obs.save (.ref ⟨r, hr, p⟩) x) :
    (st'.get hr).obs = (st.get hr).obs.save p x ∧ Others st st' r := by
  have e : (SLoc.ref ⟨r, hr, p⟩ : SLoc C U) = ObsLoc.app (SLoc.ref (SRef.ofRoot r hr)) p := by
    show _ = SLoc.ref ⟨r, hr, Path.nil.append p⟩
    rw [Path.append_nil]
  refine ⟨?_, fun hr' hne => ?_⟩
  · rw [← Storage.obs_find_root, h, e, Obs.find_save_below, Storage.obs_find_root]
  · rw [← Storage.obs_find_root, h, Obs.find_save_frame, Storage.obs_find_root]
    intro V q
    exact SRef.strip?_root_ne _ _ (Ne.symm hne)

theorem find_ref {U : Ty} (p : Path Cube U) :
    st.obs.find (.ref ⟨r, hr, p⟩) = (st.get hr).obs.find p := by
  have e : (SLoc.ref ⟨r, hr, p⟩ : SLoc C U) = ObsLoc.app (SLoc.ref (SRef.ofRoot r hr)) p := by
    show _ = SLoc.ref ⟨r, hr, Path.nil.append p⟩
    rw [Path.append_nil]
  rw [e, ← Obs.find_find, Storage.obs_find_root]

/-- `r[i][j][k] = x`. -/
theorem write_word {i j k : PrimTy.uint.Denote} (hk : k.1.toNat < cellLen (st.get hr) i j)
    (x : PrimTy.uint.Denote) :
    ∃ st', st.write (wordRef hr i j k) (.prim x) = some st' ∧ Others st st' r ∧
      len (st'.get hr) = len (st.get hr) ∧
      (∀ a b, cellLen (st'.get hr) a b = cellLen (st.get hr) a b) ∧
      word (st'.get hr) i j k = x ∧
      ∀ a b c, ¬ (i = a ∧ j = b ∧ k = c) → word (st'.get hr) a b c = word (st.get hr) a b c := by
  obtain ⟨w, hw, -⟩ := find_word hr hk
  obtain ⟨st', h⟩ := write_of_find hw (.prim x)
  have := save_root hr (Storage.obs_write h)
  exact ⟨st', h, this.2, word_save this.1⟩

/-- `delete r`. -/
theorem delete_root :
    ∃ st', st.delete (SRef.ofRoot r hr) = some st' ∧ Others st st' r ∧ len (st'.get hr) = 0 := by
  obtain ⟨st', h⟩ := delete_of_find (find_root hr (st := st))
  have := save_root hr (Storage.obs_delete h)
  refine ⟨st', h, this.2, ?_⟩
  show (st'.get hr).obs.len _ = _
  rw [this.1]; rfl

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
  rw [this.1, find_ref]
  have : (st.get hr).obs.find .nil = (st.get hr).obs := by
    rw [SVal.obs_find, SVal.findM_nil']; rfl
  rw [this]; rfl

theorem find_nil_obs (v : SVal Cube) : v.obs.find .nil = v.obs := by
  rw [SVal.obs_find, SVal.findM_nil']; rfl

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
      (∀ b, b.1.toNat < 2 →
        cellLen (st'.get hr) (uintOfNat (len (st.get hr))) b = x.obs.len (.atF b .nil)) ∧
      ∀ b c, b.1.toNat < 2 → c.1.toNat < x.obs.len (.atF b .nil) →
        word (st'.get hr) (uintOfNat (len (st.get hr))) b c = x.obs.word (.atF b (.at c .nil)) := by
  have := save_root hr (Storage.obs_push h)
  rw [find_ref, find_nil_obs] at this
  have hp := row_push (len_lt (st.get hr)) (v' := st'.get hr) (x := x.strip.obs) (by rw [this.1]; rfl)
  refine ⟨this.2, hp.1, fun b _ => (hp.2.2.2.1 b).trans ?_, fun b c _ hc => (hp.2.2.2.2 b c).trans ?_⟩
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
  rw [this.1, find_ref,
    extendA_prim]

/-- `r[i][j].push(x)`: only that the array of rows keeps its length is asked for. -/
theorem push_cell_val {st' : Storage C} {i j : PrimTy.uint.Denote} {x : SVal (.prim .uint)}
    (h : st.push (cellRef hr i j) (fun _ => some x) = some st') :
    len (st'.get hr) = len (st.get hr) := by
  have := save_root hr (Storage.obs_push h)
  refine (cell_push (cellLen_lt _ _ _) (x := x.obs) (i := i) (j := j) ?_).1
  rw [this.1, find_ref]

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
