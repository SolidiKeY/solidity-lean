import Solidity.Theory.Typed.Leaves
import Solidity.Taclets.Remaining.DynamicCube.Memory

/-! Storage at a dynamic-cube root (`uint[][2][]`): what each operation the four functions
make leaves of its length, its cells' lengths and its words.  Here the places, a word
assigned and `delete`. -/

namespace Solidity.DynamicCube

open Semantics

variable {C : Contract}

/-! ## Observations of a cube -/

/-- A word of a cube saved: it is the one saved, and the lengths and every other word keep. -/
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

/-! ## A cube's values -/

theorem row_some {v : SVal Cube} {i : PrimTy.uint.Denote} (hi : i.1.toNat < len v) :
    ∃ x : SVal Row, v.findM (.at i .nil) = some x := by
  cases v with
  | array e sh hn =>
  have hl : i.1.toNat < e.toList.length := by rw [SVec.length_toList]; exact hi
  exact ⟨_, by rw [SVal.findM_at_nil, List.getElem?_append_left hl, List.getElem?_eq_getElem hl]⟩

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
    rw [← Int.toNat_of_nonneg (PrimTy.uint_nonneg a), ← Int.toNat_of_nonneg (PrimTy.uint_nonneg b), h])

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

/-- Every other cube root shows in `st'` what it showed in `st`. -/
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

end Root

end Solidity.DynamicCube
