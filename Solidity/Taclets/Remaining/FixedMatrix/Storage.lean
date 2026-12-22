import Solidity.Taclets.Remaining.FixedMatrix.Memory
import Solidity.Theory.Typed.Leaves

/-! # A matrix in storage

`StorageMatrix st r a n cell`: at `r` the storage `st` holds an array (fixed or dynamic, `a`)
with at least `n` live rows `p[k]`, element `j` of row `i` being `cell i j`. -/

namespace Solidity.FixedMatrix

variable {C : Contract} {p : PrimTy} {R : RefTy} {n k : Nat}

/-- The reference `r[i][j]`. -/
abbrev cellRef (r : SRef C (.ref R)) (a : ArrTy R (.ref (Row p k))) (i j : PrimTy.uint.Denote) :
    SRef C (.prim p) :=
  (r.index (.arr a) i).index (.arr .fixed) j

structure StorageMatrix (st : Storage C) (r : SRef C (.ref R)) (a : ArrTy R (.ref (Row p k)))
    (n : Nat) (cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote) : Prop where
  live : ∀ i, i.1.toNat < n → st.checkIndex r (.arr a) i = some ()
  cells : ∀ i j, i.1.toNat < n → j.1.toNat < k → st.find (cellRef r a i j) = some (.prim (cell i j))

/-- A save returns where the storage reads. -/
theorem save_of_find {st : Storage C} {U : Ty} {r : SRef C U} {y : SVal U}
    (h : st.find r = some y) (v : SVal U) : ∃ st', st.save r v = some st' := by
  rw [Storage.find, SVal.find_eq_findM] at h
  obtain ⟨x, hx⟩ := SVal.saveM_of_findM _ _ h v
  exact ⟨_, by simp only [Storage.save, SVal.save_eq_saveM, hx, Option.bind_eq_bind,
    Option.bind_some]; rfl⟩

theorem cellRef_fixed (r : SRef C (.ref (MatTy p n k))) (i j : PrimTy.uint.Denote) :
    cellRef r .fixed i j = r.append (.atF i (.atF j .nil)) := by
  simp only [cellRef, SRef.index, SRef.append, Path.index, Path.append_assoc, Path.append_atF,
    Path.append_nil]

theorem cellRef_dyn (r : SRef C (.ref (.array (.ref (Row p k))))) (i j : PrimTy.uint.Denote) :
    cellRef r .dyn i j = r.append (.at i (.atF j .nil)) := by
  simp only [cellRef, SRef.index, SRef.append, Path.index, Path.append_assoc, Path.append_at,
    Path.append_nil]

theorem diverges_prefix (l a b : List Semantics.Selector) (h : Theory.diverges a b = true) :
    Theory.diverges (l ++ a) (l ++ b) = true := by
  induction l with
  | nil => exact h
  | cons x l ih => simp only [List.cons_append, Theory.diverges, if_true, ih]

theorem labels_index (r : SRef C (.ref R)) {E : Ty} (a : ArrTy R E) (i : PrimTy.uint.Denote) :
    (r.index (.arr a) i).labels = r.labels ++ [.idx i] := by
  rw [CloseS.index_append, CloseS.labels_append]
  cases a <;> simp only [Path.index, Path.labels_at, Path.labels_atF, Path.labels_nil]

namespace StorageMatrix

variable {st : Storage C} {r : SRef C (.ref R)} {a : ArrTy R (.ref (Row p k))}
  {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote}

theorem at1 (h : StorageMatrix st r a n cell) {i : PrimTy.uint.Denote} (hi : i.1.toNat < n) :
    st.atT (.arr a) r i = some (r.index (.arr a) i) := by
  rw [CloseS.atT_bind, h.live i hi]; rfl

theorem row_some (h : StorageMatrix st r a n cell) {i j : PrimTy.uint.Denote}
    (hi : i.1.toNat < n) (hj : j.1.toNat < k) : ∃ x, st.find (r.index (.arr a) i) = some x := by
  have hc := h.cells i j hi hj
  rw [show cellRef r a i j = (r.index (.arr a) i).append (Path.index (.arr .fixed) j) from rfl,
    Storage.find_append] at hc
  cases hx : st.find (r.index (.arr a) i) with
  | some x => exact ⟨x, rfl⟩
  | none => rw [hx] at hc; cases hc

/-- The matrix itself, read whole. -/
theorem root_some (h : StorageMatrix st r a n cell) (hn : 0 < n) (hk : 0 < k) :
    ∃ x, st.find r = some x := by
  obtain ⟨y, hy⟩ := h.row_some (i := PrimTy.dflt .uint) (j := PrimTy.dflt .uint) hn hk
  rw [CloseS.index_append, Storage.find_append] at hy
  cases hx : st.find r with
  | some x => exact ⟨x, rfl⟩
  | none => rw [hx] at hy; cases hy

theorem at2 (h : StorageMatrix st r a n cell) {i j : PrimTy.uint.Denote} (hi : i.1.toNat < n)
    (hj : j.1.toNat < k) :
    st.atT (.arr .fixed) (r.index (.arr a) i) j = some (cellRef r a i j) := by
  obtain ⟨x, hx⟩ := h.row_some hi hj
  rw [CloseS.atT_bind, Storage.checkIndex, hx]
  show ((if j.1.toNat < k then some () else none).bind fun _ => _) = _
  rw [if_pos hj]; rfl

/-- `r[i][j] = v`. -/
theorem write (h : StorageMatrix st r a n cell) {i j : PrimTy.uint.Denote} (hi : i.1.toNat < n)
    (hj : j.1.toNat < k) (v : p.Denote) :
    ∃ st', st.write (cellRef r a i j) (.prim v) = some st' ∧
      StorageMatrix st' r a n (fun i' j' => if i' = i ∧ j' = j then v else cell i' j') := by
  obtain ⟨st', hs⟩ := save_of_find (h.cells i j hi hj) (.prim v)
  refine ⟨st', hs, fun i' hi' => ?_, fun i' j' hi' hj' => ?_⟩
  · rw [Storage.checkIndex_save_frame _ _ ?_ hs, h.live i' hi']
    simp only [cellRef, labels_index, List.append_assoc]
    refine diverges_prefix _ _ _ ?_
    simp only [List.cons_append, Theory.diverges, Theory.lengthSeg, reduceCtorEq, if_false]
  · split
    · rename_i e
      rw [e.1, e.2]; exact Storage.find_save_same hs
    · rename_i e
      rw [Storage.find_save_frame ?_ hs, h.cells i' j' hi' hj']
      simp only [cellRef, labels_index, List.append_assoc]
      refine diverges_prefix _ _ _ ?_
      by_cases e1 : i' = i
      · have e2 : ¬ j = j' := fun e2 => e ⟨e1, e2.symm⟩
        subst e1
        simp only [List.cons_append, List.nil_append, Theory.diverges, if_true,
          Semantics.Selector.idx.injEq, CloseS.uint_eq_iff] at e2 ⊢
        simp only [e2, if_false]
      · have e2 : ¬ i = i' := fun e2 => e1 e2.symm
        simp only [List.cons_append, List.nil_append, Theory.diverges,
          Semantics.Selector.idx.injEq, CloseS.uint_eq_iff] at e2 ⊢
        simp only [e2, if_false]

end StorageMatrix

/-! ## Fixed matrices -/

/-- A typed fixed matrix has every element. -/
theorem holds_of_value (w : SVal (.ref (MatTy p n k))) : ∃ cell, Holds w cell := by
  refine ⟨fun i j => ((w.findM (.atF i (.atF j .nil))).map fun v => (v.view : p.Denote)).getD
    (PrimTy.dflt p), fun i j hi hj => ?_⟩
  obtain ⟨x, -, hx, -⟩ := SVal.findM_overlay_direct w w (.atF i (.atF j .nil)) rfl (by
    simp only [Path.out, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
    exact ⟨hi, hj, trivial⟩)
  dsimp only
  rw [hx]
  cases x; rfl

theorem storageMatrix_fixed {st : Storage C} {r : SRef C (.ref (MatTy p n k))}
    {w : SVal (.ref (MatTy p n k))} (hw : st.find r = some w)
    {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote} (h : Holds w cell) :
    StorageMatrix st r .fixed n cell := by
  refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
  · rw [Storage.checkIndex, hw]
    show (if i.1.toNat < n then some () else none) = _
    rw [if_pos hi]
  · rw [cellRef_fixed, Storage.find_append, hw, Option.bind_some, SVal.find_eq_findM]
    exact h i j hi hj

/-- A storage matrix read whole. -/
theorem StorageMatrix.value {st : Storage C} {r : SRef C (.ref (MatTy p n k))}
    {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote}
    (h : StorageMatrix st r .fixed n cell) {w : SVal (.ref (MatTy p n k))}
    (hw : st.find r = some w) : Holds w cell := fun i j hi hj => by
  have hc := h.cells i j hi hj
  rw [cellRef_fixed, Storage.find_append, hw, Option.bind_some, SVal.find_eq_findM] at hc
  exact hc

/-- A storage matrix with an element, read whole. -/
theorem StorageMatrix.whole {st : Storage C} {r : SRef C (.ref (MatTy p n k))}
    {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote}
    (h : StorageMatrix st r .fixed n cell) (hn : 0 < n) (hk : 0 < k) :
    ∃ w, st.find r = some w ∧ Holds w cell :=
  let ⟨w, hw⟩ := h.root_some hn hk
  ⟨w, hw, h.value hw⟩

/-- `delete r`: still a matrix. -/
theorem delete_matrix (st : Storage C) (r : SRef C (.ref (MatTy p n k)))
    (ht : r.path.total = true) :
    ∃ st' cell, st.delete r = some st' ∧ StorageMatrix st' r .fixed n cell := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total st r ht)
  obtain ⟨st', hs⟩ := save_of_find hw w.defaultOf
  obtain ⟨cell, hc⟩ := holds_of_value w.defaultOf
  exact ⟨st', cell, by simp only [Storage.delete, hw, Option.bind_eq_bind, Option.bind_some, hs],
    storageMatrix_fixed (Storage.find_save_same hs) hc⟩

/-- `r = w`: the elements are the copied matrix's. -/
theorem write_matrix {st : Storage C} {r : SRef C (.ref (MatTy p n k))}
    {x w : SVal (.ref (MatTy p n k))} (hx : st.find r = some x)
    {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote} (h : Holds w cell) :
    ∃ st', st.write r w = some st' ∧ StorageMatrix st' r .fixed n cell := by
  obtain ⟨st', hs⟩ := save_of_find hx (x.overlay w)
  refine ⟨st', by
    show ((st.find r).bind fun c => st.save r (c.overlay w)) = _
    rw [hx, Option.bind_some, hs], storageMatrix_fixed (Storage.find_save_same hs) ?_⟩
  intro i j hi hj
  obtain ⟨y, z, -, hz, hyz⟩ := SVal.findM_overlay_direct x w (.atF i (.atF j .nil)) rfl (by
    simp only [Path.out, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
    exact ⟨hi, hj, trivial⟩)
  rw [h i j hi hj] at hz
  cases hz
  rw [hyz, SVal.overlay_prim]

/-! ## Dynamic arrays of fixed rows -/

theorem row_strip (v : SVal (.ref (Row p k))) (j : PrimTy.uint.Denote) :
    v.strip.findM (.atF j .nil) = v.findM (.atF j .nil) := by
  cases v with
  | fixed e =>
    rw [SVal.strip_fixed, SVal.findM_atF', SVal.findM_atF', SVec.toList_strip, List.getElem?_map]
    cases e.toList[j.1.toNat]? with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.bind_some, SVal.findM_nil']
      cases x; rw [SVal.strip_prim]

theorem storageMatrix_dyn {st : Storage C} {r : SRef C (.ref (.array (.ref (Row p k))))}
    {m : Nat} {e : SVec (.ref (Row p k)) m} {sh : SList (.ref (Row p k))} {hm : m < 2 ^ 256}
    (hw : st.find r = some (.array e sh hm))
    {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote}
    (h : ∀ i j : PrimTy.uint.Denote, i.1.toNat < m → j.1.toNat < k → ∃ v, e.toList[i.1.toNat]? = some v ∧
      v.findM (.atF j .nil) = some (.prim (cell i j))) :
    StorageMatrix st r .dyn m cell := by
  refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
  · rw [Storage.checkIndex, hw]
    show (if i.1.toNat < m then some () else none) = _
    rw [if_pos hi]
  · obtain ⟨v, hv, hc⟩ := h i j hi hj
    rw [cellRef_dyn, Storage.find_append, hw, Option.bind_some, SVal.find_eq_findM, SVal.findM_at',
      List.getElem?_append_left (List.getElem?_eq_some_iff.1 hv).1, hv]
    exact hc

/-- `delete r` empties a dynamic array. -/
theorem delete_array {E : Ty} (st : Storage C) (r : SRef C (.ref (.array E)))
    (ht : r.path.total = true) :
    ∃ st' sh, st.delete r = some st' ∧
      st'.find r = some (.array .nil sh SVal.zero_lt_bound) := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total st r ht)
  obtain ⟨st', hs⟩ := save_of_find hw w.defaultOf
  cases w with
  | array e sh hn =>
    have hf := Storage.find_save_same hs
    rw [SVal.defaultOf_array] at hf
    exact ⟨st', _, by simp only [Storage.delete, hw, Option.bind_eq_bind, Option.bind_some, hs],
      hf⟩

/-- `r.push()` on an empty array of rows: one live row. -/
theorem push_matrix {st : Storage C} {r : SRef C (.ref (.array (.ref (Row p k))))}
    {sh : SList (.ref (Row p k))} (hw : st.find r = some (.array .nil sh SVal.zero_lt_bound)) :
    ∃ st' i cell x, st.pushPlace r = some (st', i) ∧ st.push r some = some st' ∧
      st'.find r = some x ∧ StorageMatrix st' r .dyn 1 cell := by
  obtain ⟨st', hs⟩ := save_of_find hw
    (.array (SVec.ofList ((SVec.nil (E := .ref (Row p k))).toList ++
      [(pushSlot (.ref (Row p k)) sh.toList).1])) (.ofList (pushSlot _ sh.toList).2)
      (SVec.snoc_lt_bound SVec.nil (pushSlot (.ref (Row p k)) sh.toList).1 (by decide)))
  have hp : st.pushPlace r = some (st', lenU 0 SVal.zero_lt_bound) := by
    simp only [Storage.pushPlace, hw, Option.bind_eq_bind, Option.bind_some, SVal.view_array]
    rw [dif_pos (by decide), hs]; rfl
  refine ⟨st', _, fun _ j => (((pushSlot (.ref (Row p k)) sh.toList).1.findM (.atF j .nil)).map
    fun v => (v.view : p.Denote)).getD (PrimTy.dflt p), _, hp, Storage.push_of_pushPlace hp,
    Storage.find_save_same hs, ?_⟩
  have h1 : ((SVec.nil (E := .ref (Row p k))).toList ++
      [(pushSlot (.ref (Row p k)) sh.toList).1]).length = 1 := by rw [SVec.toList_nil]; rfl
  have hf := Storage.find_save_same hs
  rw [← h1]
  refine storageMatrix_dyn hf fun i j hi hj => ?_
  generalize pushSlot (.ref (Row p k)) sh.toList = q
  have hi0 : i.1.toNat = 0 := by
    rw [h1] at hi; omega
  refine ⟨q.1, by rw [SVec.toList_ofList, hi0, SVec.toList_nil]; rfl, ?_⟩
  obtain ⟨x, -, hx, -⟩ := SVal.findM_overlay_direct q.1 q.1 (.atF j .nil) rfl (by
    simp only [Path.out, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
    exact ⟨hj, trivial⟩)
  rw [hx]; cases x; rfl

theorem len_dyn {st : Storage C} {E : Ty} {r : SRef C (.ref (.array E))} {m : Nat}
    {e : SVec E m} {sh : SList E} {hm : m < 2 ^ 256} (hw : st.find r = some (.array e sh hm)) :
    st.len r = some (lenU m hm) := by
  simp only [Storage.len, hw, Option.bind_eq_bind, Option.bind_some, SVal.view_array]

/-- `r = w` into a dynamic array: `n` live rows, the copied matrix's. -/
theorem write_fixedCopy {st : Storage C} {r : SRef C (.ref (.array (.ref (Row p k))))}
    {x : SVal (.ref (.array (.ref (Row p k))))} (hx : st.find r = some x)
    (c : FixedCopy (.ref (Row p k)) n (.array (.ref (Row p k)))) {w : SVal (.ref (MatTy p n k))}
    {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote} (h : Holds w cell) :
    ∃ st' h, st.write r (c.apply w) = some st' ∧ StorageMatrix st' r .dyn n cell ∧
      st'.len r = some (lenU n h) := by
  obtain ⟨st', hs⟩ := save_of_find hx (x.overlay (c.apply w))
  have hn : n < 2 ^ 256 := by cases c; assumption
  refine ⟨st', hn, by
    show ((st.find r).bind fun y => st.save r (y.overlay (c.apply w))) = _
    rw [hx, Option.bind_some, hs], ?_⟩
  have hf := Storage.find_save_same hs
  cases c with
  | dynamic _ =>
    cases w with
    | fixed vs =>
      cases x with
      | array e sh hm =>
        rw [show (FixedCopy.dynamic hn).apply (SVal.fixed vs) = SVal.array vs.strip .nil hn from rfl,
          SVal.overlay_array] at hf
        refine ⟨storageMatrix_dyn hf fun i j hi hj => ?_, len_dyn hf⟩
        have hc := h i j hi hj
        rw [SVal.findM_atF'] at hc
        cases hv : vs.toList[i.1.toNat]? with
        | none => rw [hv] at hc; cases hc
        | some v =>
          rw [hv, Option.bind_some] at hc
          rw [SVec.getElem?_overlayOn, SVec.toList_strip, List.getElem?_map, hv]
          cases (e.toList ++ sh.toList)[i.1.toNat]? with
          | none =>
            exact ⟨_, rfl, by rw [row_strip, row_strip, hc]⟩
          | some o =>
            refine ⟨_, rfl, ?_⟩
            obtain ⟨y, z, -, hz, hyz⟩ := SVal.findM_overlay_direct o v.strip (.atF j .nil) rfl (by
              simp only [Path.out, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
              exact ⟨hj, trivial⟩)
            rw [row_strip, hc] at hz
            cases hz
            rw [hyz, SVal.overlay_prim]

end Solidity.FixedMatrix
