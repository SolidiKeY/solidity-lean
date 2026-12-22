import Solidity.Taclets.Remaining.FixedMatrix.Storage

/-! # Dynamic arrays of fixed rows

The storage matrix `T[k][]`: emptied, pushed to, and overwritten by a copied fixed matrix. -/

namespace Solidity.FixedMatrix

variable {C : Contract} {p : PrimTy} {R : RefTy} {n k : Nat}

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
