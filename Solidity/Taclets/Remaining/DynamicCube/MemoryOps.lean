import Solidity.Taclets.Remaining.DynamicCube.Memory

/-! The memory writes and the new arrays of the dynamic-cube functions, as what
the reads of a row, a cell and a word are after them. -/

namespace Solidity.DynamicCube

open Semantics

namespace Mem

/-- What is read at an index is read in an object of the array's type. -/
theorem is_of_rd {M : Mem} {R : RefTy} {E : Ty} {id : Nat} {a : ArrTy R E}
    {i : PrimTy.uint.Denote} {v : MvT E} (h : M.rd (.index id a i) = some v) : M.Is id R := by
  cases hr : HRef.ofId? M.H R id with
  | some r => exact is_of_ofId? hr
  | none =>
    have : M.rd (.index id a i) = none := by
      show (((HRef.ofId? M.H R id).map _).bind _).map _ = _
      rw [hr]; rfl
    rw [this] at h; cases h

section Copy
variable (M : Mem) {R : RefTy} (v : SVal (.ref R)) (hR : (Ty.ref R).mapFree = true)

theorem cpId_ge : M.H.length ≤ M.cpId v hR := SVal.copyStToM_id_ge M.hp v hR

theorem cp_is {id : Nat} {S : RefTy} (h : M.Is id S) : (M.cp v hR).Is id S := by
  obtain ⟨t, ht⟩ := (v.copyStToM M.hp hR).ext
  show (v.copyStToM M.hp hR).H'[id]? = some S
  rw [← ht, List.getElem?_append_left h.lt]; exact h

end Copy

/-! ## The writes and copies the four functions make

Reads of an object at a type it does not have are `none` before and after, so a write to a
word leaves every row and cell read, and so on; only a write at the same type asks whether
the object and the index differ. -/

theorem rd_none {M : Mem} {R : RefTy} {E : Ty} {id : Nat} (a : ArrTy R E) (i : PrimTy.uint.Denote)
    (h : ¬ M.Is id R) : M.rd (.index id a i) = none := by
  cases e : M.rd (.index id a i) with
  | none => rfl
  | some _ => exact absurd (is_of_rd e) h

/-- An array element at another type is not written. -/
theorem rd_frame_ty {M M' : Mem} {R S : RefTy} {E F : Ty} {x y : Nat} {a : ArrTy R E} {b : ArrTy S F}
    {i k : PrimTy.uint.Denote} (hx : M.Is x R) (hRS : R ≠ S)
    (hf : (MAddrT.index x a i).Apart (.index y b k) → M'.rd (.index y b k) = M.rd (.index y b k))
    (hi : ∀ id R, M'.Is id R ↔ M.Is id R) : M'.rd (.index y b k) = M.rd (.index y b k) := by
  by_cases e : x = y
  · subst e
    have h : ¬ M.Is x S := fun h => hRS (Option.some.inj (hx.symm.trans h))
    rw [rd_none b k h, rd_none b k (fun h' => h ((hi _ _).1 h'))]
  · exact hf (.inl e)

theorem wr_word {M : Mem} {c : Nat} {k old : PrimTy.uint.Denote} (x : PrimTy.uint.Denote)
    (h : M.rdWord c k = some old) :
    ∃ M', M.wr (.index c (ArrTy.dyn (E := .prim .uint)) k) x = some M' ∧ M'.rdWord c k = some x ∧
      (∀ m i, M'.rdRow m i = M.rdRow m i) ∧ (∀ r j, M'.rdCell r j = M.rdCell r j) ∧
      (∀ c' k', ¬ (c = c' ∧ k = k') → M'.rdWord c' k' = M.rdWord c' k') ∧
      (∀ E id, M'.ln E id = M.ln E id) ∧ ∀ id R, M'.Is id R ↔ M.Is id R := by
  obtain ⟨M', hw, hr, hf, hl, hi⟩ := M.write_word _ x h
  refine ⟨M', hw, hr, fun m i => rd_frame_ty (is_of_rd h) (by decide) (hf _) hi,
    fun r j => rd_frame_ty (is_of_rd h) (by decide) (hf _) hi, fun c' k' hne => hf _ ?_, hl, hi⟩
  by_cases e : c = c'
  · exact .inr fun e' => hne ⟨e, e'⟩
  · exact .inl e

theorem wr_cell {M : Mem} {r c old : Nat} {j : PrimTy.uint.Denote} (h : M.rdCell r j = some old)
    (hc : M.Is c (.array (.prim .uint))) :
    ∃ M', M.wr (.index r (ArrTy.fixed (E := Cell) (n := 2)) j) c = some M' ∧ M'.rdCell r j = some c ∧
      (∀ m i, M'.rdRow m i = M.rdRow m i) ∧ (∀ c' k, M'.rdWord c' k = M.rdWord c' k) ∧
      (∀ r' j', ¬ (r = r' ∧ j = j') → M'.rdCell r' j' = M.rdCell r' j') ∧
      (∀ E id, M'.ln E id = M.ln E id) ∧ ∀ id R, M'.Is id R ↔ M.Is id R := by
  obtain ⟨M', hw, hr, hf, hl, hi⟩ := M.write_ref _ c h hc
  refine ⟨M', hw, hr, fun m i => rd_frame_ty (is_of_rd h) (by decide) (hf _) hi,
    fun r j => rd_frame_ty (is_of_rd h) (by decide) (hf _) hi, fun c' k' hne => hf _ ?_, hl, hi⟩
  by_cases e : r = c'
  · exact .inr fun e' => hne ⟨e, e'⟩
  · exact .inl e

theorem wr_row {M : Mem} {m r old : Nat} {i : PrimTy.uint.Denote} (h : M.rdRow m i = some old)
    (hc : M.Is r (.fixed Cell 2)) :
    ∃ M', M.wr (.index m (ArrTy.dyn (E := Row)) i) r = some M' ∧ M'.rdRow m i = some r ∧
      (∀ r j, M'.rdCell r j = M.rdCell r j) ∧ (∀ c' k, M'.rdWord c' k = M.rdWord c' k) ∧
      (∀ m' i', ¬ (m = m' ∧ i = i') → M'.rdRow m' i' = M.rdRow m' i') ∧
      (∀ E id, M'.ln E id = M.ln E id) ∧ ∀ id R, M'.Is id R ↔ M.Is id R := by
  obtain ⟨M', hw, hr, hf, hl, hi⟩ := M.write_ref _ r h hc
  refine ⟨M', hw, hr, fun m i => rd_frame_ty (is_of_rd h) (by decide) (hf _) hi,
    fun r j => rd_frame_ty (is_of_rd h) (by decide) (hf _) hi, fun c' k' hne => hf _ ?_, hl, hi⟩
  by_cases e : m = c'
  · exact .inr fun e' => hne ⟨e, e'⟩
  · exact .inl e

/-- A copy keeps what was read before it. -/
theorem cp_keep (M : Mem) {S : RefTy} (v : SVal (.ref S)) (hS : (Ty.ref S).mapFree = true)
    {R : RefTy} {E : Ty} {id : Nat} {a : ArrTy R E} {i : PrimTy.uint.Denote} {x : MvT E}
    (h : M.rd (.index id a i) = some x) : (M.cp v hS).rd (.index id a i) = some x :=
  (M.cp_rd v hS (.index id a i) (is_of_rd h).lt).trans h

theorem cp_keep_ln (M : Mem) {S : RefTy} (v : SVal (.ref S)) (hS : (Ty.ref S).mapFree = true)
    {E : Ty} {id : Nat} {n : PrimTy.uint.Denote} (h : M.ln E id = some n) :
    (M.cp v hS).ln E id = some n :=
  (M.cp_ln v hS (is_of_ln h)).trans h

/-- `new uint[][2][](n)`: `n` rows of two cells, the rows different objects. -/
theorem new_cube (M : Mem) (n : PrimTy.uint.Denote) (h : (RefTy.array Row).newArrOk = true)
    (hR : Cube.mapFree = true) :
    let M' := M.cp (newArrT (.array Row) n h) hR
    let m := M.cpId (newArrT (.array Row) n h) hR
    M'.ln Row m = some n ∧
      (∀ i, i.1.toNat < n.1.toNat → ∃ r, M'.rdRow m i = some r ∧
        ∀ j, j.1.toNat < 2 → ∃ c, M'.rdCell r j = some c ∧ ∃ l, M'.lnCell c = some l) ∧
      ∀ i i' r r', i.1.toNat < i'.1.toNat → M'.rdRow m i = some r → M'.rdRow m i' = some r' → r ≠ r' := by
  intro M' m
  have hs := M.cp_shows (newArrT (.array Row) n h) hR
  have hl : len (newArrT (.array Row) n h) = n.1.toNat := by
    refine (congrArg SVal.lenOf (SVal.findM_nil' (newArrT (.array Row) n h))).trans ?_
    exact List.length_replicate ..
  refine ⟨?_, fun i hi => ?_, fun i i' r r' hi h₁ h₂ => M.cp_rows_ne _ hR hi h₁ h₂⟩
  · refine (ln_ref (M := M') ((newArrT (.array Row) n h).copyStToM M.hp hR).val).trans (congrArg some ?_)
    exact lenU_eq _ _ (by
      rw [show M'.hp.len _ _ = _ from newArrT_copy_len M.hp Row n h hR]
      exact Int.toNat_of_nonneg (PrimTy.uint_nonneg n))
  · obtain ⟨r, hr⟩ := hs.row i (hl ▸ hi)
    exact ⟨r, hr, fun j hj => let ⟨c, l, hc, hln, _⟩ := hs.cell i r hr j hj; ⟨c, hc, l, hln⟩⟩

/-- `new uint[](n)`: `n` zero words, in an object that is new. -/
theorem new_cell (M : Mem) (n : PrimTy.uint.Denote) (h : (RefTy.array (.prim .uint)).newArrOk = true)
    (hR : Cell.mapFree = true) :
    let M' := M.cp (newArrT (.array (.prim .uint)) n h) hR
    let c := M.cpId (newArrT (.array (.prim .uint)) n h) hR
    M'.Is c (.array (.prim .uint)) ∧ M'.lnCell c = some n ∧
      ∀ k, k.1.toNat < n.1.toNat → M'.rdWord c k = some (PrimTy.dflt .uint) := by
  intro M' c
  refine ⟨M.cpId_is _ hR, ?_, fun k hk => ?_⟩
  · refine (ln_ref (M := M') ((newArrT (.array (.prim .uint)) n h).copyStToM M.hp hR).val).trans
      (congrArg some ?_)
    exact lenU_eq _ _ (by
      rw [show M'.hp.len _ _ = _ from newArrT_copy_len M.hp (.prim .uint) n h hR]
      exact Int.toNat_of_nonneg (PrimTy.uint_nonneg n))
  · refine (rd_index (M := M') ((newArrT (.array (.prim .uint)) n h).copyStToM M.hp hR).val .dyn k).trans ?_
    have := newArrT_copy_prim_index M.hp .uint n k h
    rw [if_pos hk] at this
    exact congrArg _ this

/-- An object read was there before a copy, so it is not the copy. -/
theorem cpId_ne (M : Mem) {S : RefTy} (v : SVal (.ref S)) (hS : (Ty.ref S).mapFree = true)
    {id : Nat} {R : RefTy} (h : M.Is id R) : id ≠ M.cpId v hS :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h.lt (M.cpId_ge v hS))

end Mem

end Solidity.DynamicCube
