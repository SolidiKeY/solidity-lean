import Solidity.Taclets.Remaining.DynamicCube.Memory

/-! Copies of a dynamic cube (`uint[][2][]`) at work, with the lemmas of
`Solidity/Taclets/Remaining/DynamicCube/`. -/

namespace Solidity.Examples.DynamicCube

open Solidity.DynamicCube

/-! ## Memory

`uint[][2][] memory m = v;`, for any cube `v` and any memory before it. -/

/-- `m[i][j][k]` is `v[i][j][k]`, and `m[i][j].length` is `v[i][j].length`. -/
theorem copy_reads (M : Mem) (v : SVal Cube) (hR : Cube.mapFree = true)
    {i j k : PrimTy.uint.Denote} (hi : i.1.toNat < len v) (hj : j.1.toNat < 2)
    (hk : k.1.toNat < cellLen v i j) :
    ∃ r c l, (M.cp v hR).rdRow (M.cpId v hR) i = some r ∧ (M.cp v hR).rdCell r j = some c ∧
      (M.cp v hR).lnCell c = some l ∧ l.1.toNat = cellLen v i j ∧
      (M.cp v hR).rdWord c k = some (word v i j k) := by
  have h := M.cp_shows v hR
  obtain ⟨r, hr⟩ := h.row i hi
  obtain ⟨c, l, hc, hl, e⟩ := h.cell i r hr j hj
  exact ⟨r, c, l, hr, hc, hl, e, h.word i r j c hr hc k hk⟩

/-- `c[k] = x` after the copy, `c` a cell of `m` or any other `uint[]`: read back, and no word of an array `a` that was in
memory before the copy changes, nor its length. -/
theorem copy_then_write_word (M : Mem) (v : SVal Cube) (hR : Cube.mapFree = true)
    {c : Nat} {k old : PrimTy.uint.Denote} (x : PrimTy.uint.Denote)
    (hw : (M.cp v hR).rdWord c k = some old) {a : Nat} (ha : M.Is a (.array (.prim .uint)))
    (hac : a ≠ c) :
    ∃ M', (M.cp v hR).wr (.index c (ArrTy.dyn (E := .prim .uint)) k) x = some M' ∧ M'.rdWord c k = some x ∧
      (∀ n, M'.rdWord a n = M.rdWord a n) ∧ M'.lnCell a = M.lnCell a := by
  obtain ⟨M', hM, hx, hf, hl, -⟩ := (M.cp v hR).write_word (.index c (ArrTy.dyn (E := .prim .uint)) k) x hw
  exact ⟨M', hM, hx, fun n => (hf (.index a (ArrTy.dyn (E := .prim .uint)) n) (.inl hac.symm)).trans (M.cp_rd v hR _ ha.lt),
    (hl _ _).trans (M.cp_ln v hR ha)⟩

/-- `m[i'] = m[i]` after the copy, `i < i'`: two rows that were different objects become one,
and the row `m[i]` stays where it was. -/
theorem copy_then_share_row (M : Mem) (v : SVal Cube) (hR : Cube.mapFree = true)
    {i i' : PrimTy.uint.Denote} (h : i.1.toNat < i'.1.toNat) (hi' : i'.1.toNat < len v) :
    ∃ r r' M', (M.cp v hR).rdRow (M.cpId v hR) i = some r ∧
      (M.cp v hR).rdRow (M.cpId v hR) i' = some r' ∧ r ≠ r' ∧
      (M.cp v hR).wr (.index (M.cpId v hR) (ArrTy.dyn (E := Row)) i') r = some M' ∧
      M'.rdRow (M.cpId v hR) i = some r ∧ M'.rdRow (M.cpId v hR) i' = some r := by
  have s := M.cp_shows v hR
  obtain ⟨r, hr⟩ := s.row i (Nat.lt_trans h hi')
  obtain ⟨r', hr'⟩ := s.row i' hi'
  obtain ⟨M', hM, hx, hf, -, -⟩ :=
    (M.cp v hR).write_ref (.index (M.cpId v hR) (ArrTy.dyn (E := Row)) i') r hr' (Mem.is_of_rd_ref hr)
  refine ⟨r, r', M', hr, hr', M.cp_rows_ne v hR h hr hr', hM,
    (hf (.index (M.cpId v hR) (ArrTy.dyn (E := Row)) i) (.inr fun e => ?_)).trans hr, hx⟩
  subst e; exact Nat.lt_irrefl _ h

/-- `m = v`, then `m` read back as a value (what `s = m` stores): it has `v`'s length, the
lengths of `v`'s cells, empty ones too, and their words. -/
theorem copy_round_trip (M : Mem) (v : SVal Cube) (hR : Cube.mapFree = true) :
    ∃ w, (M.cp v hR).val (.array Row) (M.cpId v hR) = some w ∧ len w = len v ∧
      ∀ i j : PrimTy.uint.Denote, i.1.toNat < len v → j.1.toNat < 2 →
        cellLen w i j = cellLen v i j ∧
          ∀ k : PrimTy.uint.Denote, k.1.toNat < cellLen v i j → word w i j k = word v i j k := by
  obtain ⟨w, hw, hl, h⟩ := Mem.val_cube (Mem.ln_ref (M := M.cp v hR) ⟨_, M.cpId_is v hR⟩)
  have s := M.cp_shows v hR
  refine ⟨w, hw, hl.trans (M.cp_len v hR), fun i j hi hj => ?_⟩
  obtain ⟨r, hr⟩ := s.row i hi
  obtain ⟨c, l, hc, hn, e⟩ := s.cell i r hr j hj
  exact ⟨((h i r j c hr hc).1 l hn).trans e,
    fun k hk => (h i r j c hr hc).2 k _ (s.word i r j c hr hc k hk)⟩

end Solidity.Examples.DynamicCube
