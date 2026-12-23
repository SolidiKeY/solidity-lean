import Solidity.Taclets.Remaining.DynamicCube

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

/-! ### New arrays and writes -/

/-- `m = new uint[][2][](n); m[i][j] = new uint[](k); m[i][j][p] = x;`: `m.length` is `n`,
`m[i][j].length` is `k`, `m[i][j][p]` is `x` and every other word of `m[i][j]` is `0`. -/
theorem build_cube (M : Mem) {n k i j p : PrimTy.uint.Denote} (x : PrimTy.uint.Denote)
    (hn : (RefTy.array Row).newArrOk = true) (hR : Cube.mapFree = true)
    (hk : (RefTy.array (.prim .uint)).newArrOk = true) (hC : Cell.mapFree = true)
    (hi : i.1.toNat < n.1.toNat) (hj : j.1.toNat < 2) (hp : p.1.toNat < k.1.toNat) :
    let M₁ := M.cp (newArrT (.array Row) n hn) hR
    let m := M.cpId (newArrT (.array Row) n hn) hR
    let M₂ := M₁.cp (newArrT (.array (.prim .uint)) k hk) hC
    let c := M₁.cpId (newArrT (.array (.prim .uint)) k hk) hC
    ∃ r M₃ M₄, M₂.rdRow m i = some r ∧
      M₂.wr (.index r (ArrTy.fixed (E := Cell) (n := 2)) j) c = some M₃ ∧
      M₃.wr (.index c (ArrTy.dyn (E := .prim .uint)) p) x = some M₄ ∧
      M₄.ln Row m = some n ∧ M₄.rdRow m i = some r ∧ M₄.rdCell r j = some c ∧
      M₄.lnCell c = some k ∧ M₄.rdWord c p = some x ∧
      ∀ q, q.1.toNat < k.1.toNat → p ≠ q → M₄.rdWord c q = some (PrimTy.dflt .uint) := by
  intro M₁ m M₂ c
  obtain ⟨hm, hrow, -⟩ := M.new_cube n hn hR
  obtain ⟨r, hr, hcell⟩ := hrow i hi
  obtain ⟨c₀, h₀, -⟩ := hcell j hj
  obtain ⟨hc, hl, hw⟩ := M₁.new_cell k hk hC
  have hr₂ := M₁.cp_keep (newArrT (.array (.prim .uint)) k hk) hC hr
  obtain ⟨M₃, w₃, c₃, r₃, x₃, -, l₃, -⟩ := Mem.wr_cell (M₁.cp_keep _ hC h₀) hc
  obtain ⟨M₄, w₄, x₄, r₄, c₄, f₄, l₄, -⟩ := Mem.wr_word x ((x₃ _ _).trans (hw p hp))
  refine ⟨r, M₃, M₄, hr₂, w₃, w₄, ?_, (r₄ _ _).trans ((r₃ _ _).trans hr₂), (c₄ _ _).trans c₃,
    (l₄ _ _).trans ((l₃ _ _).trans hl), x₄, fun q hq hne =>
      (f₄ c q fun e => hne e.2).trans ((x₃ _ _).trans (hw q hq))⟩
  exact (l₄ _ _).trans ((l₃ _ _).trans (M₁.cp_keep_ln _ hC hm))

/-- `m[i'] = m[i]; m[i][j][p] = x;`: `m[i'][j][p]` is `x` too, `m[i']` being the row that was `m[i]`. -/
theorem shared_row_write {M : Mem} {m r r' c : Nat} {i i' j p old : PrimTy.uint.Denote}
    (x : PrimTy.uint.Denote) (hr : M.rdRow m i = some r) (hr' : M.rdRow m i' = some r')
    (hc : M.rdCell r j = some c) (hw : M.rdWord c p = some old) :
    ∃ M₁ M₂, M.wr (.index m (ArrTy.dyn (E := Row)) i') r = some M₁ ∧
      M₁.wr (.index c (ArrTy.dyn (E := .prim .uint)) p) x = some M₂ ∧
      M₂.rdRow m i' = some r ∧ M₂.rdCell r j = some c ∧ M₂.rdWord c p = some x := by
  obtain ⟨M₁, w₁, r₁, c₁, x₁, -⟩ := Mem.wr_row hr' (Mem.is_of_rd_ref hr)
  obtain ⟨M₂, w₂, x₂, r₂, c₂, -⟩ := Mem.wr_word x ((x₁ c p).trans hw)
  exact ⟨M₁, M₂, w₁, w₂, (r₂ _ _).trans r₁, (c₂ _ _).trans ((c₁ _ _).trans hc), x₂⟩

/-- `c = new uint[](n); c[p] = x;` leaves an array `a` made before: it is still a `uint[]`,
another object than `c`, and `a[q]` reads what it read. -/
theorem new_array_apart (M : Mem) {n p q y : PrimTy.uint.Denote} (x : PrimTy.uint.Denote)
    (hn : (RefTy.array (.prim .uint)).newArrOk = true) (hC : Cell.mapFree = true)
    (hp : p.1.toNat < n.1.toNat) {a : Nat} (ha : M.Is a (.array (.prim .uint)))
    (hq : M.rdWord a q = some y) :
    let M₁ := M.cp (newArrT (.array (.prim .uint)) n hn) hC
    let c := M.cpId (newArrT (.array (.prim .uint)) n hn) hC
    a ≠ c ∧ ∃ M₂, M₁.wr (.index c (ArrTy.dyn (E := .prim .uint)) p) x = some M₂ ∧
      M₂.Is a (.array (.prim .uint)) ∧ M₂.rdWord a q = some y := by
  intro M₁ c
  have hne : a ≠ c := M.cpId_ne _ hC ha
  obtain ⟨M₂, w₂, -, -, -, f₂, -, i₂⟩ := Mem.wr_word x ((M.new_cell n hn hC).2.2 p hp)
  exact ⟨hne, M₂, w₂, (i₂ _ _).2 (M.cp_is _ hC ha),
    (f₂ a q fun e => hne e.1.symm).trans (M.cp_keep _ hC hq)⟩

/-! ## Storage

`uint[][2][] r;`, a root of any contract, in any storage. -/

section Storage

variable {C : Contract} {r : Name} (hr : C.rootType r = some Cube) {st : Storage C}

/-- `r[i][j][k] = x; r[i][j][k]`: after the assignment the place resolves step by step, and it
reads `x`. -/
theorem assign_then_read {i j k : PrimTy.uint.Denote} (x : PrimTy.uint.Denote)
    (hi : i.1.toNat < len (st.get hr)) (hj : j.1.toNat < 2)
    (hk : k.1.toNat < cellLen (st.get hr) i j) :
    ∃ st', st.write (wordRef hr i j k) (.prim x) = some st' ∧
      st'.atT (.arr .dyn) (SRef.ofRoot r hr) i = some (rowRef hr i) ∧
      st'.atT (.arr (.fixed (n := 2))) (rowRef hr i) j = some (cellRef hr i j) ∧
      st'.atT (.arr .dyn) (cellRef hr i j) k = some (wordRef hr i j k) ∧
      ∃ w : SVal (.prim .uint), st'.find (wordRef hr i j k) = some w ∧ w.view = x := by
  obtain ⟨st', h, -, hl, hc, hx, -⟩ := write_word hr hk x
  rw [← hl] at hi
  rw [← hc] at hk
  exact ⟨st', h, at_row hr hi, at_cell hr hi hj, at_word hr hk, read_word hr hk hx⟩

/-- `r[i][j][k] = x` leaves the words of every other cell: after it `r[a][b][c]` reads the
word the cube showed there before. -/
theorem assign_keeps_other_cell {i j k a b c : PrimTy.uint.Denote} (x : PrimTy.uint.Denote)
    (hk : k.1.toNat < cellLen (st.get hr) i j) (hc : c.1.toNat < cellLen (st.get hr) a b)
    (hne : ¬ (i = a ∧ j = b)) :
    ∃ st', st.write (wordRef hr i j k) (.prim x) = some st' ∧
      ∃ w : SVal (.prim .uint), st'.find (wordRef hr a b c) = some w ∧
        w.view = word (st.get hr) a b c := by
  obtain ⟨st', h, -, -, hl, -, hf⟩ := write_word hr hk x
  exact ⟨st', h, read_word hr (by rw [hl]; exact hc) (hf a b c fun e => hne ⟨e.1, e.2.1⟩)⟩

/-- `delete r; r.length` is `0`, and another cube root shows what it showed. -/
theorem delete_empties {r' : Name} (hr' : C.rootType r' = some Cube) (hne : r' ≠ r) :
    ∃ st', st.delete (SRef.ofRoot r hr) = some st' ∧
      st'.len (SRef.ofRoot r hr) = some ⟨0, by decide⟩ ∧ (st'.get hr').obs = (st.get hr').obs := by
  obtain ⟨st', h, ho, hl⟩ := delete_root hr (st := st)
  exact ⟨st', h, read_len hr hl, ho hr' hne⟩

/-- `delete r; r.push();`: the length is `1`, and the cell `r[0][j]` can be pushed onto.
What it holds is not said: `delete` leaves old slots, and an empty push exposes them. -/
theorem delete_then_push {st₁ st₂ : Storage C} (h₁ : st.delete (SRef.ofRoot r hr) = some st₁)
    (h₂ : st₁.push (SRef.ofRoot r hr) some = some st₂) {j : PrimTy.uint.Denote}
    (hj : j.1.toNat < 2) :
    st₂.len (SRef.ofRoot r hr) = some ⟨1, by decide⟩ ∧
      ∃ x : SVal Cell, st₂.find (cellRef hr ⟨0, by decide⟩ j) = some x := by
  obtain ⟨st', h, -, hl⟩ := delete_root hr (st := st)
  cases h₁.symm.trans h
  have l₂ := (push_root hr h₂).2.1
  rw [hl] at l₂
  exact ⟨read_len hr l₂, find_cell hr (by rw [l₂]; decide) hj⟩

/-- `r[i][j].push(); r[i][j][n] = x;`, `n` the cell's length before: the new slot takes `x`,
the cell is one longer, and its old words read as before. -/
theorem push_then_assign {st₁ : Storage C} {i j n k : PrimTy.uint.Denote} (x : PrimTy.uint.Denote)
    (h : st.push (cellRef hr i j) some = some st₁) (hn : n.1.toNat = cellLen (st.get hr) i j)
    (hk : k.1.toNat < cellLen (st.get hr) i j) :
    ∃ st₂, st₁.write (wordRef hr i j n) (.prim x) = some st₂ ∧
      word (st₂.get hr) i j n = x ∧
      cellLen (st₂.get hr) i j = cellLen (st.get hr) i j + 1 ∧
      word (st₂.get hr) i j k = word (st.get hr) i j k := by
  obtain ⟨-, -, hc, -, hw⟩ := push_cell hr h
  obtain ⟨st₂, h₂, -, -, hl, hx, hf⟩ :=
    write_word hr (st := st₁) (i := i) (j := j) (k := n) (by rw [hc, hn]; exact Nat.lt_succ_self _) x
  refine ⟨st₂, h₂, hx, (hl i j).trans hc, (hf i j k fun e => ?_).trans (hw i j k hk)⟩
  rw [← e.2.2, hn] at hk
  exact Nat.lt_irrefl _ hk

/-- `r = v; r'.push(r[i]);`, `r'` another cube root: the row pushed shows `v[i]`, and `r`
keeps `v`'s length and that row. -/
theorem assign_then_push_row {r' : Name} (hr' : C.rootType r' = some Cube) (hne : r ≠ r')
    (v : SVal Cube) {i : PrimTy.uint.Denote} (hi : i.1.toNat < len v) :
    ∃ st₁, st.write (SRef.ofRoot r hr) v = some st₁ ∧
      ∃ x : SVal Row, st₁.find (rowRef hr i) = some x ∧
        ∀ st₂, st₁.push (SRef.ofRoot r' hr') (fun _ => some x.strip) = some st₂ →
          len (st₂.get hr) = len v ∧
          ∀ j, cellLen (st₂.get hr) i j = cellLen v i j ∧
            cellLen (st₂.get hr') (uintOfNat (len (st₁.get hr'))) j = cellLen v i j ∧
            ∀ k : PrimTy.uint.Denote, k.1.toNat < cellLen v i j →
              word (st₂.get hr) i j k = word v i j k ∧
              word (st₂.get hr') (uintOfNat (len (st₁.get hr'))) j k = word v i j k := by
  obtain ⟨st₁, h₁, -, hl, hc, hw⟩ := write_root hr (st := st) v
  obtain ⟨x, hx, hxl, hxw⟩ := find_row hr (st := st₁) (i := i) (by rw [hl]; exact hi)
  refine ⟨st₁, h₁, x, hx, fun st₂ h₂ => ?_⟩
  obtain ⟨ho, -, pl, pw⟩ := push_row hr' h₂
  obtain ⟨kl, kc, kw⟩ := ho.keep hr hne
  refine ⟨kl.trans hl, fun j => ⟨(kc i j).trans (hc i j hi),
    (pl j).trans ((hxl j).trans (hc i j hi)), fun k hk => ⟨(kw i j k).trans (hw i j k hi hk), ?_⟩⟩⟩
  refine (pw j k (by rw [hxl, hc i j hi]; exact hk)).trans ((hxw j k).trans (hw i j k hi hk))

end Storage

/-! ## The functions of `taclets/NestedArrays.sol` -/

/-- For a function's problem `a → b → ⟨body⟩ψ`: from every state where `a` and `b` hold, the
body does not panic, so none of its assertions fails. -/
def NeverPanics {C : Contract} : Fml C [] → Prop
  | .imp a (.imp b (.modal _ P κ _)) =>
      ∀ σ, holds σ a → holds σ b → Prog.runFrames σ P κ ≠ .error .panic
  | _ => False

open Solkey.Taclets.NestedArrays in
/-- After `m[1] = m[0]` a write below `m[0]` shows below `m[1]`, and `dfdTarget = m` copies the
one row twice: the assertions of `dynamicCubeSharedMemoryRowsCopyApart` hold. -/
theorem shared_rows_never_panics :
    NeverPanics dynamicCubeSharedMemoryRowsCopyApart.problem :=
  fun σ ha hb => (dynamicCubeSharedMemoryRowsCopyApart.proved.fmlValid σ ha hb).2

open Solkey.Taclets.NestedArrays in
/-- `m = dfd` copies every level: the assertions of `dynamicCubeStorageToMemoryIsDeep`, after a
write on either side, hold. -/
theorem storage_to_memory_never_panics :
    NeverPanics dynamicCubeStorageToMemoryIsDeep.problem :=
  fun σ ha hb => (dynamicCubeStorageToMemoryIsDeep.proved.fmlValid σ ha hb).2

open Solkey.Taclets.NestedArrays in
/-- `dfd.push(dfdTarget[0])` copies the row: the assertions of
`dynamicCubePushCopiesNestedElement`, after a write to the row copied, hold. -/
theorem push_copies_never_panics :
    NeverPanics dynamicCubePushCopiesNestedElement.problem :=
  fun σ ha hb => (dynamicCubePushCopiesNestedElement.proved.fmlValid σ ha hb).2

open Solkey.Taclets.NestedArrays in
/-- `dfdTarget = m` copies every level over what the root held: the assertions of
`dynamicCubeMemoryToStorageIsDeep`, after a write on either side, hold. -/
theorem memory_to_storage_never_panics :
    NeverPanics dynamicCubeMemoryToStorageIsDeep.problem :=
  fun σ ha hb => (dynamicCubeMemoryToStorageIsDeep.proved.fmlValid σ ha hb).2

end Solidity.Examples.DynamicCube
