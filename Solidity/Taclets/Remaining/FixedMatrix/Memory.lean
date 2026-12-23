import Solidity.Calculus.CloseFrame

/-! # A fixed matrix in memory

`MemMatrix μ m row cell`: the memory `μ` holds at `m` an `E[n]` of `p[k]` rows, row `i`
the object `row i`, whose element `j` is `cell i j`.  No row is `m` itself, but rows may be
shared: a write to an element then changes it in every row that is the same object. -/

namespace Solidity.FixedMatrix

/-- The address `id[i]` in a memory array of `n` elements of type `E`. -/
abbrev slot (E : Ty) (n : Nat) (id : Nat) (i : PrimTy.uint.Denote) : MAddrT E :=
  .index (R := .fixed E n) id .fixed i

theorem slot_apart {E E' : Ty} {n n' id id' : Nat} {i j : PrimTy.uint.Denote}
    (h : ¬ id = id' ∨ ¬ i = j) : (slot E n id i).Apart (slot E' n' id' j) := h

/-- A memory row type `p[k]`. -/
abbrev Row (p : PrimTy) (k : Nat) : RefTy := .fixed (.prim p) k

/-- The matrix type `p[k][n]`. -/
abbrev MatTy (p : PrimTy) (n k : Nat) : RefTy := .fixed (.ref (Row p k)) n

structure MemMatrix {H : HTy} {p : PrimTy} {n k : Nat} (μ : Grown H (fun _ => Unit)) (m : Nat)
    (row : PrimTy.uint.Denote → Nat) (cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote) :
    Prop where
  rows : ∀ i, i.1.toNat < n → μ.readId (slot (.ref (Row p k)) n m i) = some (row i)
  cells : ∀ i j, i.1.toNat < n → j.1.toNat < k →
    μ.readId (slot (.prim p) k (row i) j) = some (cell i j)
  root : ∀ i, i.1.toNat < n → row i ≠ m

variable {H : HTy}

theorem readId_index (μ : Grown H (fun _ => Unit)) {R : RefTy} {E : Ty} (r : HRef μ.H' R)
    (a : ArrTy R E) (i : PrimTy.uint.Denote) :
    μ.readId (.index r.id a i) =
      ((MObj.elems a (μ.heap.get r))[i.1.toNat]?).map (MVal.toMvT μ.H' E) := by
  show (((MAddrT.index r.id a i).resolve μ.H').bind μ.heap.readAddr).map _ = _
  simp only [MAddrT.resolve_eq_resolveM, MAddrT.resolveM, HRef.ofId?_self, Option.map_some,
    Option.bind_some, Heap.readAddr, Heap.index]

/-- An identity read through is one of the heap's. -/
theorem ref_of_readId {μ : Grown H (fun _ => Unit)} {R : RefTy} {E : Ty} {id : Nat}
    {a : ArrTy R E} {i : PrimTy.uint.Denote} {x : MvT E}
    (h : μ.readId (.index id a i) = some x) : ∃ r : HRef μ.H' R, r.id = id := by
  cases hr : HRef.ofId? μ.H' R id with
  | some r => exact ⟨r, HRef.id_of_ofId? hr⟩
  | none =>
    simp only [Grown.readId, Grown.readT, MAddrT.resolve_eq_resolveM, MAddrT.resolveM, hr,
      Option.map_none, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h

/-- A write returns at an address that reads, with a value the heap types. -/
theorem writeT_some {μ : Grown H (fun _ => Unit)} {T : Ty} {a : MAddrT T} {u v : MvT T}
    (h : μ.readId a = some u) (hv : (MvT.toMVal μ.H' T v).isSome) :
    ∃ μ', μ.writeT a v = some μ' := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hv
  simp only [Grown.readId, Grown.readT, Option.map_eq_some_iff, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h
  obtain ⟨_, ⟨ad, had, hr⟩, _⟩ := h
  have hs := Heap.writeAddr_isSome μ.heap ad w
  rw [hr] at hs
  obtain ⟨hp, hhp⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨⟨μ.ext, hp, ()⟩, by
    simp only [Grown.writeT, had, hw, hhp, Option.bind_eq_bind, Option.bind_some]⟩

namespace MemMatrix

variable {p : PrimTy} {n k : Nat} {μ : Grown H (fun _ => Unit)} {m : Nat}
  {row : PrimTy.uint.Denote → Nat} {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote}

/-- `m[i][j] = v`: the element changes in every row that is the object `m[i]`. -/
theorem write (h : MemMatrix (n := n) (k := k) μ m row cell) {i j : PrimTy.uint.Denote}
    (hi : i.1.toNat < n) (hj : j.1.toNat < k) (v : p.Denote) :
    ∃ μ', μ.writeT (slot (.prim p) k (row i) j) v = some μ' ∧
      MemMatrix (n := n) (k := k) μ' m row
        (fun i' j' => if row i' = row i ∧ j' = j then v else cell i' j') := by
  obtain ⟨μ', hw⟩ := writeT_some (v := v) (h.cells i j hi hj) rfl
  obtain ⟨hs, hf⟩ := Grown.writeT_facts hw
  refine ⟨μ', hw, fun i' hi' => ?_, fun i' j' hi' hj' => ?_, h.root⟩
  · rw [hf _ (slot_apart (.inl (h.root i hi))), h.rows i' hi']
  · split
    · rename_i e
      rw [e.1, e.2, hs]
    · rename_i e
      rw [hf _ (slot_apart (by
        by_cases e' : row i = row i'
        · exact Or.inr fun ej => e ⟨e'.symm, ej.symm⟩
        · exact Or.inl e')), h.cells i' j' hi' hj']

/-- `m[i] = m[l]`: row `i` is now the object `m[l]`. -/
theorem writeRow (h : MemMatrix (n := n) (k := k) μ m row cell) {i l : PrimTy.uint.Denote}
    (hi : i.1.toNat < n) (hl : l.1.toNat < n) :
    ∃ μ', μ.writeT (slot (.ref (Row p k)) n m i) (row l) = some μ' ∧
      MemMatrix (n := n) (k := k) μ' m (fun i' => if i' = i then row l else row i')
        (fun i' j' => if i' = i then cell l j' else cell i' j') := by
  obtain ⟨r, hr⟩ : ∃ r : HRef μ.H' (Row p k), r.id = row l := by
    have hx := h.rows l hl
    simp only [Grown.readId, Option.map_eq_some_iff] at hx
    obtain ⟨r, _, hr⟩ := hx
    exact ⟨r, hr⟩
  obtain ⟨μ', hw⟩ := writeT_some (v := row l) (h.rows i hi) (by
    rw [← hr]
    show (HRef.ofId? μ.H' (Row p k) r.id).isSome = true
    rw [HRef.ofId?_self]; rfl)
  obtain ⟨hs, hf⟩ := Grown.writeT_facts hw
  refine ⟨μ', hw, fun i' hi' => ?_, fun i' j' hi' hj' => ?_, fun i' hi' => ?_⟩
  · dsimp only
    split
    · rename_i e; rw [e, hs]
    · rename_i e; rw [hf _ (slot_apart (.inr fun e' => e e'.symm)), h.rows i' hi']
  · dsimp only
    split
    · rw [hf _ (slot_apart (.inl (Ne.symm (h.root l hl)))), h.cells l j' hl hj']
    · rw [hf _ (slot_apart (.inl (Ne.symm (h.root i' hi')))), h.cells i' j' hi' hj']
  · dsimp only
    split
    · exact h.root l hl
    · exact h.root i' hi'

end MemMatrix

/-! ## A copy out of storage -/

/-- The rows a vector of references is copied to: each a fresh object, in order. -/
theorem copy_rows_fresh {R : RefTy} : {n : Nat} → (x : SVec (.ref R) n) →
    (h : (Ty.ref R).mapFree = true) → {H : HTy} → (hp : Heap H) →
    (x.copyStToM hp h).val.1.Pairwise (fun a b : HRef _ R => a.id < b.id) ∧
      ∀ r ∈ (x.copyStToM hp h).val.1, H.length ≤ (r : HRef _ R).id
  | _, .nil, h, _, hp => by
    rw [SVec.copyStToM_nil]
    exact ⟨.nil, fun _ hr => nomatch hr⟩
  | _, .cons v rest, h, _, hp => by
    obtain ⟨h1, h2⟩ := copy_rows_fresh rest h (v.copyStToM hp h).heap
    have hlt := HRef.id_lt ((v.copyStToM hp h).val : HRef _ R)
    rw [SVec.copyStToM_cons]
    refine ⟨List.pairwise_cons.2 ⟨fun r hr => Nat.lt_of_lt_of_le hlt (h2 r hr), h1⟩,
      fun r hr => ?_⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact SVal.copyStToM_id_ge hp v h
    · exact Nat.le_trans (v.copyStToM hp h).ext.length_le (h2 r hr)

/-- What a storage matrix holds. -/
def Holds {p : PrimTy} {n k : Nat} (w : SVal (.ref (MatTy p n k)))
    (cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote) : Prop :=
  ∀ i j, i.1.toNat < n → j.1.toNat < k →
    w.findM (.atF i (.atF j .nil)) = some (.prim (cell i j))

/-- A storage matrix copied to memory: a matrix of fresh, distinct rows with its elements. -/
theorem copySt_matrix {p : PrimTy} {n k : Nat} (m : Grown H (fun _ => Unit))
    (w : SVal (.ref (MatTy p n k))) (hT : (Ty.ref (MatTy p n k)).mapFree = true)
    {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote} (hw : Holds w cell) :
    ∃ row, MemMatrix (n := n) (k := k) (m.then (w.copyStToM m.heap hT))
        ((w.copyStToM m.heap hT).val : HRef _ _).id row cell ∧
      ∀ i i', i.1.toNat < n → i'.1.toNat < n → row i = row i' → i = i' := by
  have hm := SVal.mirrors_copyStToM m.heap w hT
  generalize hg : w.copyStToM m.heap hT = g at hm
  have hfresh : (MObj.elems .fixed (g.heap.get (g.val : HRef _ (MatTy p n k)))).Pairwise
        (fun a b : HRef _ (Row p k) => a.id < b.id) ∧
      ∀ r ∈ MObj.elems .fixed (g.heap.get (g.val : HRef _ (MatTy p n k))),
        (r : HRef _ (Row p k)).id < (g.val : HRef _ (MatTy p n k)).id := by
    subst hg
    cases w with
    | fixed e =>
      obtain ⟨h1, -⟩ := copy_rows_fresh e hT m.heap
      rw [SVal.copyStToM_fixed, Grown.alloc_get, MObj.elems_wk, MObj.elems_fixed]
      refine ⟨List.pairwise_map.2 h1, fun r hr => ?_⟩
      obtain ⟨r', _, rfl⟩ := List.mem_map.1 hr
      exact HRef.id_lt (r' : HRef _ (Row p k))
  obtain ⟨hlt, hroot⟩ := hfresh
  generalize hl : MObj.elems .fixed (g.heap.get (g.val : HRef _ (MatTy p n k))) = l at hlt hroot
  -- each row in bounds, with its elements
  have key : ∀ i : PrimTy.uint.Denote, i.1.toNat < n → ∃ r : HRef g.H' (Row p k),
      l[i.1.toNat]? = some r ∧ ∀ j, j.1.toNat < k →
        (m.then g).readId (slot (.prim p) k r.id j) = some (cell i j) := by
    intro i hi
    cases w with
    | fixed e =>
      simp only [SVal.Mirrors] at hm
      rcases SVec.Mirrors.getElem e _ hm.2 i.1.toNat with ⟨h1, -⟩ | ⟨v, r, h1, h2, h3⟩
      · rw [List.getElem?_eq_none_iff, SVec.length_toList] at h1
        exact absurd hi (Nat.not_lt.2 h1)
      · rw [hl] at h2
        refine ⟨r, h2, fun j hj => ?_⟩
        have hc := hw i j hi hj
        rw [SVal.findM_atF', h1, Option.bind_some] at hc
        cases v with
        | fixed ev =>
          simp only [SVal.Mirrors] at h3
          rw [SVal.findM_atF'] at hc
          rw [show (m.then g).readId (slot (.prim p) k (r : HRef g.H' (Row p k)).id j) = _ from
            readId_index (m.then g) (r : HRef g.H' (Row p k)) .fixed j]
          rcases SVec.Mirrors.getElem ev _ h3.2 j.1.toNat with ⟨h4, -⟩ | ⟨v', x, h4, h5, h6⟩
          · rw [h4] at hc; cases hc
          · rw [h4, Option.bind_some, SVal.findM_nil'] at hc
            cases hc
            show ((MObj.elems .fixed (g.heap.get r))[j.1.toNat]?).map _ = _
            rw [h5, Option.map_some]
            exact congrArg some (SVal.Mirrors.prim _ _ h6)
  refine ⟨fun i => ((l[i.1.toNat]?).map fun r => (r : HRef g.H' (Row p k)).id).getD 0,
    ⟨fun i hi => ?_, fun i j hi hj => ?_, fun i hi => ?_⟩, fun i i' hi hi' e => ?_⟩
  · obtain ⟨r, hr, -⟩ := key i hi
    rw [show (m.then g).readId (slot (.ref (Row p k)) n (g.val : HRef _ (MatTy p n k)).id i) = _
      from readId_index (m.then g) (g.val : HRef _ (MatTy p n k)) .fixed i]
    show ((MObj.elems .fixed (g.heap.get g.val))[i.1.toNat]?).map _ = _
    rw [hl, hr]; rfl
  · obtain ⟨r, hr, hc⟩ := key i hi
    simp only [hr, Option.map_some, Option.getD_some]
    exact hc j hj
  · obtain ⟨r, hr, -⟩ := key i hi
    simp only [hr, Option.map_some, Option.getD_some]
    exact Nat.ne_of_lt (hroot r (List.mem_of_getElem? hr))
  · obtain ⟨r, hr, -⟩ := key i hi
    obtain ⟨r', hr', -⟩ := key i' hi'
    simp only [hr, hr', Option.map_some, Option.getD_some] at e
    obtain ⟨hb, hr⟩ := List.getElem?_eq_some_iff.1 hr
    obtain ⟨hb', hr'⟩ := List.getElem?_eq_some_iff.1 hr'
    have hii : i.1.toNat = i'.1.toNat := by
      rcases Nat.lt_trichotomy i.1.toNat i'.1.toNat with hlt' | he | hlt'
      · have := List.pairwise_iff_getElem.1 hlt _ _ hb hb' hlt'
        exact absurd (show r.id < r'.id from hr ▸ hr' ▸ this) (by omega)
      · exact he
      · have := List.pairwise_iff_getElem.1 hlt _ _ hb' hb hlt'
        exact absurd (show r'.id < r.id from hr ▸ hr' ▸ this) (by omega)
    have h0 := i.2
    have h0' := i'.2
    simp only [PrimTy.inRange, decide_eq_true_eq] at h0 h0'
    exact Subtype.ext (by omega)

/-! ## A copy into storage -/

/-- A memory matrix copied to storage holds its elements. -/
theorem MemMatrix.copyMem {p : PrimTy} {n k : Nat} {μ : Grown H (fun _ => Unit)} {m : Nat}
    {row : PrimTy.uint.Denote → Nat}
    {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote}
    (h : MemMatrix (n := n) (k := k) μ m row cell) (hn : 0 < n) :
    ∃ w, ((HRef.ofId? μ.H' (MatTy p n k) m).bind fun r =>
        some (MVal.copyMToSt μ.heap (T := .ref (MatTy p n k)) r)) = some w ∧ Holds w cell := by
  obtain ⟨r, rfl⟩ := ref_of_readId (h.rows (PrimTy.dflt .uint) hn)
  refine ⟨_, by rw [HRef.ofId?_self, Option.bind_some], fun i j hi hj => ?_⟩
  have h1 := h.rows i hi
  rw [show μ.readId (slot (.ref (Row p k)) n r.id i) = _ from readId_index μ r .fixed i,
    Option.map_eq_some_iff] at h1
  obtain ⟨q, hq, hid⟩ := h1
  have h2 := h.cells i j hi hj
  rw [← hid] at h2
  rw [show μ.readId (slot (.prim p) k (MVal.toMvT μ.H' (.ref (Row p k)) q) j) = _ from
    readId_index μ (q : HRef μ.H' (Row p k)) .fixed j, Option.map_eq_some_iff] at h2
  obtain ⟨x, hx, hv⟩ := h2
  rw [MVal.copyMToSt_findM_atF, hq, Option.bind_some, MVal.copyMToSt_findM_atF, hx,
    Option.bind_some, MVal.copyMToSt_prim, SVal.findM_nil', ← hv]
  rfl

end Solidity.FixedMatrix
