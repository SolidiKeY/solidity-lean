import Solidity.Theory.Typed.MemMirror
import Solidity.Theory.Typed.Obs.Ops

/-! Memory by identity, for the dynamic-cube copies (`uint[][2][]`): a heap with its
typing (`Mem`), read, written and grown by a deep copy.  An address's object is followed
through every array level of a copy (`Mem.copy_cube`), which `sol_decide`'s memory
clauses (`Calculus/MemRead/Laws.lean`) do at a struct's member only. -/

namespace Solidity.DynamicCube

open Semantics

/-- `uint[]`. -/
abbrev Cell : Ty := .ref (.array (.prim .uint))
/-- `uint[][2]`. -/
abbrev Row : Ty := .ref (.fixed Cell 2)
/-- `uint[][2][]`. -/
abbrev Cube : Ty := .ref (.array Row)

/-- The array's length, a cell's length, a cell's word: what a cube value shows. -/
def len (v : SVal Cube) : Nat := v.obs.len .nil
def cellLen (v : SVal Cube) (i j : PrimTy.uint.Denote) : Nat :=
  v.obs.len (.at i (.atF j .nil))
def word (v : SVal Cube) (i j k : PrimTy.uint.Denote) : PrimTy.uint.Denote :=
  v.obs.word (.at i (.atF j (.at k .nil)))

/-- A heap and its typing. -/
structure Mem where
  H : HTy
  hp : Heap H

theorem uintNonneg (n : PrimTy.uint.Denote) : 0 ≤ n.1 := by
  have h : PrimTy.uint.inRange n.1 = true := n.2
  simp only [PrimTy.inRange, decide_eq_true_eq] at h
  exact h.1

namespace Mem

/-- The memory of a grown heap. -/
def ofGrown {H : HTy} (m : Grown H (fun _ => Unit)) : Mem := ⟨m.H', m.heap⟩

/-- A read, an object as its identity. -/
def rd (M : Mem) {T : Ty} (a : MAddrT T) : Option (MvT T) :=
  Grown.readId (⟨List.prefix_refl _, M.hp, ()⟩ : Grown M.H (fun _ => Unit)) a

/-- A dynamic array's length. -/
def ln (M : Mem) (E : Ty) (id : Nat) : Option PrimTy.uint.Denote :=
  Grown.lenId (⟨List.prefix_refl _, M.hp, ()⟩ : Grown M.H (fun _ => Unit)) E id

/-- The object `id` is an `R`. -/
def Is (M : Mem) (id : Nat) (R : RefTy) : Prop := M.H[id]? = some R

theorem Is.lt {M : Mem} {id : Nat} {R : RefTy} (h : M.Is id R) : id < M.H.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-- Objects of different types are different objects. -/
theorem Is.ne {M : Mem} {x y : Nat} {R S : RefTy} (h : M.Is x R) (h' : M.Is y S) (n : R ≠ S) :
    x ≠ y := fun e => n (Option.some.inj (h.symm.trans (e ▸ h')))

theorem Is.ref {M : Mem} {id : Nat} {R : RefTy} (h : M.Is id R) :
    HRef.ofId? M.H R id = some ⟨id, h⟩ := dif_pos h

theorem is_of_ofId? {M : Mem} {id : Nat} {R : RefTy} {r : HRef M.H R}
    (h : HRef.ofId? M.H R id = some r) : M.Is id R := by
  have e := HRef.id_of_ofId? h
  subst e; exact r.get?

theorem ofGrown_rd {H : HTy} (m : Grown H (fun _ => Unit)) {T : Ty} (a : MAddrT T) :
    (ofGrown m).rd a = m.readId a := rfl
theorem ofGrown_ln {H : HTy} (m : Grown H (fun _ => Unit)) (E : Ty) (id : Nat) :
    (ofGrown m).ln E id = m.lenId E id := rfl

theorem rd_index {M : Mem} {R : RefTy} {E : Ty} (r : HRef M.H R) (a : ArrTy R E)
    (i : PrimTy.uint.Denote) :
    M.rd (.index r.id a i) =
      ((MObj.elems a (M.hp.get r))[i.1.toNat]?).map (MVal.toMvT M.H E) := by
  show (((HRef.ofId? M.H R r.id).map _).bind _).map _ = _
  rw [HRef.ofId?_self]; rfl

theorem ln_ref {M : Mem} {E : Ty} (r : HRef M.H (.array E)) : M.ln E r.id = some (M.hp.lenU r) := by
  show (HRef.ofId? _ _ _).bind _ = _
  rw [HRef.ofId?_self]; rfl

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

theorem is_of_ln {M : Mem} {E : Ty} {id : Nat} {n : PrimTy.uint.Denote} (h : M.ln E id = some n) :
    M.Is id (.array E) := by
  cases hr : HRef.ofId? M.H (.array E) id with
  | some r => exact is_of_ofId? hr
  | none => rw [show M.ln E id = none by show (HRef.ofId? _ _ _).bind _ = _; rw [hr]; rfl] at h; cases h

/-- An identity read is an object of its type. -/
theorem is_of_rd_ref {M : Mem} {R : RefTy} {a : MAddrT (.ref R)} {id : Nat}
    (h : M.rd a = some id) : M.Is id R := by
  obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact (w : HRef M.H R).get?

/-! A cube's rows, a row's cells, a cell's words: the reads the four functions make. -/

/-- `m[i]`, a row. -/
abbrev rdRow (M : Mem) (m : Nat) (i : PrimTy.uint.Denote) : Option Nat :=
  M.rd (.index m (ArrTy.dyn (E := Row)) i)
/-- `r[j]`, a cell of a row. -/
abbrev rdCell (M : Mem) (r : Nat) (j : PrimTy.uint.Denote) : Option Nat :=
  M.rd (.index r (ArrTy.fixed (E := Cell) (n := 2)) j)
/-- `c[k]`, a word of a cell. -/
abbrev rdWord (M : Mem) (c : Nat) (k : PrimTy.uint.Denote) : Option PrimTy.uint.Denote :=
  M.rd (.index c (ArrTy.dyn (E := .prim .uint)) k)
/-- `c.length`. -/
abbrev lnCell (M : Mem) (c : Nat) : Option PrimTy.uint.Denote := M.ln (.prim .uint) c

/-! ## Writes -/

/-- The memory as a term reads it: the heap grown by nothing. -/
def g (M : Mem) : Grown M.H (fun _ => Unit) := ⟨List.prefix_refl _, M.hp, ()⟩

/-- A write, where it returns. -/
def wr (M : Mem) {T : Ty} (a : MAddrT T) (v : MvT T) : Option Mem := (M.g.writeT a v).map ofGrown

/-- A write at an address that reads, of a value of its type: it returns, reads back,
leaves what is apart, every length and every object's type. -/
theorem write (M : Mem) {T : Ty} (a : MAddrT T) (v : MvT T)
    {old : MvT T} (ha : M.rd a = some old) (hv : ∃ w, MvT.toMVal M.H T v = some w) :
    ∃ M', M.wr a v = some M' ∧ M'.rd a = some v ∧
      (∀ {U : Ty} (b : MAddrT U), a.Apart b → M'.rd b = M.rd b) ∧
      (∀ E id, M'.ln E id = M.ln E id) ∧
      (∀ id R, M'.Is id R ↔ M.Is id R) := by
  obtain ⟨w, hw⟩ := hv
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨ad, had, hx⟩ :=
    Option.bind_eq_some_iff.1 (show (a.resolve M.H).bind M.hp.readAddr = some x from hx)
  have hs : ∃ hp', M.hp.writeAddr ad w = some hp' := by
    cases ad with
    | field r h => exact ⟨_, rfl⟩
    | index r t i =>
      have hi : i.1.toNat < M.hp.len r t := by
        refine Nat.lt_of_not_le fun hle => ?_
        have e : M.hp.readAddr (.index r t i) = none := List.getElem?_eq_none hle
        rw [e] at hx; cases hx
      exact ⟨_, if_pos hi⟩
  obtain ⟨hp', hhp⟩ := hs
  have hm : M.g.writeT a v = some ⟨List.prefix_refl _, hp', ()⟩ := by
    unfold Grown.writeT g
    rw [had, hw]
    simp only [Option.bind_eq_bind, Option.bind_some, hhp]
  refine ⟨⟨M.H, hp'⟩, by rw [wr, hm]; rfl, (Grown.writeT_facts hm).1, fun b hb => (Grown.writeT_facts hm).2 b hb,
    fun E id => ?_, fun _ _ => Iff.rfl⟩
  have := Grown.writeT_lenU hm (E := E) id
  show (HRef.ofId? _ _ _).bind _ = (HRef.ofId? _ _ _).bind _
  simp only [Option.map_eq_bind] at this
  exact this

/-- A word written. -/
theorem write_word (M : Mem) {p : PrimTy} (a : MAddrT (.prim p)) (v : p.Denote) {old : p.Denote}
    (ha : M.rd a = some old) :
    ∃ M', M.wr a v = some M' ∧ M'.rd a = some v ∧
      (∀ {U : Ty} (b : MAddrT U), a.Apart b → M'.rd b = M.rd b) ∧
      (∀ E id, M'.ln E id = M.ln E id) ∧ (∀ id R, M'.Is id R ↔ M.Is id R) :=
  M.write a v ha ⟨v, rfl⟩

/-- An identity written. -/
theorem write_ref (M : Mem) {R : RefTy} (a : MAddrT (.ref R)) (v : Nat) {old : Nat}
    (ha : M.rd a = some old) (hv : M.Is v R) :
    ∃ M', M.wr a v = some M' ∧ M'.rd a = some v ∧
      (∀ {U : Ty} (b : MAddrT U), a.Apart b → M'.rd b = M.rd b) ∧
      (∀ E id, M'.ln E id = M.ln E id) ∧ (∀ id R, M'.Is id R ↔ M.Is id R) :=
  M.write a v ha ⟨⟨v, hv⟩, hv.ref⟩

/-! ## Deep copies -/

section Copy
variable (M : Mem) {R : RefTy} (v : SVal (.ref R)) (hR : (Ty.ref R).mapFree = true)

/-- The memory a deep copy leaves. -/
def cp : Mem := ofGrown (M.g.then (v.copyStToM M.hp hR))
/-- The copy's root. -/
def cpId : Nat := ((v.copyStToM M.hp hR).val : HRef _ R).id

theorem cpId_is : (M.cp v hR).Is (M.cpId v hR) R := ((v.copyStToM M.hp hR).val : HRef _ R).get?
theorem cpId_ge : M.H.length ≤ M.cpId v hR := SVal.copyStToM_id_ge M.hp v hR

/-- A copy leaves what was there. -/
theorem cp_rd {T : Ty} (b : MAddrT T) (h : b.id < M.H.length) :
    (M.cp v hR).rd b = M.rd b :=
  Grown.readFromCopyToStorageFrame M.g v hR b h

theorem cp_is {id : Nat} {S : RefTy} (h : M.Is id S) : (M.cp v hR).Is id S := by
  obtain ⟨t, ht⟩ := (v.copyStToM M.hp hR).ext
  show (v.copyStToM M.hp hR).H'[id]? = some S
  rw [← ht, List.getElem?_append_left h.lt]; exact h

theorem cp_ln {E : Ty} {id : Nat} (h : M.Is id (.array E)) :
    (M.cp v hR).ln E id = M.ln E id := by
  have hk : Heap.Keeps (v.copyStToM M.hp hR).ext M.hp (v.copyStToM M.hp hR).heap :=
    SVal.keeps_copyStToM v hR M.hp
  have e₂ := HRef.ofId?_wk (v.copyStToM M.hp hR).ext (.array E) h.lt
  show (HRef.ofId? (v.copyStToM M.hp hR).H' _ _).bind _ = (HRef.ofId? M.H _ _).bind _
  rw [e₂, h.ref]
  exact congrArg some (Heap.lenU_eq (hk.len (⟨id, h⟩ : HRef M.H (.array E)) .dyn))

end Copy

/-- What memory shows of a cube value `v` whose copy is the object `m`. -/
structure Shows (M : Mem) (m : Nat) (v : SVal Cube) : Prop where
  is : M.Is m (.array Row)
  row : ∀ i, i.1.toNat < len v → ∃ r, M.rdRow m i = some r
  cell : ∀ i r, M.rdRow m i = some r → ∀ j, j.1.toNat < 2 →
    ∃ c l, M.rdCell r j = some c ∧ M.lnCell c = some l ∧
      l.1.toNat = cellLen v i j
  word : ∀ i r j c, M.rdRow m i = some r → M.rdCell r j = some c →
    ∀ k, k.1.toNat < cellLen v i j → M.rdWord c k = some (word v i j k)

theorem rd_index_some {M : Mem} {R : RefTy} {E : Ty} (r : HRef M.H R) (a : ArrTy R E)
    {i : PrimTy.uint.Denote} {x : MvT E} (h : M.rd (.index r.id a i) = some x) :
    ∃ w, (MObj.elems a (M.hp.get r))[i.1.toNat]? = some w ∧ MVal.toMvT M.H E w = x := by
  rw [rd_index] at h; exact Option.map_eq_some_iff.1 h

/-- A copy shows its value. -/
theorem shows_of_mirrors {M : Mem} {n : Nat} (v : SVal Cube) (m : HRef M.H (.array Row))
    (h : v.Mirrors M.hp n m) : M.Shows m.id v := by
  cases v with
  | @array _ N e sh hN =>
  simp only [SVal.Mirrors] at h
  have hrow := SVec.Mirrors.getElem e _ h.2
  have hl : len (.array e sh hN) = e.toList.length := (SVec.length_toList e).symm
  have key : ∀ (i : Nat) (w : MVal M.H Row), (MObj.elems .dyn (M.hp.get m))[i]? = some w →
      ∃ u : SVal Row, e.toList[i]? = some u ∧ u.Mirrors M.hp n w := by
    intro i w hw
    rcases hrow i with ⟨-, h2⟩ | ⟨u, w', hu, hw', hm⟩
    · rw [h2] at hw; cases hw
    · rw [hw'] at hw; cases hw; exact ⟨u, hu, hm⟩
  have cellKey : ∀ i r, M.rdRow m.id i = some r → ∀ j c,
      M.rdCell r j = some c → ∃ (u : SVal Cell) (rc : HRef M.H (.array (.prim .uint))),
        rc.id = c ∧ u.Mirrors M.hp n rc ∧
        ∀ {W : Ty} (p : Path Cell W), (SVal.array e sh hN).findM (.at i (.atF j p)) = u.findM p := by
    intro i r hr j c hc
    obtain ⟨w, hw, rfl⟩ := rd_index_some m .dyn hr
    obtain ⟨u, hu, hum⟩ := key _ w hw
    cases u with
    | fixed f =>
    simp only [SVal.Mirrors] at hum
    obtain ⟨wc, hwc, rfl⟩ := rd_index_some (w : HRef M.H _) .fixed hc
    rcases SVec.Mirrors.getElem f _ hum.2 j.1.toNat with ⟨-, h2⟩ | ⟨u', w', hu', hw', hm⟩
    · rw [h2] at hwc; cases hwc
    · rw [hw'] at hwc; cases hwc
      refine ⟨u', _, rfl, hm, fun p => ?_⟩
      have hlt : i.1.toNat < e.toList.length := (List.getElem?_eq_some_iff.1 hu).1
      rw [SVal.findM_at', List.getElem?_append_left hlt, hu, Option.bind_some, SVal.findM_atF', hu',
        Option.bind_some]
  refine ⟨m.get?, fun i hi => ?_, fun i r hr j hj => ?_, fun i r j c hr hc k hk => ?_⟩
  · rw [hl] at hi
    rcases hrow i.1.toNat with ⟨h1, -⟩ | ⟨u, w, hu, hw, -⟩
    · exact absurd (List.getElem?_eq_none_iff.1 h1) (Nat.not_le.2 hi)
    · exact ⟨MVal.toMvT _ _ w, (rd_index m .dyn i).trans (by rw [hw]; rfl)⟩
  · obtain ⟨w, hw, rfl⟩ := rd_index_some m .dyn hr
    have hc : ∃ c, M.rdCell (MVal.toMvT M.H Row w) j = some c := by
      have hlen : (MObj.elems .fixed (M.hp.get (w : HRef M.H _))).length = 2 := by
        rw [MObj.elems_fixed]; exact (M.hp.get (w : HRef M.H _)).2
      obtain ⟨x, hx⟩ : ∃ x, (MObj.elems .fixed (M.hp.get (w : HRef M.H _)))[j.1.toNat]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact hj)⟩
      exact ⟨_, (rd_index (w : HRef M.H _) .fixed j).trans (by rw [hx]; rfl)⟩
    obtain ⟨c, hc⟩ := hc
    obtain ⟨u, rc, rfl, hm, hp⟩ := cellKey i _ hr j c hc
    refine ⟨_, _, hc, ln_ref rc, ?_⟩
    have : cellLen (.array e sh hN) i j = SVal.lenOf (u.findM .nil) :=
      congrArg SVal.lenOf (hp .nil)
    rw [this, SVal.findM_nil']
    cases u with
    | @array _ N' e' sh' hN' =>
    simp only [SVal.Mirrors] at hm
    show (M.hp.len rc .dyn : Int).toNat = N'
    have hlen : ∀ {K : Nat} (x : SVec (.prim .uint) K) (l : List (MVal M.H (.prim .uint))),
        x.Mirrors M.hp n l → l.length = K := by
      intro K x
      induction K with
      | zero => cases x; intro l h; simp only [SVec.Mirrors] at h; subst h; rfl
      | succ K ih =>
        cases x with
        | cons y ys =>
        intro l h; simp only [SVec.Mirrors] at h
        obtain ⟨a, b, rfl, -, h2⟩ := h
        exact congrArg (· + 1) (ih ys b h2)
    exact hlen e' _ hm.2
  · obtain ⟨u, rc, rfl, hm, hp⟩ := cellKey i r hr j c hc
    have hL : cellLen (.array e sh hN) i j = SVal.lenOf (u.findM .nil) :=
      congrArg SVal.lenOf (hp .nil)
    have hW : DynamicCube.word (.array e sh hN) i j k = SVal.wordOf (u.findM (.at k .nil)) :=
      congrArg SVal.wordOf (hp (.at k .nil))
    rw [hL, SVal.findM_nil'] at hk
    rw [hW]
    cases u with
    | @array _ N' e' sh' hN' =>
    simp only [SVal.Mirrors] at hm
    have hk' : k.1.toNat < e'.toList.length := by rw [SVec.length_toList]; exact hk
    rcases SVec.Mirrors.getElem e' _ hm.2 k.1.toNat with ⟨h1, -⟩ | ⟨x, w, hx, hw, hxw⟩
    · exact absurd (List.getElem?_eq_none_iff.1 h1) (Nat.not_le.2 hk')
    · refine (rd_index rc .dyn k).trans ?_
      rw [hw, SVal.findM_at_nil, List.getElem?_append_left hk', hx]
      exact congrArg some (SVal.Mirrors.prim x w hxw)

theorem cp_shows (M : Mem) (v : SVal Cube) (hR : Cube.mapFree = true) :
    (M.cp v hR).Shows (M.cpId v hR) v :=
  shows_of_mirrors (M := M.cp v hR) v (v.copyStToM M.hp hR).val (SVal.mirrors_copyStToM M.hp v hR)

/-! The rows of a copy are different objects. -/

theorem vec_ids {H : HTy} (hp : Heap H) {R : RefTy} : {k : Nat} → (x : SVec (.ref R) k) →
    (h : (Ty.ref R).mapFree = true) →
    ((x.copyStToM hp h).val.1.map (fun r => (r : HRef _ R).id)).Pairwise (· < ·) ∧
    ∀ r ∈ (x.copyStToM hp h).val.1, H.length ≤ (r : HRef _ R).id
  | _, .nil, _ => by
    rw [SVec.copyStToM_nil]; exact ⟨.nil, fun _ h => nomatch h⟩
  | _, .cons v rest, h => by
    rw [SVec.copyStToM_cons]
    have ih := vec_ids (v.copyStToM hp h).heap rest h
    refine ⟨List.pairwise_cons.2 ⟨fun a ha => ?_, ih.1⟩, fun r hr => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
      exact Nat.lt_of_lt_of_le ((v.copyStToM hp h).val : HRef _ R).id_lt (ih.2 r hr)
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact SVal.copyStToM_id_ge hp v h
      · exact Nat.le_trans (v.copyStToM hp h).ext.length_le (ih.2 r hr)

theorem cp_rows_ne (M : Mem) (v : SVal Cube) (hR : Cube.mapFree = true)
    {i i' : PrimTy.uint.Denote} {r r' : Nat} (hi : i.1.toNat < i'.1.toNat)
    (h : (M.cp v hR).rdRow (M.cpId v hR) i = some r)
    (h' : (M.cp v hR).rdRow (M.cpId v hR) i' = some r') : r ≠ r' := by
  obtain ⟨w, hw, rfl⟩ := rd_index_some (M := M.cp v hR) (v.copyStToM M.hp hR).val .dyn h
  obtain ⟨w', hw', rfl⟩ := rd_index_some (M := M.cp v hR) (v.copyStToM M.hp hR).val .dyn h'
  have hp : ((MObj.elems .dyn ((v.copyStToM M.hp hR).heap.get (v.copyStToM M.hp hR).val)).map
      (fun r => (r : HRef _ (.fixed Cell 2)).id)).Pairwise (· < ·) := by
    cases v with
    | array e sh hn =>
    have gen : ∀ x : Grown M.H (MObj · (.array Row)),
        (x.val.1.map (fun r => (r : HRef _ (.fixed Cell 2)).id)).Pairwise (· < ·) →
        (fun x : Grown M.H (MVal · Cube) => ((MObj.elems .dyn (x.heap.get x.val)).map
          (fun r => (r : HRef _ (.fixed Cell 2)).id)).Pairwise (· < ·)) (Grown.alloc x) := by
      intro x hx
      show ((MObj.elems .dyn ((Grown.alloc x).heap.get (Grown.alloc x).val)).map _).Pairwise _
      rw [Grown.alloc_get, MObj.elems_wk, MObj.elems_dyn, List.map_map]
      exact hx
    show (fun x : Grown M.H (MVal · Cube) => ((MObj.elems .dyn (x.heap.get x.val)).map
      (fun r => (r : HRef _ (.fixed Cell 2)).id)).Pairwise (· < ·)) ((SVal.array e sh hn).copyStToM M.hp hR)
    rw [SVal.copyStToM_array]
    exact gen ⟨(SVec.copyStToM M.hp e rfl).ext, (SVec.copyStToM M.hp e rfl).heap,
      ⟨(SVec.copyStToM M.hp e rfl).val.1, by rw [(SVec.copyStToM M.hp e rfl).val.2]; exact hn⟩⟩
      (vec_ids M.hp e rfl).1
  have e₁ := (List.getElem?_map ..).trans (congrArg (Option.map (fun r => (r : HRef _ (.fixed Cell 2)).id)) hw)
  have e₂ := (List.getElem?_map ..).trans (congrArg (Option.map (fun r => (r : HRef _ (.fixed Cell 2)).id)) hw')
  obtain ⟨l₁, g₁⟩ := List.getElem?_eq_some_iff.1 e₁
  obtain ⟨l₂, g₂⟩ := List.getElem?_eq_some_iff.1 e₂
  have := List.pairwise_iff_getElem.1 hp _ _ l₁ l₂ hi
  exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq g₁.symm)
    (Nat.lt_of_lt_of_le this (Nat.le_of_eq g₂)))

/-! ## Memory copied to storage -/

/-- The value of an object, deep (`copyMem`). -/
def val (M : Mem) (R : RefTy) (id : Nat) : Option (SVal (.ref R)) :=
  (HRef.ofId? M.H R id).map fun r => MVal.copyMToSt M.hp (T := .ref R) r

/-- A cube copied out of memory shows what is read there. -/
theorem val_cube {M : Mem} {m : Nat} {n : PrimTy.uint.Denote} (hm : M.ln Row m = some n) :
    ∃ v, M.val (.array Row) m = some v ∧ len v = n.1.toNat ∧
      ∀ i r j c, M.rdRow m i = some r → M.rdCell r j = some c →
        (∀ l, M.lnCell c = some l → cellLen v i j = l.1.toNat) ∧
        ∀ k x, M.rdWord c k = some x → word v i j k = x := by
  have h := is_of_ln hm
  let r₀ : HRef M.H (.array Row) := ⟨m, h⟩
  have e : M.ln Row m = _ := ln_ref r₀
  rw [e] at hm; cases hm
  refine ⟨MVal.copyMToSt M.hp (T := Cube) r₀, by rw [val, h.ref]; rfl, ?_, fun i r j c hr hc => ?_⟩
  · have := MVal.copyMToSt_len M.hp r₀
    exact (congrArg SVal.lenOf (SVal.findM_nil' (MVal.copyMToSt M.hp (T := Cube) r₀))).trans this
  · obtain ⟨w, hw, rfl⟩ := rd_index_some r₀ .dyn hr
    obtain ⟨w', hw', rfl⟩ := rd_index_some (w : HRef M.H _) .fixed hc
    have key : ∀ {W : Ty} (p : Path Cell W),
        (MVal.copyMToSt M.hp (T := Cube) r₀).findM (.at i (.atF j p)) =
          (MVal.copyMToSt M.hp (T := Cell) w').findM p := by
      intro W p
      rw [MVal.copyMToSt_findM_at, hw, Option.bind_some, MVal.copyMToSt_findM_atF M.hp (w : HRef M.H _), hw',
        Option.bind_some]
    refine ⟨fun l hl => ?_, fun k x hx => ?_⟩
    · have el : M.ln (.prim .uint) (w' : HRef M.H _).id = _ := ln_ref (w' : HRef M.H _)
      have hl' : _ = some l := el.symm.trans hl
      cases hl'
      refine (congrArg SVal.lenOf (key .nil)).trans ?_
      rw [SVal.findM_nil']
      exact MVal.copyMToSt_len M.hp (w' : HRef M.H _)
    · obtain ⟨y, hy, rfl⟩ := rd_index_some (w' : HRef M.H _) .dyn hx
      refine (congrArg SVal.wordOf (key (.at k .nil))).trans ?_
      rw [MVal.copyMToSt_findM_at M.hp (w' : HRef M.H _), hy, Option.bind_some, MVal.copyMToSt_prim]
      rfl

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
      exact Int.toNat_of_nonneg (uintNonneg n))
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
      exact Int.toNat_of_nonneg (uintNonneg n))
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
