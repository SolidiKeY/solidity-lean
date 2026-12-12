import Solidity.Calculus.Closers

/-!
# A leaf's storage reads as functions on integers

`sol_export` (module `Solidity.Calculus.LeafExport.Tactic`) turns a leaf into a goal over
`Int`, `Bool` and functions between them.  A read of a `uint` slot at the end
of zero, one or two `uint`-keyed mapping keys is the value of one function of
the keys: `LeafExport.m1 st r h a`, `LeafExport.m2 st r h a b`.  A key out of
range reads the slot at the default key; every key a leaf reads carries its
range, so the read lemmas below apply to it.  A read the lemmas do not
match (a non-`uint` key or value, a struct member, an array slot) is left
as it is.

Each lemma here is an equation or an implication between reads of one typed
storage: nothing in this file changes what a leaf says.  What
`sol_export` adds to a leaf is a read named, a frame instantiated, a range
recalled; what it drops is the state, by `generalize` and `clear`, which
only strengthen a goal.
-/
namespace Solidity.LeafExport

variable {C : Contract}

/-- `n` as a `uint` key, the default key when out of range. -/
def ukey (n : Int) : PrimTy.uint.Denote :=
  if h : PrimTy.uint.inRange n = true then ⟨n, h⟩ else PrimTy.dflt .uint

theorem ukey_of {n : Int} (h : PrimTy.uint.inRange n = true) : ukey n = ⟨n, h⟩ := by
  simp only [ukey, h, dite_true]

/-- The `uint` at a reference, `0` when absent. -/
def rdU (st : Storage C) (r : SRef C (.prim .uint)) : Int :=
  ((st.find r).getD (SVal.prim (PrimTy.dflt .uint))).view.val

/-- The `int` at a reference, `0` when absent. -/
def rdI (st : Storage C) (r : SRef C (.prim .int)) : Int :=
  ((st.find r).getD (SVal.prim (PrimTy.dflt .int))).view.val

/-- `m[a]` of a root `mapping(uint => uint)`. -/
def m1 (st : Storage C) (r : Name)
    (h : C.rootType r = some (.ref (.mapping .uint (.prim .uint)))) (a : Int) : Int :=
  rdU st ((SRef.ofRoot r h).append (Path.key (ukey a) Path.nil))

/-- `m[a][b]` of a root `mapping(uint => mapping(uint => uint))`. -/
def m2 (st : Storage C) (r : Name)
    (h : C.rootType r = some (.ref (.mapping .uint (.ref (.mapping .uint (.prim .uint))))))
    (a b : Int) : Int :=
  rdU st ((SRef.ofRoot r h).append (Path.key (ukey a) (Path.key (ukey b) Path.nil)))

/-! ## Reads named -/

theorem read_rdU (st : Storage C) (r : SRef C (.prim .uint)) :
    ((st.find r).getD (SVal.prim (PrimTy.dflt .uint))).view.val = rdU st r := rfl

theorem read_rdI (st : Storage C) (r : SRef C (.prim .int)) :
    ((st.find r).getD (SVal.prim (PrimTy.dflt .int))).view.val = rdI st r := rfl

theorem rdU_m1 (st : Storage C) (r : Name)
    (h : C.rootType r = some (.ref (.mapping .uint (.prim .uint)))) (a : Int)
    (ha : PrimTy.uint.inRange a = true) :
    rdU st ((SRef.ofRoot r h).append (Path.key ⟨a, ha⟩ Path.nil)) = m1 st r h a := by
  simp only [m1, ukey_of ha]

theorem rdU_m2 (st : Storage C) (r : Name)
    (h : C.rootType r = some (.ref (.mapping .uint (.ref (.mapping .uint (.prim .uint))))))
    (a b : Int) (ha : PrimTy.uint.inRange a = true) (hb : PrimTy.uint.inRange b = true) :
    rdU st ((SRef.ofRoot r h).append (Path.key ⟨a, ha⟩ (Path.key ⟨b, hb⟩ Path.nil))) =
      m2 st r h a b := by
  simp only [m2, ukey_of ha, ukey_of hb]

theorem ukey_val (x : PrimTy.uint.Denote) : ukey x.val = x := by
  rw [ukey_of x.2]; rfl

theorem rdU_m1v (st : Storage C) (r : Name)
    (h : C.rootType r = some (.ref (.mapping .uint (.prim .uint)))) (x : PrimTy.uint.Denote) :
    rdU st ((SRef.ofRoot r h).append (Path.key x Path.nil)) = m1 st r h x.val := by
  simp only [m1, ukey_val]

theorem rdU_m2v (st : Storage C) (r : Name)
    (h : C.rootType r = some (.ref (.mapping .uint (.ref (.mapping .uint (.prim .uint))))))
    (x y : PrimTy.uint.Denote) :
    rdU st ((SRef.ofRoot r h).append (Path.key x (Path.key y Path.nil))) = m2 st r h x.val y.val := by
  simp only [m2, ukey_val]

/-- A write's landed value, read. -/
theorem rdU_of_find {st : Storage C} {r : SRef C (.prim .uint)} {x : PrimTy.uint.Denote}
    (h : st.find r = some (SVal.prim x)) : rdU st r = x.val := by
  simp only [rdU, h, Option.getD_some, SVal.view_prim]

theorem rdI_of_find {st : Storage C} {r : SRef C (.prim .int)} {x : PrimTy.int.Denote}
    (h : st.find r = some (SVal.prim x)) : rdI st r = x.val := by
  simp only [rdI, h, Option.getD_some, SVal.view_prim]

/-! ## Ranges -/

/-- Two `uint` values are equal when their integers are. -/
theorem uint_eq_iff (x y : PrimTy.uint.Denote) : x = y ↔ x.val = y.val := Subtype.ext_iff

theorem uint_mk_val (a : Int) (ha : PrimTy.uint.inRange a = true) :
    (⟨a, ha⟩ : PrimTy.uint.Denote).val = a := rfl

theorem uint_inRange_iff (a : Int) : PrimTy.uint.inRange a = true ↔
    0 ≤ a ∧ a < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
  simp only [PrimTy.inRange, decide_eq_true_eq]; exact Iff.rfl

theorem uint_range (x : PrimTy.uint.Denote) :
    0 ≤ x.val ∧ x.val < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
  have := x.2; simp only [PrimTy.inRange, decide_eq_true_eq] at this; exact this

theorem int_range (x : PrimTy.int.Denote) :
    -57896044618658097711785492504343953926634992332820282019728792003956564819968 ≤ x.val ∧
      x.val < 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by
  have := x.2; simp only [PrimTy.inRange, decide_eq_true_eq] at this; exact this

theorem rdU_range (st : Storage C) (r : SRef C (.prim .uint)) :
    0 ≤ rdU st r ∧ rdU st r < 115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
  uint_range _

theorem rdI_range (st : Storage C) (r : SRef C (.prim .int)) :
    -57896044618658097711785492504343953926634992332820282019728792003956564819968 ≤ rdI st r ∧
      rdI st r < 57896044618658097711785492504343953926634992332820282019728792003956564819968 :=
  int_range _

theorem m1_range (st : Storage C) (r : Name)
    (h : C.rootType r = some (.ref (.mapping .uint (.prim .uint)))) :
    ∀ a, 0 ≤ m1 st r h a ∧ m1 st r h a <
      115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
  fun _ => rdU_range _ _

theorem m2_range (st : Storage C) (r : Name)
    (h : C.rootType r = some (.ref (.mapping .uint (.ref (.mapping .uint (.prim .uint)))))) :
    ∀ a b, 0 ≤ m2 st r h a b ∧ m2 st r h a b <
      115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
  fun _ _ => rdU_range _ _

/-! ## Frames

A write's frame (`∀ q, diverges L q.labels → st'.find q = st.find q`, what
`sol_close_eval` names of every write) at each function a leaf reads. -/

/-- The frame shape `sol_close_eval` names. -/
abbrev Frame (L : List Semantics.Selector) (st' st : Storage C) : Prop :=
  ∀ {W : Ty} (q : SRef C W), Theory.diverges L q.labels = true → st'.find q = st.find q

theorem frame_rdU {L : List Semantics.Selector} {st' st : Storage C} (hf : Frame L st' st)
    (r : SRef C (.prim .uint)) (hd : Theory.diverges L r.labels = true) : rdU st' r = rdU st r := by
  simp only [rdU, hf r hd]

theorem frame_m1 {L : List Semantics.Selector} {st' st : Storage C} (hf : Frame L st' st)
    (r : Name) (h : C.rootType r = some (.ref (.mapping .uint (.prim .uint)))) :
    ∀ a (ha : PrimTy.uint.inRange a = true),
      Theory.diverges L [.root r, .key ⟨.uint, ⟨a, ha⟩⟩] = true → m1 st' r h a = m1 st r h a := by
  intro a ha hd
  simp only [← rdU_m1 _ r h a ha]
  refine frame_rdU hf _ ?_
  simpa only [CloseS.labels_append, CloseS.labels_ofRoot, Path.labels_key, Path.labels_nil,
    List.cons_append, List.nil_append] using hd

theorem frame_m2 {L : List Semantics.Selector} {st' st : Storage C} (hf : Frame L st' st)
    (r : Name)
    (h : C.rootType r = some (.ref (.mapping .uint (.ref (.mapping .uint (.prim .uint)))))) :
    ∀ a (ha : PrimTy.uint.inRange a = true) b (hb : PrimTy.uint.inRange b = true),
      Theory.diverges L [.root r, .key ⟨.uint, ⟨a, ha⟩⟩, .key ⟨.uint, ⟨b, hb⟩⟩] = true →
      m2 st' r h a b = m2 st r h a b := by
  intro a ha b hb hd
  simp only [← rdU_m2 _ r h a b ha hb]
  refine frame_rdU hf _ ?_
  simpa only [CloseS.labels_append, CloseS.labels_ofRoot, Path.labels_key, Path.labels_nil,
    List.cons_append, List.nil_append] using hd

/-- A root `uint` slot past a write whose frame diverges from it. -/
theorem frame_root {L : List Semantics.Selector} {st' st : Storage C} (hf : Frame L st' st)
    (r : Name) (h : C.rootType r = some (.prim .uint)) :
    Theory.diverges L [.root r] = true → rdU st' (SRef.ofRoot r h) = rdU st (SRef.ofRoot r h) := by
  intro hd
  refine frame_rdU hf _ ?_
  simpa only [CloseS.labels_ofRoot] using hd

/-! ## Constants a leaf mentions, read as integers -/

/-- The `uint` default (`delete`, an absent slot) is `0`. -/
theorem dflt_uint_val : (PrimTy.dflt .uint : PrimTy.uint.Denote).val = 0 := rfl

/-- The `int` default is `0`. -/
theorem dflt_int_val : (PrimTy.dflt .int : PrimTy.int.Denote).val = 0 := rfl

/-- `CloseS.uintOf n` read as an integer: `n` in range, `0` outside. -/
theorem uintOf_val_ite (n : Int) : (CloseS.uintOf n).val =
    if 0 ≤ n ∧ n < 115792089237316195423570985008687907853269984665640564039457584007913129639936
    then n else 0 := by
  unfold CloseS.uintOf
  by_cases h : PrimTy.uint.inRange n = true
  · rw [dif_pos h, if_pos ((uint_inRange_iff n).1 h)]
  · rw [dif_neg h, if_neg (fun h' => h ((uint_inRange_iff n).2 h'))]

end Solidity.LeafExport
