import Solidity.WordLevel.Words

/-!
# Word-level extension: array and mapping storage paths

Additive to the pilot (`Goals/WordLevel.lean`, unchanged): a fixed array, dynamic array or mapping
to a full-word primitive leaf (a `bool` takes a slot, as in the pilot; solc packs it), at slots
`base + i`, `keccak(base) + i`, `keccak(k . base)` (`physicalSlot`).  Under `Geometric` a leaf
reads and writes as its slot's word (the view checks no index); hashed slots separate under
`Hash.RegionsDisjoint`.  `FixedAt`/`DynAt`/`MapAt` (on a finite key list) relate intrinsic
`find`/`findLive`/`save` to slot words, failures included.  Out of scope: nesting, `push`/`pop`.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Solidity.Yul.Views
open Semantics (lookupBy setBy)

local notation "Pre" => Solidity.Storage.Pre

/-- Element `i` of a fixed array of full words at slot `base`. -/
def fixedSlot (base : Roadmap.Word) (i : Nat) : Roadmap.Word := toWord (base.val + i)

/-- Element `i` of a dynamic array whose length is at `base`: `keccak(base) + i`. -/
def dynSlot (H : Pre → Nat) (base : Roadmap.Word) (i : Nat) : Roadmap.Word :=
  physicalSlot H (.data (.root base.val) i)

/-- The value of key `k` of a mapping at `base`: `keccak(k . base)`. -/
def keySlot (H : Pre → Nat) (base k : Roadmap.Word) : Roadmap.Word :=
  physicalSlot H (.hash k.val (.root base.val) 0)

/-- The word a primitive mapping key is hashed as. -/
def keyWord (K : PrimTy) (k : K.Denote) : Roadmap.Word := toWord (PrimTy.word K k)

/-- The pre-image a dynamic array's data hashes. -/
def dataPre (base : Roadmap.Word) : Pre := .data base.val
/-- The pre-image a mapping's key hashes. -/
def keyPre (base k : Roadmap.Word) : Pre := .entry k.val base.val

theorem dynSlot_val (H : Pre → Nat) (base : Roadmap.Word) (i : Nat) :
    (dynSlot H base i).val = ((dynSlot H base 0).val + i) % 2 ^ 256 := by
  simp only [dynSlot, physicalSlot, Solidity.Storage.Loc.word, Nat.add_zero, Nat.mod_add_mod]

theorem dynSlot_eq (H : Pre → Nat) (base : Roadmap.Word) (i : Nat) :
    (dynSlot H base i).val = (H (dataPre base) + i) % 2 ^ 256 := by
  simp only [dynSlot, physicalSlot, Solidity.Storage.Loc.word, dataPre, Nat.mod_eq_of_lt base.isLt]

theorem keySlot_eq (H : Pre → Nat) (base k : Roadmap.Word) :
    (keySlot H base k).val = (H (keyPre base k) + 0) % 2 ^ 256 := by
  simp only [keySlot, physicalSlot, Solidity.Storage.Loc.word, keyPre, Nat.mod_eq_of_lt base.isLt]

/-- A path from a container to one of its full-word leaves. -/
inductive LeafPath where
  | fixed (n i : Nat)
  | dyn (i : Nat)
  | key (k : Roadmap.Word)

/-- **The leaf's location**, the view's own placement. -/
def LeafPath.loc (G : Geometry) (P : Params) (base : Roadmap.Word) (m : Phys) :
    LeafPath → Goals.Shrink.Loc
  | .fixed _ i => G.elem P (.scalar 32) ⟨.storage, base.val, 0⟩ i
  | .dyn i => G.elem P (.scalar 32) (G.data P ⟨.storage, base.val, 0⟩ m) i
  | .key k => G.key P ⟨.storage, base.val, 0⟩ k

/-- **The leaf's slot.** -/
def LeafPath.slot (H : Pre → Nat) (base : Roadmap.Word) : LeafPath → Roadmap.Word
  | .fixed _ i => fixedSlot base i
  | .dyn i => dynSlot H base i
  | .key k => keySlot H base k

/-! ## The view at a leaf and at a container -/

section geometric
variable {V : LayoutView} (hg : V.Geometric) (P : Params)

include hg in
theorem elem32 (base i : Nat) :
    V.geometry.elem P (.scalar 32) ⟨.storage, base, 0⟩ i = ⟨.storage, (toWord (base + i)).val, 0⟩ := by
  rw [hg.elem P .storage 32 base i (by decide) (by decide)]
  simp [Nat.mod_one]

include hg in
/-- **The leaf's location is its slot**, at offset `0`. -/
theorem LeafPath.loc_eq (base : Roadmap.Word) (m : Phys) :
    ∀ q : LeafPath, q.loc V.geometry P base m = ⟨.storage, (q.slot P.hash base).val, 0⟩
  | .fixed _ i => elem32 hg P base.val i
  | .dyn i => by
    simp only [LeafPath.loc, LeafPath.slot]
    rw [hg.data P .storage base.val m, if_neg (by decide), elem32 hg P, dynSlot_val P.hash base i]
    rfl
  | .key k => hg.key P .storage base.val k trivial

include hg in
/-- **A leaf reads as its slot's word and writes as its `saveSlot`**: no other
storage slot, no transient slot and no memory changes. -/
theorem LeafPath.access (base : Roadmap.Word) (m : Phys) (q : LeafPath) :
    V.geometry.read P (.scalar 32) (q.loc V.geometry P base m) m =
      some (.leaf (m.storage (q.slot P.hash base)).val) ∧
    ∀ v, v < 2 ^ 256 → V.geometry.write P (.scalar 32) (q.loc V.geometry P base m) (.leaf v) m =
      some (m.withStorage (saveSlot m.storage (q.slot P.hash base) (toWord v))) := by
  rw [q.loc_eq hg P base m, read32 hg P]
  exact ⟨rfl, fun v hv => write32 hg P _ v hv m⟩

/-- Element reads that are leaves make a sequence of leaves. -/
theorem readElems_leaves (G : Geometry) (l : Goals.Shrink.Loc) (m : Phys) (f : Nat → Nat)
    (h : ∀ j, G.read P (.scalar 32) (G.elem P (.scalar 32) l j) m = some (.leaf (f j))) :
    ∀ count i, G.readElems P (.scalar 32) l count i m =
      some ((List.range' i count).map fun j => .leaf (f j))
  | 0, _ => by simp only [Geometry.readElems, List.range'_zero, List.map_nil]
  | count + 1, i => by
    simp only [Geometry.readElems, h, readElems_leaves G l m f h count (i + 1), List.range'_succ,
      List.map_cons, Option.bind_eq_bind, Option.bind_some]
    rfl

include hg in
/-- **A fixed array reads as the words of its slots.** -/
theorem readFixed (base : Roadmap.Word) (n : Nat) (m : Phys) :
    V.geometry.read P (.fixedArray (.scalar 32) n) ⟨.storage, base.val, 0⟩ m =
      some (.node ((List.range n).map fun i => .leaf (m.storage (fixedSlot base i)).val)) := by
  simp only [Geometry.read, readElems_leaves P V.geometry _ m _
    (fun j => ((LeafPath.fixed n j).access hg P base m).1), List.range_eq_range']
  rfl

include hg in
/-- **A dynamic array reads as its length word's many words from `keccak(base)`.** -/
theorem readDyn (base : Roadmap.Word) (m : Phys) :
    V.geometry.read P (.dynArray (.scalar 32)) ⟨.storage, base.val, 0⟩ m =
      some (.node ((List.range (m.storage base).val).map
        fun i => .leaf (m.storage (dynSlot P.hash base i)).val)) := by
  have hl := (hg.length P .storage base.val 0 m).1
  simp only [if_neg (show Region.storage ≠ Region.memory by decide), Phys.slots, toWord_self] at hl
  simp only [Geometry.read, hl, readElems_leaves P V.geometry _ m _
    (fun j => ((LeafPath.dyn j).access hg P base m).1), List.range_eq_range']
  rfl

end geometric

/-- The view refuses a whole mapping write (solc: not assignable). -/
theorem write_mapping (G : Geometry) (P : Params) (v : Layout) (l : Goals.Shrink.Loc) (t : Tree)
    (m : Phys) : G.write P (.mapping v) l t m = none := by
  cases t <;> rfl

/-! ## Separation -/

theorem fixedSlot_inj {base : Roadmap.Word} {n i j : Nat} (hn : base.val + n ≤ 2 ^ 256)
    (hi : i < n) (hj : j < n) (h : fixedSlot base i = fixedSlot base j) : i = j := by
  have := toWord_inj (by omega) (by omega) h
  omega

/-- A dynamic array's elements are distinct slots, with no hash premise. -/
theorem dynSlot_inj (H : Pre → Nat) (base : Roadmap.Word) {i j : Nat}
    (hi : i < 2 ^ 256) (hj : j < 2 ^ 256) (h : dynSlot H base i = dynSlot H base j) : i = j := by
  have h' := congrArg Fin.val h
  rw [dynSlot_val, dynSlot_val H base j] at h'
  exact Solidity.Storage.Loc.off_eq_of_mod_eq (dynSlot H base 0).isLt hi hj h'

section hashSep
variable {H : Pre → Nat} {L R : Nat} {Ps : List Pre}
  (hH : ∀ p, H p < 2 ^ 256) (hL : L ≤ 2 ^ 256) (hR : R ≤ 2 ^ 256)
  (hRD : Hash.RegionsDisjoint (2 ^ 256) L H (List.range R) Ps)

include hH hL hR hRD in
/-- **A dynamic array's first `L` elements avoid the root slots** below `R`. -/
theorem dynSlot_ne_root (base : Roadmap.Word) (hp : dataPre base ∈ Ps) {i : Nat} (hi : i < L)
    (r : Roadmap.Word) (hr : r.val < R) : dynSlot H base i ≠ r := fun h => by
  have h' := congrArg Fin.val h
  rw [dynSlot_eq, ← Nat.mod_eq_of_lt r.isLt] at h'
  exact Solidity.Storage.Loc.hashed_ne_root hH hL hR hRD hp hi hr h'

include hH hL hR hRD in
/-- **A mapping's values avoid the root slots** below `R`. -/
theorem keySlot_ne_root (base k : Roadmap.Word) (hp : keyPre base k ∈ Ps) (hL0 : 0 < L)
    (r : Roadmap.Word) (hr : r.val < R) : keySlot H base k ≠ r := fun h => by
  have h' := congrArg Fin.val h
  rw [keySlot_eq, ← Nat.mod_eq_of_lt r.isLt] at h'
  exact Solidity.Storage.Loc.hashed_ne_root hH hL hR hRD hp hL0 hr h'

include hH hL hRD in
/-- **Two keys' values avoid each other.** -/
theorem keySlot_ne (base k k' : Roadmap.Word) (hp : keyPre base k ∈ Ps)
    (hp' : keyPre base k' ∈ Ps) (hne : k ≠ k') (hL0 : 0 < L) :
    keySlot H base k ≠ keySlot H base k' := fun h => by
  have h' := congrArg Fin.val h
  rw [keySlot_eq, keySlot_eq] at h'
  exact Solidity.Storage.Loc.hashed_ne_hashed hH hL hRD hp hp'
    (fun e => hne (Fin.ext (Solidity.Storage.Pre.entry.inj e).1)) hL0 hL0 h'

end hashSep

/-! ## Intrinsic leaf access and physical words -/

section intrinsic
variable {p : PrimTy} {st : SlotView} {slot : Nat → Roadmap.Word} {base : Roadmap.Word}
  {H : Pre → Nat} {n : Nat} {xs : List (SVal (.prim p))} {e : SVec (.prim p) n}
  {sh : SList (.prim p)} {K : PrimTy} {Ks : List K.Denote} {ms : SMap K (.prim p)}
  {d : SVal (.prim p)}

/-- The leaf a primitive value is stored as. -/
def leafOf (x : SVal (.prim p)) : Tree := .leaf (PrimTy.word p (SVal.prim! x))

/-- Primitive values whose words are in the slots `slot i`. -/
def WordsAt (st : SlotView) (slot : Nat → Roadmap.Word) (xs : List (SVal (.prim p))) : Prop :=
  ∀ i x, xs[i]? = some x → (st (slot i)).val = PrimTy.word p (SVal.prim! x)

/-- The slots of the values read as the values' leaves. -/
theorem WordsAt.leaves (h : WordsAt st slot xs) :
    (List.range xs.length).map (fun i => Tree.leaf (st (slot i)).val) = xs.map leafOf := by
  apply List.ext_getElem (by simp)
  intro i h1 _
  simp only [List.getElem_map, List.getElem_range, leafOf]
  rw [h i _ (List.getElem?_eq_getElem (by simpa using h1))]

/-- **Untouched storage**: a slot outside the values' slots may be written. -/
theorem WordsAt.saveSlot_ne (h : WordsAt st slot xs) (s w : Roadmap.Word)
    (hs : ∀ j, j < xs.length → slot j ≠ s) : WordsAt (saveSlot st s w) slot xs := by
  intro j x hj
  simp only [saveSlot, if_neg (hs j (List.getElem?_eq_some_iff.mp hj).1)]
  exact h j x hj

/-- **Writing one value's slot** relates the values with it replaced, if index slots are distinct. -/
theorem WordsAt.set (h : WordsAt st slot xs) (i : Nat) (y : SVal (.prim p))
    (hinj : ∀ j, j < xs.length → slot j = slot i → j = i) :
    WordsAt (saveSlot st (slot i) (toWord (PrimTy.word p (SVal.prim! y)))) slot (xs.set i y) := by
  intro j x hj
  rw [List.getElem?_set] at hj
  by_cases e : i = j
  · subst e
    by_cases hi : i < xs.length
    · simp only [hi, if_true, Option.some.injEq] at hj
      subst hj
      rw [find_saveSlot, toWord_val (PrimTy.word_lt p _)]
    · simp [hi] at hj
  · simp only [e, if_false] at hj
    have hne : slot j ≠ slot i := fun c =>
      e (hinj j (List.getElem?_eq_some_iff.mp hj).1 c).symm
    simp only [saveSlot, if_neg hne]
    exact h j x hj

/-! ### Fixed arrays -/

theorem find_fixed {E : Ty} (e : SVec E n) (i : PrimTy.uint.Denote) :
    (SVal.fixed e).find (.atF i .nil) = e.toList[i.1.toNat]? := by
  rw [SVal.find_atF]; cases e.toList[i.1.toNat]? <;> rfl

theorem save_fixed {E : Ty} (e : SVec E n) (i : PrimTy.uint.Denote) (y : SVal E) :
    (SVal.fixed e).save (.atF i .nil) y =
      if i.1.toNat < n then some (.fixed (e.set i.1.toNat y)) else none := by
  rw [SVal.save_eq_saveM]; simp only [SVal.saveM]
  by_cases hi : i.1.toNat < n
  · have : i.1.toNat < e.toList.length := by rw [SVec.length_toList]; exact hi
    simp only [List.getElem?_eq_getElem this, hi, if_true]
    rfl
  · have : e.toList.length ≤ i.1.toNat := by rw [SVec.length_toList]; omega
    simp only [List.getElem?_eq_none this, hi, if_false]

/-- **A fixed array of primitives at `base`**: element `i` is the word of slot `base + i`. -/
def FixedAt (st : SlotView) (base : Roadmap.Word) {n : Nat} (e : SVec (.prim p) n) : Prop :=
  WordsAt st (fixedSlot base) e.toList

/-- **A fixed-array read**: an element is found exactly below the length, as its slot's word. -/
theorem FixedAt.find (h : FixedAt st base e) (i : PrimTy.uint.Denote) {x : SVal (.prim p)}
    (hx : (SVal.fixed e).find (.atF i .nil) = some x) :
    i.1.toNat < n ∧ (st (fixedSlot base i.1.toNat)).val = PrimTy.word p (SVal.prim! x) := by
  rw [find_fixed] at hx
  exact ⟨SVec.length_toList e ▸ (List.getElem?_eq_some_iff.mp hx).1, h _ x hx⟩

/-- **A fixed-array write**: a save lands exactly below the length, as a relation-keeping `saveSlot`. -/
theorem FixedAt.save (h : FixedAt st base e) (hn : base.val + n ≤ 2 ^ 256) (i : PrimTy.uint.Denote)
    (y : SVal (.prim p)) {v' : SVal (.ref (.fixed (.prim p) n))}
    (hs : (SVal.fixed e).save (.atF i .nil) y = some v') :
    i.1.toNat < n ∧ v' = .fixed (e.set i.1.toNat y) ∧
      FixedAt (saveSlot st (fixedSlot base i.1.toNat) (toWord (PrimTy.word p (SVal.prim! y))))
        base (e.set i.1.toNat y) := by
  rw [save_fixed] at hs
  by_cases hi : i.1.toNat < n
  · simp only [hi, if_true, Option.some.injEq] at hs
    refine ⟨hi, hs.symm, ?_⟩
    unfold FixedAt
    rw [SVec.toList_set]
    exact h.set _ y fun j hj c => fixedSlot_inj hn (SVec.length_toList e ▸ hj) hi c
  · simp [hi] at hs

/-- **A fixed array reads through the view as its elements' leaves.** -/
theorem FixedAt.read {V : LayoutView} (hg : V.Geometric) (P : Params) {m : Phys}
    (h : FixedAt m.storage base e) :
    V.geometry.read P (.fixedArray (.scalar 32) n) ⟨.storage, base.val, 0⟩ m =
      some (.node (e.toList.map leafOf)) := by
  rw [readFixed hg P, ← h.leaves, SVec.length_toList]

/-! ### Dynamic arrays -/

theorem find_dyn {E : Ty} (e : SVec E n) (sh : SList E) (hn : n < 2 ^ 256)
    (i : PrimTy.uint.Denote) :
    (SVal.array e sh hn).find (.at i .nil) = (e.toList ++ sh.toList)[i.1.toNat]? := by
  rw [SVal.find_at]; cases (e.toList ++ sh.toList)[i.1.toNat]? <;> rfl

theorem findLive_dyn {E : Ty} (e : SVec E n) (sh : SList E) (hn : n < 2 ^ 256)
    (i : PrimTy.uint.Denote) :
    (SVal.array e sh hn).findLive (.at i .nil) = e.toList[i.1.toNat]? := by
  rw [SVal.findLive_eq_findLiveM]; simp only [SVal.findLiveM]; cases e.toList[i.1.toNat]? <;> rfl

theorem save_dyn {E : Ty} (e : SVec E n) (sh : SList E) (hn : n < 2 ^ 256)
    (i : PrimTy.uint.Denote) (y : SVal E) :
    (SVal.array e sh hn).save (.at i .nil) y =
      if i.1.toNat < (e.toList ++ sh.toList).length then
        some (.array (SVec.ofList (((e.toList ++ sh.toList).set i.1.toNat y).take n))
          (.ofList (((e.toList ++ sh.toList).set i.1.toNat y).drop n)) (SVal.take_lt_bound _ hn))
      else none := by
  rw [SVal.save_eq_saveM]; simp only [SVal.saveM]
  by_cases hi : i.1.toNat < (e.toList ++ sh.toList).length
  · simp only [List.getElem?_eq_getElem hi, hi, if_true]
    rfl
  · simp only [List.getElem?_eq_none (Nat.le_of_not_lt hi), hi, if_false]

/-- **A dynamic array of primitives at `base`**: the slot holds the length,
`keccak(base) + i` the word of element `i`, live or past the end (the slots
`pop` leaves, `SVal.array`'s shadow). -/
def DynAt (st : SlotView) (H : Pre → Nat) (base : Roadmap.Word) {n : Nat}
    (e : SVec (.prim p) n) (sh : SList (.prim p)) : Prop :=
  (st base).val = n ∧ WordsAt st (dynSlot H base) (e.toList ++ sh.toList)

/-- **A dynamic-array read**: `findLive` fails exactly at or past the length
word, and an element `findLive` or `find` finds is its slot's word. -/
theorem DynAt.find (h : DynAt st H base e sh) (hn : n < 2 ^ 256)
    (i : PrimTy.uint.Denote) :
    ((SVal.array e sh hn).findLive (.at i .nil) = none ↔ (st base).val ≤ i.1.toNat) ∧
      ∀ x, ((SVal.array e sh hn).findLive (.at i .nil) = some x ∨
          (SVal.array e sh hn).find (.at i .nil) = some x) →
        (st (dynSlot H base i.1.toNat)).val = PrimTy.word p (SVal.prim! x) := by
  rw [findLive_dyn, find_dyn, List.getElem?_eq_none_iff, SVec.length_toList, h.1]
  refine ⟨Iff.rfl, fun x hx => h.2 _ x ?_⟩
  rcases hx with hx | hx
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1, hx]
  · exact hx

/-- **A dynamic-array write**: a save that lands writes its index's slot and
keeps the relation, the length slot untouched, when the slots fit below
`2 ^ 256` and the element's slot is not the length slot (`dynSlot_ne_root`). -/
theorem DynAt.save (h : DynAt st H base e sh) (hn : n < 2 ^ 256)
    (hlen : (e.toList ++ sh.toList).length ≤ 2 ^ 256) (i : PrimTy.uint.Denote)
    (hsep : dynSlot H base i.1.toNat ≠ base) (y : SVal (.prim p))
    {v' : SVal (.ref (.array (.prim p)))} (hs : (SVal.array e sh hn).save (.at i .nil) y = some v') :
    ∃ (n' : Nat) (e' : SVec (.prim p) n') (sh' : SList (.prim p)) (hn' : n' < 2 ^ 256),
      v' = .array e' sh' hn' ∧ n' = n ∧
      DynAt (saveSlot st (dynSlot H base i.1.toNat) (toWord (PrimTy.word p (SVal.prim! y))))
        H base e' sh' := by
  rw [save_dyn] at hs
  by_cases hi : i.1.toNat < (e.toList ++ sh.toList).length
  · simp only [hi, if_true, Option.some.injEq] at hs
    have hn' : (((e.toList ++ sh.toList).set i.1.toNat y).take n).length = n := by
      simp only [List.length_take, List.length_set, List.length_append, SVec.length_toList]; omega
    refine ⟨_, _, _, _, hs.symm, hn', ⟨?_, ?_⟩⟩
    · simp only [saveSlot, if_neg (Ne.symm hsep), h.1, hn']
    · rw [SVec.toList_ofList, SList.toList_ofList, List.take_append_drop]
      exact h.2.set _ y fun j hj c => dynSlot_inj H base (by omega) (by omega) c
  · rw [if_neg hi] at hs
    cases hs

/-- **A dynamic array reads through the view as its live elements' leaves.** -/
theorem DynAt.read {V : LayoutView} (hg : V.Geometric) (P : Params) {m : Phys}
    (h : DynAt m.storage P.hash base e sh) :
    V.geometry.read P (.dynArray (.scalar 32)) ⟨.storage, base.val, 0⟩ m =
      some (.node (e.toList.map leafOf)) := by
  have h2 : WordsAt m.storage (dynSlot P.hash base) e.toList := fun i x hx =>
    h.2 i x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1, hx])
  rw [readDyn hg P, h.1, ← h2.leaves, SVec.length_toList]

/-! ### Mappings -/

/-- The value of a key: its entry, else the mapping's default. -/
def mapGet {K : PrimTy} {U : Ty} (m : SMap K U) (d : SVal U) (k : K.Denote) : SVal U :=
  (lookupBy k m.toList).getD d

theorem find_map {K : PrimTy} {U : Ty} (m : SMap K U) (d : SVal U) (k : K.Denote) :
    (SVal.map m d).find (.key k .nil) = some (mapGet m d k) := by
  rw [SVal.find_key, mapGet]; cases lookupBy k m.toList <;> rfl

theorem save_map {K : PrimTy} {U : Ty} (m : SMap K U) (d : SVal U) (k : K.Denote) (y : SVal U) :
    (SVal.map m d).save (.key k .nil) y = some (.map (.ofList (setBy k y m.toList)) d) := by
  rw [SVal.save_eq_saveM]; simp only [SVal.saveM]
  cases lookupBy k m.toList <;> rfl

/-- **A mapping to primitives at `base`, on the keys `Ks`**: each key's value
(entry or default) is the word of its slot. -/
def MapAt {K : PrimTy} (Ks : List K.Denote) (st : SlotView) (H : Pre → Nat) (base : Roadmap.Word)
    (m : SMap K (.prim p)) (d : SVal (.prim p)) : Prop :=
  ∀ k ∈ Ks, (st (keySlot H base (keyWord K k))).val = PrimTy.word p (SVal.prim! (mapGet m d k))

/-- **A mapping read**: the value found at a related key (never a failure)
is its slot's word. -/
theorem MapAt.find (h : MapAt Ks st H base ms d) {k : K.Denote} (hk : k ∈ Ks) :
    ∃ x, (SVal.map ms d).find (.key k .nil) = some x ∧
      (st (keySlot H base (keyWord K k))).val = PrimTy.word p (SVal.prim! x) :=
  ⟨_, find_map ms d k, h k hk⟩

/-- **A mapping write**: the save always lands, writes the key's slot and
keeps the relation on `k :: Ks`, when the other related keys' slots differ
from it (`keySlot_ne` under `RegionsDisjoint`). -/
theorem MapAt.save (h : MapAt Ks st H base ms d) (k : K.Denote) (y : SVal (.prim p))
    (hsep : ∀ k' ∈ Ks, k' ≠ k → keySlot H base (keyWord K k') ≠ keySlot H base (keyWord K k)) :
    (SVal.map ms d).save (.key k .nil) y = some (.map (.ofList (setBy k y ms.toList)) d) ∧
      MapAt (k :: Ks) (saveSlot st (keySlot H base (keyWord K k))
        (toWord (PrimTy.word p (SVal.prim! y)))) H base (.ofList (setBy k y ms.toList)) d := by
  refine ⟨save_map ms d k y, fun k' hk' => ?_⟩
  simp only [mapGet, SMap.toList_ofList]
  by_cases e : k' = k
  · subst e
    rw [Semantics.lookupBy_setBy_self, find_saveSlot, toWord_val (PrimTy.word_lt p _)]
    rfl
  · have hk : k' ∈ Ks := by simpa [e] using hk'
    rw [Semantics.lookupBy_setBy_ne e, saveSlot, if_neg (hsep k' hk e)]
    exact h k' hk

/-- **A mapping untouched**: a slot no related key's slot is may be written. -/
theorem MapAt.saveSlot_ne (h : MapAt Ks st H base ms d) (s w : Roadmap.Word)
    (hs : ∀ k ∈ Ks, keySlot H base (keyWord K k) ≠ s) :
    MapAt Ks (saveSlot st s w) H base ms d := fun k hk => by
  simp only [saveSlot, if_neg (hs k hk)]
  exact h k hk

end intrinsic

end Solidity.WordLevel
