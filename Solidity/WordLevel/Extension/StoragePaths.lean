import Solidity.WordLevel.Words

/-!
# Word-level extension: array and mapping storage paths

An additive extension of the word-level pilot (`Goals/WordLevel.lean`):
storage paths through one fixed array, dynamic array or mapping to a
primitive leaf, as the pilot lays a primitive out (one full word,
`.scalar 32`, `PrimTy.word`).  The pilot's definitions, theorems and its
`Frag` are unchanged; these lemmas are inputs to a later composition.

* **Slots** (`fixedSlot`, `dynSlot`, `keySlot`): the physical slot of a leaf,
  through `Storage.Loc` and `physicalSlot` (`Storage/HashedLayout.lean`):
  element `i` of a fixed array at `base` is `base + i`, of a dynamic array
  `keccak(base) + i`, the value of key `k` of a mapping `keccak(k . base)`.
* **The view** (`LeafPath.loc`): a leaf's location is the view's own
  placement (`Geometry.elem`, `.data`, `.key`); under
  `Shrink.LayoutView.Geometric` it is the slot's word at offset `0`, and the
  view reads and writes it as the slot's word (`LeafPath.read`,
  `LeafPath.write`), touching no other slot (`LeafPath.write_frame`).  A whole
  container reads as the words of its slots (`readFixed`, `readDyn`,
  `readMap`).
* **Separation**: elements of a fixed array that fits below `2 ^ 256` and of
  a dynamic array occupy distinct slots with no hash premise; a dynamic
  array's data and a mapping's values avoid the root slots, and two keys'
  values avoid each other, under the hashed layout's own separation premise
  (`Hash.RegionsDisjoint`), never postulated.
* **Intrinsic and physical access** (`FixedAt`, `DynAt`, `MapAt`): a
  container's typed value (`SVal`, its intrinsic `find`/`findLive`/`save`)
  is related to the words of its slots; a typed read at an index or key is
  the word of the slot, a typed write is the slot's `saveSlot`, and the
  relation is kept.  Failure matches: an index past the elements finds and
  saves nothing, a checked dynamic index past the length slot finds nothing
  live, and the view refuses a whole mapping write and a fixed-array write of
  the wrong length.

Out of scope here: nested containers (an array of structs, a mapping of
arrays), packed narrow leaves, `push`/`pop`, and relating these paths to
`Semantics/Run.lean`.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Solidity.Yul.Views
open Semantics (lookupBy setBy)

/-! ## Physical slots of leaves -/

/-- The slot of element `i` of a fixed array of full words at slot `base`. -/
def fixedSlot (base : Roadmap.Word) (i : Nat) : Roadmap.Word := toWord (base.val + i)

/-- The slot of element `i` of a dynamic array whose length is at slot
`base`: `keccak(base) + i` (`Storage.Loc.data`). -/
def dynSlot (H : Solidity.Storage.Pre → Nat) (base : Roadmap.Word) (i : Nat) : Roadmap.Word :=
  physicalSlot H (.data (.root base.val) i)

/-- The slot of the value of key `k` of a mapping at slot `base`:
`keccak(k . base)` (`Storage.Loc.hash`). -/
def keySlot (H : Solidity.Storage.Pre → Nat) (base k : Roadmap.Word) : Roadmap.Word :=
  physicalSlot H (.hash k.val (.root base.val) 0)

/-- The word a mapping key of a primitive key type is hashed as. -/
def keyWord (K : PrimTy) (k : K.Denote) : Roadmap.Word := toWord (PrimTy.word K k)

/-- A path from a container at a slot to one of its full-word leaves. -/
inductive LeafPath where
  /-- Element `i` of a fixed array of `n` full words. -/
  | fixed (n i : Nat)
  /-- Element `i` of a dynamic array of full words. -/
  | dyn (i : Nat)
  /-- The value of key `k` of a mapping to full words. -/
  | key (k : Roadmap.Word)

/-- The container's layout. -/
def LeafPath.layout : LeafPath → Layout
  | .fixed n _ => .fixedArray (.scalar 32) n
  | .dyn _ => .dynArray (.scalar 32)
  | .key _ => .mapping (.scalar 32)

/-- **The leaf's location**, the view's own placement: the element of the
array (after its data pointer when dynamic), the value of the key. -/
def LeafPath.loc (G : Geometry) (P : Params) (base : Roadmap.Word) (m : Phys) :
    LeafPath → Goals.Shrink.Loc
  | .fixed _ i => G.elem P (.scalar 32) ⟨.storage, base.val, 0⟩ i
  | .dyn i => G.elem P (.scalar 32) (G.data P ⟨.storage, base.val, 0⟩ m) i
  | .key k => G.key P ⟨.storage, base.val, 0⟩ k

/-- **The leaf's slot.** -/
def LeafPath.slot (H : Solidity.Storage.Pre → Nat) (base : Roadmap.Word) : LeafPath → Roadmap.Word
  | .fixed _ i => fixedSlot base i
  | .dyn i => dynSlot H base i
  | .key k => keySlot H base k

/-- The bound a checked access tests: the static length, the length word in
the container's slot; a mapping has none. -/
def LeafPath.InBounds (st : SlotView) (base : Roadmap.Word) : LeafPath → Prop
  | .fixed n i => i < n
  | .dyn i => i < (st base).val
  | .key _ => True

/-- The slot of a dynamic array's element is `keccak(base)` plus the index,
modulo `2 ^ 256`. -/
theorem dynSlot_val (H : Solidity.Storage.Pre → Nat) (base : Roadmap.Word) (i : Nat) :
    (dynSlot H base i).val = ((dynSlot H base 0).val + i) % 2 ^ 256 := by
  simp only [dynSlot, physicalSlot, Solidity.Storage.Loc.word, Nat.add_zero, Nat.mod_add_mod]

/-! ## The view at a leaf -/

section geometric
variable {V : LayoutView} (hg : V.Geometric) (P : Params)

include hg in
/-- A fixed array's element `i` is at slot `base + i`, offset `0`. -/
theorem elem32 (base : Nat) (i : Nat) :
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
/-- **A leaf read is the slot's word.** -/
theorem LeafPath.read (base : Roadmap.Word) (m : Phys) (q : LeafPath) :
    V.geometry.read P (.scalar 32) (q.loc V.geometry P base m) m =
      some (.leaf (m.storage (q.slot P.hash base)).val) := by
  rw [q.loc_eq hg P base m, read32 hg P]

include hg in
/-- **A leaf write is the slot's `saveSlot`.** -/
theorem LeafPath.write (base : Roadmap.Word) (m : Phys) (q : LeafPath) (v : Nat)
    (hv : v < 2 ^ 256) :
    V.geometry.write P (.scalar 32) (q.loc V.geometry P base m) (.leaf v) m =
      some (m.withStorage (saveSlot m.storage (q.slot P.hash base) (toWord v))) := by
  rw [q.loc_eq hg P base m, write32 hg P _ v hv]

include hg in
/-- **A leaf write touches no other storage slot**, no transient slot and no
memory. -/
theorem LeafPath.write_frame (base : Roadmap.Word) (m m' : Phys) (q : LeafPath) (v : Nat)
    (hv : v < 2 ^ 256)
    (h : V.geometry.write P (.scalar 32) (q.loc V.geometry P base m) (.leaf v) m = some m') :
    (∀ s, s ≠ q.slot P.hash base → m'.storage s = m.storage s) ∧
      m'.storage (q.slot P.hash base) = toWord v ∧
      m'.transient = m.transient ∧ m'.memory = m.memory := by
  rw [q.write hg P base m v hv] at h
  cases h
  refine ⟨fun s hs => ?_, find_saveSlot _ _ _, rfl, rfl⟩
  simp only [Phys.withStorage, saveSlot, if_neg hs]

include hg in
/-- A leaf's location does not depend on the machine (a dynamic array's data
pointer is the hash of its slot, not a stored word). -/
theorem LeafPath.loc_indep (base : Roadmap.Word) (m m' : Phys) (q : LeafPath) :
    q.loc V.geometry P base m = q.loc V.geometry P base m' := by
  rw [q.loc_eq hg P base m, q.loc_eq hg P base m']

/-! ## Whole containers -/

/-- Elements `i, …, i + count - 1` of a sequence whose element reads are
leaves read as those leaves. -/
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
  have h := readElems_leaves P V.geometry ⟨.storage, base.val, 0⟩ m
    (fun i => (m.storage (fixedSlot base i)).val)
    (fun j => (LeafPath.fixed n j).read hg P base m)
  simp only [Geometry.read, h, List.range_eq_range']
  rfl

include hg in
/-- **A dynamic array reads as its length word's many words from `keccak(base)`.** -/
theorem readDyn (base : Roadmap.Word) (m : Phys) :
    V.geometry.read P (.dynArray (.scalar 32)) ⟨.storage, base.val, 0⟩ m =
      some (.node ((List.range (m.storage base).val).map
        fun i => .leaf (m.storage (dynSlot P.hash base i)).val)) := by
  have h := readElems_leaves P V.geometry (V.geometry.data P ⟨.storage, base.val, 0⟩ m) m
    (fun i => (m.storage (dynSlot P.hash base i)).val)
    (fun j => (LeafPath.dyn j).read hg P base m)
  have hl := (hg.length P .storage base.val 0 m).1
  simp only [if_neg (show Region.storage ≠ Region.memory by decide), Phys.slots, toWord_self] at hl
  simp only [Geometry.read, hl, h, List.range_eq_range']
  rfl

include hg in
/-- **A mapping reads, at every key, as the word of the key's slot.** -/
theorem readMap (base : Roadmap.Word) (m : Phys) :
    V.geometry.read P (.mapping (.scalar 32)) ⟨.storage, base.val, 0⟩ m =
      some (.keyed fun k => some (.leaf (m.storage (keySlot P.hash base k)).val)) := by
  simp only [Geometry.read]
  congr 2
  funext k
  have := (LeafPath.key k).read hg P base m
  simp only [LeafPath.loc, LeafPath.slot, Geometry.read] at this
  exact this

end geometric

/-! ## Refused writes -/

/-- The view refuses to write a whole mapping (solc: not assignable). -/
theorem write_mapping (G : Geometry) (P : Params) (v : Layout) (l : Goals.Shrink.Loc) (t : Tree)
    (m : Phys) : G.write P (.mapping v) l t m = none := by
  cases t <;> rfl

/-- The view refuses a fixed-array write of the wrong length. -/
theorem write_fixed_length (G : Geometry) (P : Params) (e : Layout) (n : Nat)
    (l : Goals.Shrink.Loc) (xs : List Tree) (m : Phys) (h : xs.length ≠ n) :
    G.write P (.fixedArray e n) l (.node xs) m = none := by
  simp only [Geometry.write, h, false_and, if_false]

/-! ## Separation -/

/-- Elements of a fixed array that fits below `2 ^ 256` slots occupy distinct slots. -/
theorem fixedSlot_inj {base : Roadmap.Word} {n i j : Nat} (hn : base.val + n ≤ 2 ^ 256)
    (hi : i < n) (hj : j < n) (h : fixedSlot base i = fixedSlot base j) : i = j := by
  have := toWord_inj (by omega) (by omega) h
  omega

/-- Elements of a dynamic array occupy distinct slots, below `2 ^ 256`
elements, with no hash premise. -/
theorem dynSlot_inj (H : Solidity.Storage.Pre → Nat) (base : Roadmap.Word) {i j : Nat}
    (hi : i < 2 ^ 256) (hj : j < 2 ^ 256) (h : dynSlot H base i = dynSlot H base j) : i = j := by
  have h' := congrArg Fin.val h
  rw [dynSlot_val, dynSlot_val H base j] at h'
  exact Solidity.Storage.Loc.off_eq_of_mod_eq (dynSlot H base 0).isLt hi hj h'

/-- The pre-image a dynamic array's data is hashed from. -/
def dataPre (base : Roadmap.Word) : Solidity.Storage.Pre := .data base.val

/-- The pre-image a mapping's key is hashed from. -/
def keyPre (base k : Roadmap.Word) : Solidity.Storage.Pre := .entry k.val base.val

theorem dynSlot_eq (H : Solidity.Storage.Pre → Nat) (base : Roadmap.Word) (i : Nat) :
    (dynSlot H base i).val = (H (dataPre base) + i) % 2 ^ 256 := by
  simp only [dynSlot, physicalSlot, Solidity.Storage.Loc.word, dataPre, Nat.mod_eq_of_lt base.isLt]

theorem keySlot_eq (H : Solidity.Storage.Pre → Nat) (base k : Roadmap.Word) :
    (keySlot H base k).val = (H (keyPre base k) + 0) % 2 ^ 256 := by
  simp only [keySlot, physicalSlot, Solidity.Storage.Loc.word, keyPre, Nat.mod_eq_of_lt base.isLt]

section hashSep
variable {H : Solidity.Storage.Pre → Nat} {L R : Nat} {Ps : List Solidity.Storage.Pre}
  (hH : ∀ p, H p < 2 ^ 256) (hL : L ≤ 2 ^ 256) (hR : R ≤ 2 ^ 256)
  (hRD : Hash.RegionsDisjoint (2 ^ 256) L H (List.range R) Ps)

include hH hL hR hRD in
/-- **A dynamic array's data avoids the root slots** below `R`, for its first
`L` elements, under the hashed layout's separation premise. -/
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

include hH hL hRD in
/-- **A mapping's values avoid a dynamic array's data**, for its first `L`
elements. -/
theorem keySlot_ne_dynSlot (base k base' : Roadmap.Word) (hp : keyPre base k ∈ Ps)
    (hp' : dataPre base' ∈ Ps) (hL0 : 0 < L) {i : Nat} (hi : i < L) :
    keySlot H base k ≠ dynSlot H base' i := fun h => by
  have h' := congrArg Fin.val h
  rw [keySlot_eq, dynSlot_eq] at h'
  exact Solidity.Storage.Loc.hashed_ne_hashed hH hL hRD hp hp' (fun e => by cases e) hL0 hi h'

end hashSep

/-! ## Intrinsic leaf access and physical words -/

section intrinsic
variable {p : PrimTy}

/-- Primitive values whose words are in the slots `slot i`, one per index. -/
def WordsAt (st : SlotView) (slot : Nat → Roadmap.Word) (xs : List (SVal (.prim p))) : Prop :=
  ∀ i x, xs[i]? = some x → (st (slot i)).val = PrimTy.word p (SVal.prim! x)

/-- A slot outside the values' slots may be written. -/
theorem WordsAt.saveSlot_ne {st : SlotView} {slot : Nat → Roadmap.Word}
    {xs : List (SVal (.prim p))} (h : WordsAt st slot xs) (s w : Roadmap.Word)
    (hs : ∀ j, j < xs.length → slot j ≠ s) : WordsAt (saveSlot st s w) slot xs := by
  intro j x hj
  have hlt : j < xs.length := (List.getElem?_eq_some_iff.mp hj).1
  simp only [saveSlot, if_neg (hs j hlt)]
  exact h j x hj

/-- **Writing one value's slot**: the values with that one replaced, when the
slots of distinct indices are distinct. -/
theorem WordsAt.set {st : SlotView} {slot : Nat → Roadmap.Word} {xs : List (SVal (.prim p))}
    (h : WordsAt st slot xs) (i : Nat) (y : SVal (.prim p))
    (hinj : ∀ j, j < xs.length → slot j = slot i → j = i) :
    WordsAt (saveSlot st (slot i) (toWord (PrimTy.word p (SVal.prim! y)))) slot (xs.set i y) := by
  intro j x hj
  rw [List.getElem?_set] at hj
  by_cases e : i = j
  · subst e
    have hi : i < xs.length := by
      by_cases hi : i < xs.length
      · exact hi
      · simp [hi] at hj
    simp only [hi, if_true, Option.some.injEq] at hj
    subst hj
    rw [find_saveSlot, toWord_val (PrimTy.word_lt p _)]
  · simp only [e, if_false] at hj
    have hlt : j < xs.length := (List.getElem?_eq_some_iff.mp hj).1
    have hne : slot j ≠ slot i := fun c => e (hinj j hlt c).symm
    simp only [saveSlot, if_neg hne]
    exact h j x hj

/-! ### Fixed arrays -/

theorem find_fixed {E : Ty} {n : Nat} (e : SVec E n) (i : PrimTy.uint.Denote) :
    (SVal.fixed e).find (.atF i .nil) = e.toList[i.1.toNat]? := by
  rw [SVal.find_atF]
  cases e.toList[i.1.toNat]? <;> rfl

theorem save_fixed {E : Ty} {n : Nat} (e : SVec E n) (i : PrimTy.uint.Denote) (y : SVal E) :
    (SVal.fixed e).save (.atF i .nil) y =
      if i.1.toNat < n then some (.fixed (e.set i.1.toNat y)) else none := by
  rw [SVal.save_eq_saveM]
  simp only [SVal.saveM]
  by_cases hi : i.1.toNat < n
  · have : i.1.toNat < e.toList.length := by rw [SVec.length_toList]; exact hi
    simp only [List.getElem?_eq_getElem this, hi, if_true]
    rfl
  · have : e.toList.length ≤ i.1.toNat := by rw [SVec.length_toList]; omega
    simp only [List.getElem?_eq_none this, hi, if_false]

/-- **A fixed array of primitives at slot `base`**: element `i` is the word
of slot `base + i`. -/
def FixedAt (st : SlotView) (base : Roadmap.Word) {n : Nat} (e : SVec (.prim p) n) : Prop :=
  WordsAt st (fixedSlot base) e.toList

/-- **A fixed-array read**: an element found at an index is the word of its slot. -/
theorem FixedAt.find {st : SlotView} {base : Roadmap.Word} {n : Nat} {e : SVec (.prim p) n}
    (h : FixedAt st base e) (i : PrimTy.uint.Denote) {x : SVal (.prim p)}
    (hx : (SVal.fixed e).find (.atF i .nil) = some x) :
    (st (fixedSlot base i.1.toNat)).val = PrimTy.word p (SVal.prim! x) :=
  h _ x (by rw [← find_fixed]; exact hx)

/-- A fixed-array index finds an element exactly below the length. -/
theorem find_fixed_isSome {E : Ty} {n : Nat} (e : SVec E n) (i : PrimTy.uint.Denote) :
    ((SVal.fixed e).find (.atF i .nil)).isSome ↔ i.1.toNat < n := by
  rw [find_fixed]
  have hl := SVec.length_toList e
  constructor
  · intro h'
    rw [← hl]
    exact Nat.lt_of_not_le fun c => by simp [List.getElem?_eq_none c] at h'
  · intro h'
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

/-- **A fixed-array write**: the save at an index succeeds exactly below the
length, and the slot's `saveSlot` keeps the relation. -/
theorem FixedAt.save {st : SlotView} {base : Roadmap.Word} {n : Nat} {e : SVec (.prim p) n}
    (h : FixedAt st base e) (hn : base.val + n ≤ 2 ^ 256) (i : PrimTy.uint.Denote)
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
    refine h.set _ y fun j hj c => fixedSlot_inj hn ?_ hi c
    rwa [SVec.length_toList] at hj
  · simp [hi] at hs

/-! ### Dynamic arrays -/

theorem find_dyn {E : Ty} {n : Nat} (e : SVec E n) (sh : SList E) (hn : n < 2 ^ 256)
    (i : PrimTy.uint.Denote) :
    (SVal.array e sh hn).find (.at i .nil) = (e.toList ++ sh.toList)[i.1.toNat]? := by
  rw [SVal.find_at]
  cases (e.toList ++ sh.toList)[i.1.toNat]? <;> rfl

theorem findLive_dyn {E : Ty} {n : Nat} (e : SVec E n) (sh : SList E) (hn : n < 2 ^ 256)
    (i : PrimTy.uint.Denote) :
    (SVal.array e sh hn).findLive (.at i .nil) = e.toList[i.1.toNat]? := by
  rw [SVal.findLive_eq_findLiveM]
  simp only [SVal.findLiveM]
  cases e.toList[i.1.toNat]? <;> rfl

theorem save_dyn {E : Ty} {n : Nat} (e : SVec E n) (sh : SList E) (hn : n < 2 ^ 256)
    (i : PrimTy.uint.Denote) (y : SVal E) :
    (SVal.array e sh hn).save (.at i .nil) y =
      if i.1.toNat < (e.toList ++ sh.toList).length then
        some (.array (SVec.ofList (((e.toList ++ sh.toList).set i.1.toNat y).take n))
          (.ofList (((e.toList ++ sh.toList).set i.1.toNat y).drop n))
          (SVal.take_lt_bound _ hn))
      else none := by
  rw [SVal.save_eq_saveM]
  simp only [SVal.saveM]
  by_cases hi : i.1.toNat < (e.toList ++ sh.toList).length
  · simp only [List.getElem?_eq_getElem hi, hi, if_true]
    rfl
  · simp only [List.getElem?_eq_none (Nat.le_of_not_lt hi), hi, if_false]

/-- **A dynamic array of primitives at slot `base`**: the slot holds the
length, and slot `keccak(base) + i` the word of element `i`, live or past
the end (the slots `pop` and `delete` leave behind, `SVal.array`'s shadow). -/
def DynAt (st : SlotView) (H : Solidity.Storage.Pre → Nat) (base : Roadmap.Word) {n : Nat}
    (e : SVec (.prim p) n) (sh : SList (.prim p)) : Prop :=
  (st base).val = n ∧ WordsAt st (dynSlot H base) (e.toList ++ sh.toList)

/-- **A checked dynamic-array read**: below the length word, the live
element is found and is the word of its slot. -/
theorem DynAt.findLive {st : SlotView} {H : Solidity.Storage.Pre → Nat} {base : Roadmap.Word}
    {n : Nat} {e : SVec (.prim p) n} {sh : SList (.prim p)} (h : DynAt st H base e sh)
    (hn : n < 2 ^ 256) (i : PrimTy.uint.Denote) (hi : i.1.toNat < (st base).val) :
    ∃ x, (SVal.array e sh hn).findLive (.at i .nil) = some x ∧
      (st (dynSlot H base i.1.toNat)).val = PrimTy.word p (SVal.prim! x) := by
  rw [findLive_dyn]
  have hl : i.1.toNat < e.toList.length := by rw [SVec.length_toList, ← h.1]; exact hi
  refine ⟨_, List.getElem?_eq_getElem hl, h.2 _ _ ?_⟩
  rw [List.getElem?_append_left hl, List.getElem?_eq_getElem hl]

/-- **A checked dynamic-array read fails** exactly at or past the length word. -/
theorem DynAt.findLive_none {st : SlotView} {H : Solidity.Storage.Pre → Nat} {base : Roadmap.Word}
    {n : Nat} {e : SVec (.prim p) n} {sh : SList (.prim p)} (h : DynAt st H base e sh)
    (hn : n < 2 ^ 256) (i : PrimTy.uint.Denote) :
    (SVal.array e sh hn).findLive (.at i .nil) = none ↔ (st base).val ≤ i.1.toNat := by
  rw [findLive_dyn, List.getElem?_eq_none_iff, SVec.length_toList, h.1]

/-- An unchecked dynamic-array read: an element found, live or not, is the
word of its slot. -/
theorem DynAt.find {st : SlotView} {H : Solidity.Storage.Pre → Nat} {base : Roadmap.Word}
    {n : Nat} {e : SVec (.prim p) n} {sh : SList (.prim p)} (h : DynAt st H base e sh)
    (hn : n < 2 ^ 256) (i : PrimTy.uint.Denote) {x : SVal (.prim p)}
    (hx : (SVal.array e sh hn).find (.at i .nil) = some x) :
    (st (dynSlot H base i.1.toNat)).val = PrimTy.word p (SVal.prim! x) :=
  h.2 _ x (by rw [← find_dyn]; exact hx)

/-- **A dynamic-array write**: a save that lands writes the slot of its
index and keeps the relation, the length slot untouched, when the slots fit
below `2 ^ 256` and the element's slot is not the length slot (hash
separation, `dynSlot_ne_root`). -/
theorem DynAt.save {st : SlotView} {H : Solidity.Storage.Pre → Nat} {base : Roadmap.Word}
    {n : Nat} {e : SVec (.prim p) n} {sh : SList (.prim p)} (h : DynAt st H base e sh)
    (hn : n < 2 ^ 256) (hlen : (e.toList ++ sh.toList).length ≤ 2 ^ 256)
    (i : PrimTy.uint.Denote) (hsep : dynSlot H base i.1.toNat ≠ base)
    (y : SVal (.prim p)) {v' : SVal (.ref (.array (.prim p)))}
    (hs : (SVal.array e sh hn).save (.at i .nil) y = some v') :
    ∃ (n' : Nat) (e' : SVec (.prim p) n') (sh' : SList (.prim p)) (hn' : n' < 2 ^ 256),
      v' = .array e' sh' hn' ∧ n' = n ∧
      DynAt (saveSlot st (dynSlot H base i.1.toNat) (toWord (PrimTy.word p (SVal.prim! y))))
        H base e' sh' := by
  rw [save_dyn] at hs
  by_cases hi : i.1.toNat < (e.toList ++ sh.toList).length
  · simp only [hi, if_true, Option.some.injEq] at hs
    refine ⟨_, _, _, _, hs.symm, ?_, ?_, ?_⟩
    · simp only [List.length_take, List.length_set, List.length_append, SVec.length_toList]
      omega
    · simp only [saveSlot, if_neg (Ne.symm hsep), h.1, List.length_take, List.length_set,
        List.length_append, SVec.length_toList]
      omega
    · rw [SVec.toList_ofList, SList.toList_ofList, List.take_append_drop]
      refine h.2.set _ y fun j hj c => dynSlot_inj H base (by omega) (by omega) c
  · rw [if_neg hi] at hs
    cases hs

/-! ### Mappings -/

/-- The value of a key: its entry, else the mapping's default. -/
def mapGet {K : PrimTy} {U : Ty} (m : SMap K U) (d : SVal U) (k : K.Denote) : SVal U :=
  (lookupBy k m.toList).getD d

theorem find_map {K : PrimTy} {U : Ty} (m : SMap K U) (d : SVal U) (k : K.Denote) :
    (SVal.map m d).find (.key k .nil) = some (mapGet m d k) := by
  rw [SVal.find_key, mapGet]
  cases lookupBy k m.toList <;> rfl

theorem save_map {K : PrimTy} {U : Ty} (m : SMap K U) (d : SVal U) (k : K.Denote) (y : SVal U) :
    (SVal.map m d).save (.key k .nil) y = some (.map (.ofList (setBy k y m.toList)) d) := by
  rw [SVal.save_eq_saveM]
  simp only [SVal.saveM]
  cases lookupBy k m.toList <;> rfl

/-- **A mapping to primitives at slot `base`**: the value of every key is
the word of the key's slot. -/
def MapAt {K : PrimTy} (st : SlotView) (H : Solidity.Storage.Pre → Nat) (base : Roadmap.Word)
    (m : SMap K (.prim p)) (d : SVal (.prim p)) : Prop :=
  ∀ k : K.Denote, (st (keySlot H base (keyWord K k))).val = PrimTy.word p (SVal.prim! (mapGet m d k))

/-- **A mapping read**: the value found at a key (never a failure) is the
word of the key's slot. -/
theorem MapAt.find {K : PrimTy} {st : SlotView} {H : Solidity.Storage.Pre → Nat}
    {base : Roadmap.Word} {m : SMap K (.prim p)} {d : SVal (.prim p)} (h : MapAt st H base m d)
    (k : K.Denote) : ∃ x, (SVal.map m d).find (.key k .nil) = some x ∧
      (st (keySlot H base (keyWord K k))).val = PrimTy.word p (SVal.prim! x) :=
  ⟨_, find_map m d k, h k⟩

/-- **A mapping write**: the save at a key always lands, writes the key's
slot and keeps the relation, when distinct keys have distinct slots (hash
separation, `keySlot_ne`). -/
theorem MapAt.save {K : PrimTy} {st : SlotView} {H : Solidity.Storage.Pre → Nat}
    {base : Roadmap.Word} {m : SMap K (.prim p)} {d : SVal (.prim p)} (h : MapAt st H base m d)
    (k : K.Denote) (y : SVal (.prim p))
    (hsep : ∀ k' : K.Denote, k' ≠ k → keySlot H base (keyWord K k') ≠ keySlot H base (keyWord K k)) :
    (SVal.map m d).save (.key k .nil) y = some (.map (.ofList (setBy k y m.toList)) d) ∧
      MapAt (saveSlot st (keySlot H base (keyWord K k)) (toWord (PrimTy.word p (SVal.prim! y))))
        H base (.ofList (setBy k y m.toList)) d := by
  refine ⟨save_map m d k y, fun k' => ?_⟩
  simp only [mapGet, SMap.toList_ofList]
  by_cases e : k' = k
  · subst e
    rw [Semantics.lookupBy_setBy_self, find_saveSlot, toWord_val (PrimTy.word_lt p _)]
    rfl
  · rw [Semantics.lookupBy_setBy_ne e, saveSlot, if_neg (hsep k' e)]
    exact h k'

/-- The key separation `MapAt.save` asks for, from the hashed layout's
separation premise over every key's pre-image and the injectivity of the key
type's words (`PrimTy.word_inj`). -/
theorem keySlot_sep {H : Solidity.Storage.Pre → Nat} {L R : Nat} {Ps : List Solidity.Storage.Pre}
    (hH : ∀ p, H p < 2 ^ 256) (hL : L ≤ 2 ^ 256)
    (hRD : Hash.RegionsDisjoint (2 ^ 256) L H (List.range R) Ps) (hL0 : 0 < L)
    {K : PrimTy} (base : Roadmap.Word) (hPs : ∀ k : K.Denote, keyPre base (keyWord K k) ∈ Ps)
    (hinj : ∀ a b : K.Denote, PrimTy.word K a = PrimTy.word K b → a = b) (k : K.Denote) :
    ∀ k' : K.Denote, k' ≠ k → keySlot H base (keyWord K k') ≠ keySlot H base (keyWord K k) :=
  fun k' hne => keySlot_ne hH hL hRD base _ _ (hPs k') (hPs k)
    (fun c => hne (hinj _ _ (toWord_inj (PrimTy.word_lt K _) (PrimTy.word_lt K _) c))) hL0

end intrinsic

/-! ## Untouched containers -/

section frame
variable {p : PrimTy}

/-- A fixed array none of whose slots is written keeps its relation. -/
theorem FixedAt.saveSlot_ne {st : SlotView} {base : Roadmap.Word} {n : Nat}
    {e : SVec (.prim p) n} (h : FixedAt st base e) (s w : Roadmap.Word)
    (hs : ∀ j, j < n → fixedSlot base j ≠ s) : FixedAt (saveSlot st s w) base e :=
  WordsAt.saveSlot_ne h s w fun j hj => hs j (by rwa [SVec.length_toList] at hj)

/-- A dynamic array none of whose slots (length, elements) is written keeps
its relation. -/
theorem DynAt.saveSlot_ne {st : SlotView} {H : Solidity.Storage.Pre → Nat} {base : Roadmap.Word}
    {n : Nat} {e : SVec (.prim p) n} {sh : SList (.prim p)} (h : DynAt st H base e sh)
    (s w : Roadmap.Word) (hb : base ≠ s)
    (hs : ∀ j, j < (e.toList ++ sh.toList).length → dynSlot H base j ≠ s) :
    DynAt (saveSlot st s w) H base e sh :=
  ⟨by simp only [saveSlot, if_neg hb, h.1], WordsAt.saveSlot_ne h.2 s w hs⟩

/-- A mapping none of whose keys' slots is written keeps its relation. -/
theorem MapAt.saveSlot_ne {K : PrimTy} {st : SlotView} {H : Solidity.Storage.Pre → Nat}
    {base : Roadmap.Word} {m : SMap K (.prim p)} {d : SVal (.prim p)} (h : MapAt st H base m d)
    (s w : Roadmap.Word) (hs : ∀ k : K.Denote, keySlot H base (keyWord K k) ≠ s) :
    MapAt (saveSlot st s w) H base m d := fun k => by
  simp only [saveSlot, if_neg (hs k)]
  exact h k

end frame

/-! ## Intrinsic access through the view -/

section view
variable {V : LayoutView} (hg : V.Geometric) (P : Params) {p : PrimTy}

include hg in
/-- **A fixed-array element found intrinsically is the leaf the view reads
at its path.** -/
theorem FixedAt.read_view {m : Phys} {base : Roadmap.Word} {n : Nat} {e : SVec (.prim p) n}
    (h : FixedAt m.storage base e) (i : PrimTy.uint.Denote) {x : SVal (.prim p)}
    (hx : (SVal.fixed e).find (.atF i .nil) = some x) :
    V.geometry.read P (.scalar 32) ((LeafPath.fixed n i.1.toNat).loc V.geometry P base m) m =
      some (.leaf (PrimTy.word p (SVal.prim! x))) := by
  rw [LeafPath.read hg P]
  simp only [LeafPath.slot, h.find i hx]

include hg in
/-- **A fixed-array save is the view's leaf write at its path**: the write
lands, keeps the relation and touches no other slot. -/
theorem FixedAt.write_view {m : Phys} {base : Roadmap.Word} {n : Nat} {e : SVec (.prim p) n}
    (h : FixedAt m.storage base e) (hn : base.val + n ≤ 2 ^ 256) (i : PrimTy.uint.Denote)
    (y : SVal (.prim p)) {v' : SVal (.ref (.fixed (.prim p) n))}
    (hs : (SVal.fixed e).save (.atF i .nil) y = some v') :
    ∃ m', V.geometry.write P (.scalar 32) ((LeafPath.fixed n i.1.toNat).loc V.geometry P base m)
        (.leaf (PrimTy.word p (SVal.prim! y))) m = some m' ∧
      v' = .fixed (e.set i.1.toNat y) ∧ FixedAt m'.storage base (e.set i.1.toNat y) ∧
      ∀ s, s ≠ fixedSlot base i.1.toNat → m'.storage s = m.storage s := by
  obtain ⟨_, hv, hr⟩ := h.save hn i y hs
  refine ⟨_, LeafPath.write hg P base m _ _ (PrimTy.word_lt p _), hv, hr, fun s hs' => ?_⟩
  simp only [LeafPath.slot, Phys.withStorage, saveSlot, if_neg hs']

include hg in
/-- **A checked dynamic-array read through the view**: below the length the
view reads, the live element found intrinsically is the leaf the view reads
at its path. -/
theorem DynAt.read_view {m : Phys} {base : Roadmap.Word} {n : Nat} {e : SVec (.prim p) n}
    {sh : SList (.prim p)} (h : DynAt m.storage P.hash base e sh) (hn : n < 2 ^ 256)
    (i : PrimTy.uint.Denote) (hi : i.1.toNat < V.geometry.length P ⟨.storage, base.val, 0⟩ m) :
    ∃ x, (SVal.array e sh hn).findLive (.at i .nil) = some x ∧
      V.geometry.read P (.scalar 32) ((LeafPath.dyn i.1.toNat).loc V.geometry P base m) m =
        some (.leaf (PrimTy.word p (SVal.prim! x))) := by
  have hl := (hg.length P .storage base.val 0 m).1
  simp only [if_neg (show Region.storage ≠ Region.memory by decide), Phys.slots, toWord_self] at hl
  rw [hl] at hi
  obtain ⟨x, hx, hw⟩ := h.findLive hn i hi
  refine ⟨x, hx, ?_⟩
  rw [LeafPath.read hg P]
  simp only [LeafPath.slot, hw]

include hg in
/-- **A dynamic-array save is the view's leaf write at its path**, the
length slot untouched (hash separation). -/
theorem DynAt.write_view {m : Phys} {base : Roadmap.Word} {n : Nat} {e : SVec (.prim p) n}
    {sh : SList (.prim p)} (h : DynAt m.storage P.hash base e sh) (hn : n < 2 ^ 256)
    (hlen : (e.toList ++ sh.toList).length ≤ 2 ^ 256) (i : PrimTy.uint.Denote)
    (hsep : dynSlot P.hash base i.1.toNat ≠ base) (y : SVal (.prim p))
    {v' : SVal (.ref (.array (.prim p)))} (hs : (SVal.array e sh hn).save (.at i .nil) y = some v') :
    ∃ m', V.geometry.write P (.scalar 32) ((LeafPath.dyn i.1.toNat).loc V.geometry P base m)
        (.leaf (PrimTy.word p (SVal.prim! y))) m = some m' ∧
      (∃ (n' : Nat) (e' : SVec (.prim p) n') (sh' : SList (.prim p)) (hn' : n' < 2 ^ 256),
        v' = .array e' sh' hn' ∧ n' = n ∧ DynAt m'.storage P.hash base e' sh') ∧
      ∀ s, s ≠ dynSlot P.hash base i.1.toNat → m'.storage s = m.storage s := by
  refine ⟨_, LeafPath.write hg P base m _ _ (PrimTy.word_lt p _), h.save hn hlen i hsep y hs,
    fun s hs' => ?_⟩
  simp only [LeafPath.slot, Phys.withStorage, saveSlot, if_neg hs']

include hg in
/-- **A mapping value found intrinsically is the leaf the view reads at its
key's path.** -/
theorem MapAt.read_view {K : PrimTy} {m : Phys} {base : Roadmap.Word} {ms : SMap K (.prim p)}
    {d : SVal (.prim p)} (h : MapAt m.storage P.hash base ms d) (k : K.Denote) :
    ∃ x, (SVal.map ms d).find (.key k .nil) = some x ∧
      V.geometry.read P (.scalar 32) ((LeafPath.key (keyWord K k)).loc V.geometry P base m) m =
        some (.leaf (PrimTy.word p (SVal.prim! x))) := by
  obtain ⟨x, hx, hw⟩ := h.find k
  refine ⟨x, hx, ?_⟩
  rw [LeafPath.read hg P]
  simp only [LeafPath.slot, hw]

include hg in
/-- **A mapping save is the view's leaf write at its key's path.** -/
theorem MapAt.write_view {K : PrimTy} {m : Phys} {base : Roadmap.Word} {ms : SMap K (.prim p)}
    {d : SVal (.prim p)} (h : MapAt m.storage P.hash base ms d) (k : K.Denote) (y : SVal (.prim p))
    (hsep : ∀ k' : K.Denote, k' ≠ k →
      keySlot P.hash base (keyWord K k') ≠ keySlot P.hash base (keyWord K k)) :
    ∃ m', V.geometry.write P (.scalar 32) ((LeafPath.key (keyWord K k)).loc V.geometry P base m)
        (.leaf (PrimTy.word p (SVal.prim! y))) m = some m' ∧
      (SVal.map ms d).save (.key k .nil) y = some (.map (.ofList (setBy k y ms.toList)) d) ∧
      MapAt m'.storage P.hash base (.ofList (setBy k y ms.toList)) d ∧
      ∀ s, s ≠ keySlot P.hash base (keyWord K k) → m'.storage s = m.storage s := by
  obtain ⟨hsv, hr⟩ := h.save k y hsep
  refine ⟨_, LeafPath.write hg P base m _ _ (PrimTy.word_lt p _), hsv, hr, fun s hs' => ?_⟩
  simp only [LeafPath.slot, Phys.withStorage, saveSlot, if_neg hs']

end view

end Solidity.WordLevel
