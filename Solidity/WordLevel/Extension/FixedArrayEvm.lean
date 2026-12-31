import Solidity.WordLevel.Extension.StoragePaths
import Solidity.WordLevel.PassBCorrect

/-!
Word programs and EVM code for a fixed storage array of primitives, at constant indices only:
`fixedLoad` and `fixedStore` put the index in the program text, so the compiled code pushes one
literal slot per storage access: a write of another element loads from one slot and stores to
another.  No run-time bounds check is generated or claimed: the EVM theorems assume that every
index used is below `n`, and at `n ≤ i` the typed array has no read and no write
(`fixed_index_none_iff`).
One slot per element, as in `StoragePaths`.  Out of scope: dynamic arrays and mappings.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Solidity.Yul.Views

def fixedLoc (G : Geometry) (P : Params) (base : Roadmap.Word) (i : Nat) : Goals.Shrink.Loc :=
  G.elem P (.scalar 32) ⟨.storage, base.val, 0⟩ i

def fixedLoad (G : Geometry) (P : Params) (base : Roadmap.Word) (i : Nat) : WExpr :=
  .load 32 (fixedLoc G P base i)

/-- The read is the word load at the location of `LeafPath.fixed`. -/
theorem fixedLoad_leaf (G : Geometry) (P : Params) (base : Roadmap.Word) (n i : Nat) (m : Phys) :
    fixedLoad G P base i = .load 32 ((LeafPath.fixed n i).loc G P base m) := rfl

/-- What a write stores: a literal, or the element of the same array at a constant index. -/
inductive FixedSrc (p : PrimTy) where
  | lit (v : p.Denote)
  | elem (j : PrimTy.uint.Denote)

variable {p : PrimTy} {n : Nat}

def FixedSrc.InBounds (n : Nat) : FixedSrc p → Prop
  | .lit _ => True
  | .elem j => j.1.toNat < n

def FixedSrc.value (e : SVec (.prim p) n) : FixedSrc p → Option (SVal (.prim p))
  | .lit v => some (.prim v)
  | .elem j => (SVal.fixed e).find (.atF j .nil)

def FixedSrc.compile (G : Geometry) (P : Params) (base : Roadmap.Word) : FixedSrc p → WExpr
  | .lit v => .lit (PrimTy.word p v)
  | .elem j => fixedLoad G P base j.1.toNat

/-- The shape of `TStmt.compile` on a write: the value through `tmp`, then the store. -/
def fixedStore (G : Geometry) (P : Params) (base : Roadmap.Word) (i : Nat) (s : FixedSrc p) :
    WStmt :=
  .seq (.set tmp (s.compile G P base)) (.store 32 (fixedLoc G P base i) (.var tmp))

/-- The typed read and the typed write fail exactly at an index at or above the length. -/
theorem fixed_index_none_iff {E : Ty} (e : SVec E n) (i : PrimTy.uint.Denote) :
    ((SVal.fixed e).find (.atF i .nil) = none ↔ n ≤ i.1.toNat) ∧
      ∀ y, (SVal.fixed e).save (.atF i .nil) y = none ↔ n ≤ i.1.toNat := by
  refine ⟨by rw [find_fixed, List.getElem?_eq_none_iff, SVec.length_toList], fun y => ?_⟩
  rw [save_fixed]
  split <;> simp only [reduceCtorEq, true_iff, false_iff] <;> omega

/-- One element write: storage changes at the element's slot, the locals at `tmp`, and the
machine in the matching storage and memory cells alone. -/
structure CellWritten (base : Roadmap.Word) (i w : Nat) (ws ws' : WState)
    (m m' : Evm.Machine) : Prop where
  word : ws' = ⟨fun y => if y = tmp then w else ws.locals y,
    ws.phys.withStorage (saveSlot ws.phys.storage (fixedSlot base i) (toWord w))⟩
  machine : m' = { m with
    mem := Evm.upd m.mem tmp (ew w)
    store := Evm.WordStore.write m.store (.root (fixedSlot base i).val) w }
  sim : SimB ws' m'

section frame
variable {base : Roadmap.Word} {i w : Nat} {ws ws' : WState} {m m' : Evm.Machine}

theorem CellWritten.stack (h : CellWritten base i w ws ws' m m') : m'.stack = m.stack := by
  rw [h.machine]

/-- **Frame**: every other slot keeps its word, in the word state and in the machine
(whose structured hash slots are kept as well). -/
theorem CellWritten.frame (h : CellWritten base i w ws ws' m m') :
    (∀ s, s ≠ fixedSlot base i → ws'.phys.storage s = ws.phys.storage s) ∧
      ∀ s, s ≠ .root (fixedSlot base i).val → m'.store.cells s = m.store.cells s := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · simp only [h.word, Phys.withStorage, saveSlot, if_neg hs]
  · simp only [h.machine, Evm.WordStore.write, Evm.upd, if_neg hs]

/-- Another fixed array none of whose slots is the written one keeps its relation. -/
theorem CellWritten.frame_fixed (h : CellWritten base i w ws ws' m m') {q : PrimTy} {k : Nat}
    {base' : Roadmap.Word} {e' : SVec (.prim q) k} (he : FixedAt ws.phys.storage base' e')
    (hs : ∀ j, j < k → fixedSlot base' j ≠ fixedSlot base i) :
    FixedAt ws'.phys.storage base' e' ∧ FixedAt (physOf m').storage base' e' := by
  have hf : FixedAt ws'.phys.storage base' e' := by
    rw [h.word]
    exact WordsAt.saveSlot_ne he _ _ fun j hj => hs j (SVec.length_toList e' ▸ hj)
  exact ⟨hf, h.sim.phys ▸ hf⟩

end frame

/-- Arrays on disjoint slot ranges share no element slot. -/
theorem fixedSlot_ne {base base' : Roadmap.Word} {k i j : Nat} (hn : base.val + n ≤ 2 ^ 256)
    (hk : base'.val + k ≤ 2 ^ 256) (hd : base.val + n ≤ base'.val ∨ base'.val + k ≤ base.val)
    (hi : i < n) (hj : j < k) : fixedSlot base' j ≠ fixedSlot base i := fun h => by
  have := toWord_inj (by omega) (by omega) h
  omega

/-- A slot outside the array's range is no element slot. -/
theorem fixedSlot_ne_scalar {base s : Roadmap.Word} {i : Nat} (hn : base.val + n ≤ 2 ^ 256)
    (hd : s.val < base.val ∨ base.val + n ≤ s.val) (hi : i < n) : s ≠ fixedSlot base i := by
  have h := fixedSlot_ne (k := 1) hn s.isLt hd.symm hi Nat.zero_lt_one
  rwa [fixedSlot, Nat.add_zero, toWord_self] at h

section code
variable {V : LayoutView} (hg : V.Geometric) (P : Params) {base : Roadmap.Word}
  {e : SVec (.prim p) n} {ws : WState} {m : Evm.Machine}

include hg in
theorem fixedLoc_eq (base : Roadmap.Word) (i : Nat) :
    fixedLoc V.geometry P base i = ⟨.storage, (fixedSlot base i).val, 0⟩ :=
  elem32 hg P base.val i

include hg in
theorem fixedLoad_words (base : Roadmap.Word) (i : Nat) :
    (fixedLoad V.geometry P base i).Words := by
  rw [fixedLoad, fixedLoc_eq hg P]
  exact ⟨rfl, rfl, rfl, (fixedSlot base i).isLt⟩

include hg in
theorem fixedLoad_eval (h : FixedAt ws.phys.storage base e) (i : PrimTy.uint.Denote)
    {x : SVal (.prim p)} (hx : (SVal.fixed e).find (.atF i .nil) = some x) :
    (fixedLoad V.geometry P base i.1.toNat).eval V.geometry P ws =
      some (PrimTy.word p (SVal.prim! x)) := by
  simp only [fixedLoad, WExpr.eval, fixedLoc_eq hg P, read32 hg P, (h.find i hx).2]

include hg in
/-- **An element read at a constant index**: the word expression is the element's word, and its
code pushes that word and changes nothing else of the machine. -/
theorem fixedLoad_evm (h : FixedAt ws.phys.storage base e) (hs : SimB ws m)
    (i : PrimTy.uint.Denote) (hi : i.1.toNat < n) :
    ∃ x, (SVal.fixed e).find (.atF i .nil) = some x ∧
      (fixedLoad V.geometry P base i.1.toNat).eval V.geometry P ws =
        some (PrimTy.word p (SVal.prim! x)) ∧
      Evm.run (fixedLoad V.geometry P base i.1.toNat).toEvm m =
        .ok { m with stack := ew (PrimTy.word p (SVal.prim! x)) :: m.stack } 0 := by
  have hx : (SVal.fixed e).find (.atF i .nil) =
      some (e.toList[i.1.toNat]'(by rw [SVec.length_toList]; exact hi)) := by
    rw [find_fixed, List.getElem?_eq_getElem]
  have he := fixedLoad_eval hg P h i hx
  obtain ⟨v, hv, _, hc⟩ := WExpr.toEvm_run hg P (fixedLoad_words hg P base i.1.toNat) hs
  obtain rfl := Option.some.inj (hv.symm.trans he)
  exact ⟨_, hx, he, by simpa only [List.append_nil, Evm.exec_nil] using hc []⟩

include hg in
theorem FixedSrc.compile_words (base : Roadmap.Word) :
    ∀ s : FixedSrc p, (s.compile V.geometry P base).Words
  | .lit v => PrimTy.word_lt p v
  | .elem j => fixedLoad_words hg P base j.1.toNat

include hg in
theorem FixedSrc.compile_eval (h : FixedAt ws.phys.storage base e) (hs : SimB ws m) :
    ∀ s : FixedSrc p, s.InBounds n → ∃ x, s.value e = some x ∧
      (s.compile V.geometry P base).eval V.geometry P ws = some (PrimTy.word p (SVal.prim! x))
  | .lit v, _ => ⟨.prim v, rfl, rfl⟩
  | .elem j, hj => by
    obtain ⟨x, hx, he, _⟩ := fixedLoad_evm hg P h hs j hj
    exact ⟨x, hx, he⟩

include hg in
theorem fixedStore_words (base : Roadmap.Word) (i : Nat) (s : FixedSrc p) :
    (fixedStore V.geometry P base i s).Words := by
  refine ⟨s.compile_words hg P base, ?_⟩
  rw [fixedLoc_eq hg P]
  exact ⟨rfl, rfl, rfl, (fixedSlot base i).isLt, trivial⟩

include hg in
/-- **An element write at a constant index**, of a literal or of an element of the same array:
the typed save lands, the word statement and its code run, both final storages hold the saved
array, and `CellWritten` gives the frame and the kept stack. -/
theorem fixedStore_evm (hn : base.val + n ≤ 2 ^ 256) (h : FixedAt ws.phys.storage base e)
    (hs : SimB ws m) (i : PrimTy.uint.Denote) (hi : i.1.toNat < n) (s : FixedSrc p)
    (hb : s.InBounds n) :
    ∃ x ws' m', s.value e = some x ∧
      (SVal.fixed e).save (.atF i .nil) x = some (.fixed (e.set i.1.toNat x)) ∧
      (fixedStore V.geometry P base i.1.toNat s).run V.geometry P ws = some ws' ∧
      Evm.run (fixedStore V.geometry P base i.1.toNat s).toEvm m = .ok m' 0 ∧
      CellWritten base i.1.toNat (PrimTy.word p (SVal.prim! x)) ws ws' m m' ∧
      FixedAt ws'.phys.storage base (e.set i.1.toNat x) ∧
      FixedAt (physOf m').storage base (e.set i.1.toNat x) ∧ m'.stack = m.stack := by
  obtain ⟨x, hx, he⟩ := s.compile_eval hg P h hs hb
  have hsave : (SVal.fixed e).save (.atF i .nil) x = some (.fixed (e.set i.1.toNat x)) := by
    rw [save_fixed, if_pos hi]
  have hlt := PrimTy.word_lt p (SVal.prim! x)
  obtain ⟨ws', m', hr, hc, hs', _⟩ :=
    WStmt.toEvm_run hg P _ (fixedStore_words hg P base i.1.toNat s) ws m hs
  have hc' : Evm.run (fixedStore V.geometry P base i.1.toNat s).toEvm m = .ok m' 0 := by
    simpa only [List.append_nil, Evm.exec_nil] using hc []
  have hw : CellWritten base i.1.toNat (PrimTy.word p (SVal.prim! x)) ws ws' m m' := by
    refine ⟨?_, ?_, hs'⟩
    · simp only [fixedStore, WStmt.run, he, Option.map_some, Option.bind_some,
        fixedLoc_eq hg P, Option.bind_eq_bind] at hr
      simp only [WExpr.eval, if_true, Option.bind_some, write32 hg P _ _ hlt] at hr
      exact (Option.some.inj hr).symm
    · obtain ⟨v, hv, _, hcv⟩ := WExpr.toEvm_run hg P (s.compile_words hg P base) hs
      obtain rfl := Option.some.inj (hv.symm.trans he)
      simp only [fixedStore, WStmt.toEvm, fixedLoc_eq hg P, Evm.run, List.append_assoc,
        hcv] at hc'
      have hd := (Evm.Out.ok.inj hc').1
      rw [← hd]
      simp only [Evm.WordStore.write, Nat.mod_mod]
  have hf : FixedAt ws'.phys.storage base (e.set i.1.toNat x) := by
    rw [hw.word]; exact (h.save hn i x hsave).2.2
  exact ⟨x, ws', m', hx, hsave, hr, hc', hw, hf, hs'.phys ▸ hf, hw.stack⟩

include hg in
/-- **Two element writes in sequence**, at any two constant indices; the second value is read
after the first write.  Every slot but the two written ones keeps its word; both steps are given
as `CellWritten`, so `CellWritten.frame_fixed` applies to each. -/
theorem fixedStore_two (hn : base.val + n ≤ 2 ^ 256) (h : FixedAt ws.phys.storage base e)
    (hs : SimB ws m) (i j : PrimTy.uint.Denote) (hi : i.1.toNat < n) (hj : j.1.toNat < n)
    (s t : FixedSrc p) (hb : s.InBounds n) (hb' : t.InBounds n) :
    ∃ x y ws₁ m₁ ws' m', s.value e = some x ∧ t.value (e.set i.1.toNat x) = some y ∧
      (WStmt.seq (fixedStore V.geometry P base i.1.toNat s)
        (fixedStore V.geometry P base j.1.toNat t)).run V.geometry P ws = some ws' ∧
      Evm.run (WStmt.seq (fixedStore V.geometry P base i.1.toNat s)
        (fixedStore V.geometry P base j.1.toNat t)).toEvm m = .ok m' 0 ∧
      CellWritten base i.1.toNat (PrimTy.word p (SVal.prim! x)) ws ws₁ m m₁ ∧
      CellWritten base j.1.toNat (PrimTy.word p (SVal.prim! y)) ws₁ ws' m₁ m' ∧
      FixedAt ws'.phys.storage base ((e.set i.1.toNat x).set j.1.toNat y) ∧
      FixedAt (physOf m').storage base ((e.set i.1.toNat x).set j.1.toNat y) ∧
      (∀ k, k ≠ fixedSlot base i.1.toNat → k ≠ fixedSlot base j.1.toNat →
        ws'.phys.storage k = ws.phys.storage k) ∧ m'.stack = m.stack := by
  obtain ⟨x, ws₁, m₁, hx, _, r₁, c₁, w₁, f₁, _, k₁⟩ := fixedStore_evm hg P hn h hs i hi s hb
  obtain ⟨y, ws', m', hy, _, r₂, c₂, w₂, f₂, g₂, k₂⟩ :=
    fixedStore_evm hg P hn f₁ w₁.sim j hj t hb'
  refine ⟨x, y, ws₁, m₁, ws', m', hx, hy, ?_, ?_, w₁, w₂, f₂, g₂,
    fun k hk hk' => (w₂.frame.1 k hk').trans (w₁.frame.1 k hk), k₂.trans k₁⟩
  · rw [WStmt.run, r₁, Option.bind_some, r₂]
  · rw [Evm.run] at c₁ c₂ ⊢
    rw [WStmt.toEvm, Evm.exec_append, c₁]
    exact c₂

end code

/-- Two writes at the same index hold the array of the second write alone. -/
theorem FixedAt.set_same {st : SlotView} {base : Roadmap.Word} {e : SVec (.prim p) n} {i : Nat}
    {x y : SVal (.prim p)} (h : FixedAt st base ((e.set i x).set i y)) :
    FixedAt st base (e.set i y) := by
  simpa only [FixedAt, SVec.toList_set, List.set_set] using h

/-- Two writes at different indices are both held, each at its own slot. -/
theorem FixedAt.set_ne {st : SlotView} {base : Roadmap.Word} {e : SVec (.prim p) n} {i j : Nat}
    {x y : SVal (.prim p)} (h : FixedAt st base ((e.set i x).set j y)) (hi : i < n) (hj : j < n)
    (hne : i ≠ j) : (st (fixedSlot base i)).val = PrimTy.word p (SVal.prim! x) ∧
      (st (fixedSlot base j)).val = PrimTy.word p (SVal.prim! y) := by
  have hl := SVec.length_toList e
  refine ⟨h i x ?_, h j y ?_⟩ <;> simp only [SVec.toList_set]
  · rw [List.getElem?_set_ne hne.symm, List.getElem?_set_self (by omega)]
  · rw [List.getElem?_set_self (by rw [List.length_set]; omega)]

/-- info: 'Solidity.WordLevel.fixedLoad_evm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fixedLoad_evm

/-- info: 'Solidity.WordLevel.fixedStore_evm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fixedStore_evm

/-- info: 'Solidity.WordLevel.fixedStore_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fixedStore_two

end Solidity.WordLevel
