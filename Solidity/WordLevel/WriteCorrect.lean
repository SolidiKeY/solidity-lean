import Solidity.WordLevel.Words

/-!
# Word-level pilot: Pass A preserves its relation

On a `Frag` contract and a view with the existing placements
(`Shrink.LayoutView.Geometric`), a compiled statement runs and keeps `Rel`:
the typed run's storage is the tree the view reads after the word run.

The view at a state variable reads its slots only (`viewAt`), and distinct
state variables, and distinct members, occupy distinct slots below `2 ^ 256`
(`Pos.disjoint`), so a write of one full word changes the tree of the path
written and no other.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Solidity.Yul.Views
open Semantics (structDef)

variable {C : Contract}

/-! ## The view at a slot -/

/-- The full words of the slots from `a`, one per member. -/
def cellsFrom : List (Name × Ty) → Nat → SlotView → List Tree
  | [], _, _ => []
  | _ :: ds, a, st => .leaf (st (toWord a)).val :: cellsFrom ds (a + 1) st

/-- What the view reads of a pilot type at slot `a`. -/
def viewAt (T : Ty) (a : Nat) (st : SlotView) : Option Tree :=
  match T with
  | .prim _ => some (.leaf (st (toWord a)).val)
  | .ref (.struct n) =>
    if (structDef n).all (fun f => Ty.isPrim f.2) then some (.node (cellsFrom (structDef n) a st))
    else none
  | .ref _ => none

section geometric
variable {V : LayoutView} (hg : V.Geometric) (P : Params)

include hg in
theorem readFields_words (defs : List (Name × Ty)) (b : Nat) (m : Phys) :
    ∀ (ds : List (Name × Ty)) (k : Nat), k + ds.length = defs.length →
      V.geometry.readFields P (defs.map fun _ => .scalar 32) ⟨.storage, b, 0⟩
        (ds.map fun _ => .scalar 32) k m = some (cellsFrom ds (b + k) m.storage)
  | [], _, _ => by simp [Geometry.readFields, cellsFrom]
  | _ :: ds, k, h => by
    simp only [List.length_cons] at h
    simp only [List.map_cons, Geometry.readFields, cellsFrom]
    rw [field32 hg P defs b k (by omega), read32 hg P,
      readFields_words defs b m ds (k + 1) (by omega)]
    simp [Nat.add_assoc]

include hg in
/-- **The view at a state variable reads its slots only.** -/
theorem rootRead (T : Ty) (a : Nat) (ha : a < 2 ^ 256) (m : Phys) :
    (Ty.layout? T).bind (fun L => V.geometry.read P L ⟨.storage, (toWord a).val, 0⟩ m) =
      viewAt T a m.storage := by
  cases T with
  | prim p =>
    simp only [Ty.layout?, Option.bind_some, viewAt]
    rw [read32 hg P]
  | ref R =>
    cases R with
    | struct n =>
      simp only [Ty.layout?, viewAt]
      split
      · simp only [Option.bind_some, Geometry.read]
        rw [toWord_val ha]
        have := readFields_words hg P (structDef n) a m (structDef n) 0 (by simp)
        rw [Nat.add_zero] at this
        rw [show (List.map (fun _ => Layout.scalar 32) (structDef n)) =
          (structDef n).map fun _ => .scalar 32 from rfl, this]
        rfl
      · rfl
    | _ => rfl

end geometric

theorem cellsFrom_saveSlot (s w : Roadmap.Word) :
    ∀ (ds : List (Name × Ty)) (a : Nat) (st : SlotView),
      (∀ k, k < ds.length → toWord (a + k) ≠ s) →
      cellsFrom ds a (saveSlot st s w) = cellsFrom ds a st
  | [], _, _, _ => rfl
  | _ :: ds, a, st, h => by
    simp only [cellsFrom]
    rw [cellsFrom_saveSlot s w ds (a + 1) st fun k hk => by
      have := h (k + 1) (by simp; omega); rwa [show a + 1 + k = a + (k + 1) by omega]]
    have := h 0 (by simp)
    simp only [Nat.add_zero] at this
    simp only [saveSlot, if_neg this]

theorem viewAt_saveSlot (T : Ty) (a : Nat) (st : SlotView) (s w : Roadmap.Word)
    (h : ∀ k, k < Ty.slots T → toWord (a + k) ≠ s) :
    viewAt T a (saveSlot st s w) = viewAt T a st := by
  cases T with
  | prim p =>
    have := h 0 (by simp [Ty.slots, Ty.layout?, Layout.slots]); simp only [Nat.add_zero] at this
    simp only [viewAt, saveSlot, if_neg this]
  | ref R =>
    cases R with
    | struct n =>
      simp only [viewAt]
      split
      · rename_i hp
        have hs : Ty.slots (.ref (.struct n)) = (structDef n).length := by
          simp only [Ty.slots, Ty.layout?, if_pos hp, Option.map_some, Option.getD_some]
          exact slots_words _
        rw [cellsFrom_saveSlot s w _ a st fun k hk => h k (by omega)]
      · rfl
    | _ => rfl

/-! ## Positions -/

theorem Pos.eq_of_toNat : ∀ {fs : List (Name × Ty)} {T T' : Ty} (i : Pos fs T) (i' : Pos fs T'),
    i.toNat = i'.toNat → T = T' ∧ HEq i i'
  | _, _, _, .here, .here, _ => ⟨rfl, HEq.rfl⟩
  | _, _, _, .here, .there _, h => by simp [Pos.toNat] at h
  | _, _, _, .there _, .here, h => by simp [Pos.toNat] at h
  | _, _, _, .there i, .there i', h => by
    simp only [Pos.toNat, Nat.add_right_cancel_iff] at h
    obtain ⟨rfl, e⟩ := Pos.eq_of_toNat i i' h
    exact ⟨rfl, by cases e; exact HEq.rfl⟩

theorem Pos.toNat_lt : ∀ {fs : List (Name × Ty)} {T : Ty} (i : Pos fs T), i.toNat < fs.length
  | _, _, .here => by simp [Pos.toNat]
  | _, _, .there i => by have := Pos.toNat_lt i; simp [Pos.toNat]; omega

/-- The slots used before the end of a position. -/
def slotSum (fs : List (Name × Ty)) : Nat := (fs.map fun f => Ty.slots f.2).sum

theorem Pos.slot_add_le : ∀ {fs : List (Name × Ty)} {T : Ty} (i : Pos fs T),
    i.slot + Ty.slots T ≤ slotSum fs
  | _, _, .here => by simp [Pos.slot, slotSum]
  | _, _, @Pos.there _ U _ _ i => by
    have := Pos.slot_add_le i; simp only [Pos.slot, slotSum, List.map_cons, List.sum_cons] at *
    omega

/-- **Distinct state variables occupy distinct slots.** -/
theorem Pos.disjoint : ∀ {fs : List (Name × Ty)} {T T' : Ty} (i : Pos fs T) (i' : Pos fs T')
    (k k' : Nat), i.toNat ≠ i'.toNat → k < Ty.slots T → k' < Ty.slots T' →
      i.slot + k ≠ i'.slot + k'
  | _, _, _, .here, .here, _, _, h, _, _ => absurd rfl h
  | _, _, _, .here, .there _, _, _, _, hk, _ => by simp only [Pos.slot]; omega
  | _, _, _, .there _, .here, _, _, _, _, hk' => by simp only [Pos.slot]; omega
  | _, _, _, .there i, .there i', k, k', h, hk, hk' => by
    simp only [Pos.toNat, ne_eq, Nat.add_right_cancel_iff] at h
    have := Pos.disjoint i i' k k' h hk hk'
    simp only [Pos.slot]; omega

theorem SFields.at_put_self : ∀ {fs : List (Name × Ty)} {T : Ty} (σ : SFields fs) (i : Pos fs T)
    (x : SVal T), SFields.at (SFields.put σ i x) i = x
  | _, _, .cons _ _, .here, _ => rfl
  | _, _, .cons _ rest, .there i, x => SFields.at_put_self rest i x

theorem SFields.at_put_other : ∀ {fs : List (Name × Ty)} {T T' : Ty} (σ : SFields fs)
    (i : Pos fs T) (i' : Pos fs T') (x : SVal T), i.toNat ≠ i'.toNat →
      SFields.at (SFields.put σ i x) i' = SFields.at σ i'
  | _, _, _, .cons _ _, .here, .here, _, h => absurd rfl h
  | _, _, _, .cons _ _, .here, .there _, _, _ => rfl
  | _, _, _, .cons _ _, .there _, .here, _, _ => rfl
  | _, _, _, .cons _ rest, .there i, .there i', x, h => by
    simp only [Pos.toNat, ne_eq, Nat.add_right_cancel_iff] at h
    exact SFields.at_put_other rest i i' x h

/-! ## A member write -/

theorem leaves_put {p : PrimTy} (v : p.Denote) :
    ∀ {defs : List (Name × Ty)} (fs : SFields defs) (a : Nat) (j : Pos defs (.prim p))
      (st : SlotView), a + defs.length ≤ 2 ^ 256 →
      SFields.leaves fs = some (cellsFrom defs a st) →
      SFields.leaves (SFields.put fs j (.prim v)) =
        some (cellsFrom defs a (saveSlot st (toWord (a + j.toNat)) (toWord (PrimTy.word p v))))
  | _, @SFields.cons _ _ ds x rest, a, .here, st, hb, h => by
    cases x with
    | prim y =>
    simp only [SFields.put, SFields.leaves, SVal.word?, cellsFrom, Pos.toNat, Nat.add_zero] at h ⊢
    simp only [List.length_cons] at hb
    have hrest : SFields.leaves rest = some (cellsFrom ds (a + 1) st) := by
      cases hr : SFields.leaves rest <;> simp [hr] at h
      rw [h.2]
    rw [hrest, cellsFrom_saveSlot _ _ ds (a + 1) st fun k hk he => by
      have := toWord_inj (by omega) (by omega) he; omega]
    simp [saveSlot, toWord_val (PrimTy.word_lt p v)]
  | _, @SFields.cons _ _ ds x rest, a, .there j, st, hb, h => by
    simp only [SFields.put, SFields.leaves, cellsFrom, Pos.toNat] at h ⊢
    simp only [List.length_cons] at hb
    have hj := Pos.toNat_lt j
    cases hw : SVal.word? x <;> cases hr : SFields.leaves rest <;> simp [hw, hr] at h
    obtain ⟨h1, h2⟩ := h
    have ih := leaves_put v rest (a + 1) j st (by omega) (by rw [hr, h2])
    rw [show a + (j.toNat + 1) = a + 1 + j.toNat by omega, ih]
    have hne : toWord a ≠ toWord (a + 1 + j.toNat) := fun he => by
      have := toWord_inj (by omega) (by omega) he; omega
    simp only [saveSlot, if_neg hne, h1]
    rfl

/-! ## The relation through the view -/

section geometric
variable {V : LayoutView} (hg : V.Geometric) (P : Params)

include hg in
theorem rel_iff (hb : slotSum C.vars < 2 ^ 256) (σ : Storage C) (m : Phys) :
    Rel V.geometry P C σ m ↔
      ∀ (T : Ty) (i : Pos C.vars T), viewAt T i.slot m.storage = SVal.tree? (SFields.at σ i) := by
  apply forall_congr'; intro T; apply forall_congr'; intro i
  have := Pos.slot_add_le i
  simp only [rootLoc]
  rw [rootRead hg P T i.slot (by omega) m]

/-- The slots a path writes. -/
def TPath.addr {p : PrimTy} : TPath C p → Nat
  | .root i => i.slot
  | .member i j => i.slot + j.toNat

include hg in
theorem TPath.loc_eq (hb : slotSum C.vars < 2 ^ 256) {p : PrimTy} (q : TPath C p) :
    q.loc V.geometry P = ⟨.storage, (toWord q.addr).val, 0⟩ := by
  cases q with
  | root i => rfl
  | member i j =>
    simp only [TPath.loc, rootLoc, TPath.addr, memberLayouts]
    have := Pos.slot_add_le i
    rw [toWord_val (by omega), field32 hg P _ _ _ (Pos.toNat_lt j)]

theorem struct_all_prim {n : Name} {T : Ty} (i : Pos C.vars T) (hT : T = .ref (.struct n))
    (hf : Frag C) : (structDef n).all (fun f => Ty.isPrim f.2) = true := by
  have hl := Frag.layout hf.1 hf.1 i
  subst hT
  simp only [Ty.layout?] at hl
  split at hl
  · assumption
  · cases hl

theorem slots_struct {n : Name} (hp : (structDef n).all (fun f => Ty.isPrim f.2) = true) :
    Ty.slots (.ref (.struct n)) = (structDef n).length := by
  simp only [Ty.slots, Ty.layout?, if_pos hp, Option.map_some, Option.getD_some]
  exact slots_words _

include hg in
/-- **A path write keeps the relation**: the view's write of the value's
word at the path's location is the typed write. -/
theorem TPath.write_rel (hf : Frag C) {σ : Storage C} {m : Phys} (h : Rel V.geometry P C σ m)
    {p : PrimTy} (q : TPath C p) (v : p.Denote) :
    V.geometry.write P (.scalar 32) (q.loc V.geometry P) (.leaf (PrimTy.word p v)) m =
        some (m.withStorage (saveSlot m.storage (toWord q.addr) (toWord (PrimTy.word p v)))) ∧
      Rel V.geometry P C (q.set v σ) (m.withStorage
        (saveSlot m.storage (toWord q.addr) (toWord (PrimTy.word p v)))) := by
  have hb : slotSum C.vars < 2 ^ 256 := hf.2
  refine ⟨by rw [TPath.loc_eq hg P hb q, write32 hg P _ _ (PrimTy.word_lt p v)], ?_⟩
  rw [rel_iff hg P hb] at h ⊢
  intro T' i'
  simp only [Phys.withStorage]
  cases q with
  | root i =>
    simp only [TPath.set, TPath.addr]
    by_cases e : i.toNat = i'.toNat
    · obtain ⟨rfl, he⟩ := Pos.eq_of_toNat i i' e
      cases he
      rw [SFields.at_put_self]
      simp only [viewAt, saveSlot, SVal.tree?, if_true, toWord_val (PrimTy.word_lt p v)]
    · rw [SFields.at_put_other _ _ _ _ e, ← h T' i']
      apply viewAt_saveSlot
      intro k hk he
      have := Pos.slot_add_le i; have := Pos.slot_add_le i'
      have hp : Ty.slots (.prim p) = 1 := rfl
      exact Pos.disjoint i' i k 0 (Ne.symm e) hk (by omega)
        (toWord_inj (by omega) (by omega) he)
  | member i j =>
    rename_i n
    simp only [TPath.set, TPath.addr]
    have hp := struct_all_prim i rfl hf
    have hs := slots_struct hp
    have hj := Pos.toNat_lt j
    by_cases e : i.toNat = i'.toNat
    · obtain ⟨rfl, he⟩ := Pos.eq_of_toNat i i' e
      cases he
      rw [SFields.at_put_self]
      have hi := h _ i
      have := Pos.slot_add_le i
      simp only [viewAt, if_pos hp] at hi ⊢
      generalize SFields.at σ i = x at hi
      cases x with
      | struct fs =>
        simp only [SVal.tree?, SVal.fields!] at hi ⊢
        have hl : SFields.leaves fs = some (cellsFrom (structDef n) i.slot m.storage) := by
          cases hr : SFields.leaves fs <;> simp_all
        rw [leaves_put v fs i.slot j m.storage (by omega) hl]
        rfl
    · rw [SFields.at_put_other _ _ _ _ e, ← h T' i']
      apply viewAt_saveSlot
      intro k hk he
      have := Pos.slot_add_le i; have := Pos.slot_add_le i'
      exact Pos.disjoint i' i k j.toNat (Ne.symm e) hk (by omega)
        (toWord_inj (by omega) (by omega) he)

include hg in
/-- **Pass A's statements**: on a `Frag` contract, the translation of a
typed statement runs, from any locals, to a machine related to the typed
run's storage. -/
theorem TStmt.compile_run (hf : Frag C) :
    ∀ (s : TStmt C) (σ : Storage C) (m : Phys) (ls : Nat → Nat),
      Rel V.geometry P C σ m →
      ∃ ws, (s.compile V.geometry P).run V.geometry P ⟨ls, m⟩ = some ws ∧
        Rel V.geometry P C (s.run σ) ws.phys
  | .skip, _, m, ls, h => ⟨⟨ls, m⟩, rfl, h⟩
  | .seq a b, σ, m, ls, h => by
    obtain ⟨w₁, h₁, r₁⟩ := TStmt.compile_run hf a σ m ls h
    obtain ⟨w₂, h₂, r₂⟩ := TStmt.compile_run hf b (a.run σ) w₁.phys w₁.locals r₁
    refine ⟨w₂, ?_, r₂⟩
    simp only [TStmt.compile, WStmt.run, h₁, Option.bind_some]
    exact h₂
  | .write q e, σ, m, ls, h => by
    obtain ⟨hw, hr⟩ := TPath.write_rel hg P hf h q (e.eval σ)
    refine ⟨⟨fun y => if y = tmp then PrimTy.word _ (e.eval σ) else ls y, _⟩, ?_, hr⟩
    have he := TExpr.compile_eval V.geometry P hf h ls e
    simp only [TStmt.compile, WStmt.run, he, Option.map_some, Option.bind_some]
    simp only [WExpr.eval, if_true]
    show (V.geometry.write P (Layout.scalar 32) (TPath.loc V.geometry P q)
      (Tree.leaf (PrimTy.word _ (e.eval σ))) m).bind _ = _
    rw [hw]; rfl

end geometric

end Solidity.WordLevel
