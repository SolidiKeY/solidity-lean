import Solidity.Source.Types
import Solidity.Roadmap.Contracts


namespace Solidity.Source

open Solidity.Roadmap (Address Word)

structure Layout where
  fields : DeclName → List STy
  enumSize : DeclName → Nat
  underlying : DeclName → STy

def STy.loc? : STy → Option DataLoc
  | .bytes l | .string l | .array l _ _ | .struct l _ => some l
  | .mapping _ _ => some .storage
  | _ => none

inductive Step where
  | index (i : Nat)
  | field (i : Nat)
  | key (bs : List UInt8)
  deriving DecidableEq, Repr

structure SPath where
  root : DeclName
  steps : List Step
  deriving DecidableEq, Repr

inductive Val (D : Layout) : STy → Type where
  | int {t : IntTy} (v : Int) (h : t.lo ≤ v ∧ v ≤ t.hi) : Val D (.int t)
  | bool (b : Bool) : Val D .bool
  | address {p : Bool} (a : Address) : Val D (.address p)
  | fixedBytes {n : Nat} {h : 1 ≤ n ∧ n ≤ 32} (bs : List UInt8) (hl : bs.length = n) :
      Val D (.fixedBytes n h)
  | fixed {f : FixTy} (v : Int) (h : f.lo ≤ v ∧ v ≤ f.hi) : Val D (.fixed f)
  | enum {d : DeclName} (i : Fin (D.enumSize d)) : Val D (.enum d)
  | udvt {d : DeclName} (v : Val D (D.underlying d)) : Val D (.udvt d)
  | contract {d : DeclName} (a : Address) : Val D (.contract d)
  | internalFn {ps rs : List STy} {m : Option Mutability} (d : DeclName) : Val D (.fn false ps rs m)
  | externalFn {ps rs : List STy} {m : Option Mutability} (a : Address) (sel : List UInt8)
      (hs : sel.length = 4) : Val D (.fn true ps rs m)
  | memRef {τ : STy} (h : τ.loc? = some .memory) (addr : Nat) : Val D τ
  | storRef {τ : STy} (h : τ.loc? = some .storage) (p : SPath) : Val D τ
  | cdRef {τ : STy} (h : τ.loc? = some .calldata) (off len : Nat) : Val D τ

def KeyOf (D : Layout) : STy → Type
  | .bytes _ | .string _ => List UInt8
  | τ => Val D τ

mutual

inductive Data (D : Layout) : STy → Type where
  | val {τ : STy} (v : Val D τ) : Data D τ
  | bytes {l : DataLoc} (bs : List UInt8) : Data D (.bytes l)
  | string {l : DataLoc} (bs : List UInt8) : Data D (.string l)
  | array {l : DataLoc} {τ : STy} {n : Option Nat} (len : Nat) (hl : ∀ m, n = some m → m = len)
      (xs : Fin len → Data D τ) : Data D (.array l τ n)
  | struct {l : DataLoc} {d : DeclName} (fs : DataList D (D.fields d)) : Data D (.struct l d)
  | mapping {k v : STy} (m : KeyOf D k → Data D v) : Data D (.mapping k v)

inductive DataList (D : Layout) : List STy → Type where
  | nil : DataList D []
  | cons {τ : STy} {τs : List STy} : Data D τ → DataList D τs → DataList D (τ :: τs)

end


theorem IntTy.zero_mem (t : IntTy) : t.lo ≤ 0 ∧ 0 ≤ t.hi := by
  unfold IntTy.lo IntTy.hi
  have h1 := Int.natCast_nonneg (2 ^ (t.bits - 1))
  have h2 := Int.natCast_nonneg (2 ^ (t.bits - 1) - 1)
  have h3 := Int.natCast_nonneg (2 ^ t.bits - 1)
  split <;> omega

theorem FixTy.zero_mem (t : FixTy) : t.lo ≤ 0 ∧ 0 ≤ t.hi := by
  unfold FixTy.lo FixTy.hi
  have h1 := Int.natCast_nonneg (2 ^ (t.bits - 1))
  have h2 := Int.natCast_nonneg (2 ^ (t.bits - 1) - 1)
  have h3 := Int.natCast_nonneg (2 ^ t.bits - 1)
  split <;> omega

def Val.defaultElem (D : Layout) : (τ : STy) → Option (Val D τ)
  | .int t => some (.int 0 t.zero_mem)
  | .bool => some (.bool false)
  | .address _ => some (.address Address.zero)
  | .fixedBytes n _ => some (.fixedBytes (List.replicate n 0) (List.length_replicate ..))
  | .fixed f => some (.fixed 0 f.zero_mem)
  | .contract _ => some (.contract Address.zero)
  | _ => none

def Val.default (D : Layout) : (τ : STy) → Option (Val D τ)
  | .enum d => if h : 0 < D.enumSize d then some (.enum ⟨0, h⟩) else none
  | .udvt d => (Val.defaultElem D (D.underlying d)).map .udvt
  | τ => Val.defaultElem D τ


structure Calldata (D : Layout) where
  input : List UInt8
  objects : Nat → Option (Σ τ, Data D τ)


structure Heap (D : Layout) where
  cells : Nat → Option (Σ τ, Data D τ)
  next : Nat
  bounded : ∀ a, next ≤ a → cells a = none

namespace Heap

variable {D : Layout}

def empty : Heap D := ⟨fun _ => none, 0, fun _ _ => rfl⟩

def get (h : Heap D) (a : Nat) : Option (Σ τ, Data D τ) := h.cells a

def ty (h : Heap D) (a : Nat) : Option STy := (h.cells a).map Sigma.fst

def alloc (h : Heap D) (x : Σ τ, Data D τ) : Heap D × Nat :=
  ({ cells := fun a => if a = h.next then some x else h.cells a, next := h.next + 1,
     bounded := fun a ha => by
       have hne : a ≠ h.next := by omega
       simp only [hne, if_false]
       exact h.bounded a (by omega) }, h.next)

def write (h : Heap D) (a : Nat) {τ : STy} (x : Data D τ) (hty : h.ty a = some τ) : Heap D :=
  { cells := fun b => if b = a then some ⟨τ, x⟩ else h.cells b, next := h.next,
    bounded := fun b hb => by
      have hne : b ≠ a := by
        intro e
        subst e
        simp only [ty, h.bounded b hb, Option.map_none, reduceCtorEq] at hty
      simp only [hne, if_false]
      exact h.bounded b hb }

def copy (h : Heap D) (src : Nat) : Option (Heap D × Nat) := (h.get src).map h.alloc

theorem alloc_fresh (h : Heap D) (x : Σ τ, Data D τ) : h.get (h.alloc x).2 = none :=
  h.bounded _ (Nat.le_refl _)

theorem alloc_get (h : Heap D) (x : Σ τ, Data D τ) : (h.alloc x).1.get (h.alloc x).2 = some x := by
  simp only [alloc, get, if_true]

theorem alloc_other (h : Heap D) (x : Σ τ, Data D τ) {a : Nat} (ha : a ≠ (h.alloc x).2) :
    (h.alloc x).1.get a = h.get a := by
  simp only [alloc, get] at ha ⊢
  simp only [ha, if_false]

theorem write_get (h : Heap D) (a : Nat) {τ : STy} (x : Data D τ) (hty : h.ty a = some τ) :
    (h.write a x hty).get a = some ⟨τ, x⟩ := by
  simp only [write, get, if_true]

theorem write_other (h : Heap D) {a b : Nat} (hab : b ≠ a) {τ : STy} (x : Data D τ)
    (hty : h.ty a = some τ) : (h.write a x hty).get b = h.get b := by
  simp only [write, get, hab, if_false]

theorem write_ty (h : Heap D) (a b : Nat) {τ : STy} (x : Data D τ) (hty : h.ty a = some τ) :
    (h.write a x hty).ty b = h.ty b := by
  simp only [write, ty]
  split
  · rename_i e
    subst e
    simp only [Option.map_some]
    exact hty.symm
  · rfl

theorem copy_get (h : Heap D) {src : Nat} {x : Σ τ, Data D τ} (hs : h.get src = some x) :
    ∃ h' a, h.copy src = some (h', a) ∧ h'.get a = some x ∧ h.get a = none :=
  ⟨(h.alloc x).1, (h.alloc x).2, by simp only [copy, hs, Option.map_some], alloc_get h x, alloc_fresh h x⟩

theorem copy_independent (h : Heap D) {src : Nat} {x : Σ τ, Data D τ} (hs : h.get src = some x)
    {τ : STy} (y : Data D τ) (hty : (h.alloc x).1.ty (h.alloc x).2 = some τ) :
    (((h.alloc x).1).write (h.alloc x).2 y hty).get src = some x := by
  have hlt : src < h.next := by
    refine Nat.lt_of_not_le fun hn => ?_
    have e := h.bounded src hn
    simp only [get] at hs
    rw [e] at hs
    cases hs
  have hne : src ≠ (h.alloc x).2 := by simp only [alloc]; omega
  rw [write_other _ hne, alloc_other _ _ hne, hs]

end Heap


structure Storage (D : Layout) (L : SPath → STy) where
  cell : (p : SPath) → Option (Val D (L p))

namespace Storage

variable {D : Layout} {L : SPath → STy}

def empty : Storage D L := ⟨fun _ => none⟩

def read (s : Storage D L) (p : SPath) : Option (Val D (L p)) :=
  match s.cell p with
  | some v => some v
  | none => Val.default D (L p)

theorem read_empty (p : SPath) : (empty : Storage D L).read p = Val.default D (L p) := rfl

def set (s : Storage D L) (p : SPath) (o : Option (Val D (L p))) : Storage D L :=
  ⟨fun q => if h : q = p then h ▸ o else s.cell q⟩

def write (s : Storage D L) (p : SPath) (v : Val D (L p)) : Storage D L := s.set p (some v)

theorem write_read (s : Storage D L) (p : SPath) (v : Val D (L p)) : (s.write p v).read p = some v := by
  simp only [write, set, read, dif_pos]

theorem write_other (s : Storage D L) {p q : SPath} (h : q ≠ p) (v : Val D (L p)) :
    (s.write p v).read q = s.read q := by
  simp only [write, set, read, h, dif_neg, not_false_eq_true]

theorem set_restore (s : Storage D L) (p : SPath) (o : Option (Val D (L p))) :
    (s.set p o).set p (s.cell p) = s := by
  cases s with
  | mk c =>
    simp only [set, mk.injEq]
    funext q
    by_cases h : q = p
    · subst h; simp only [dif_pos]
    · simp only [h, dif_neg, not_false_eq_true]

end Storage

end Solidity.Source
