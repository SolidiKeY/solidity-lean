/-!
# Finite collections as values

What the sorts of `Calculus/SpecCollections/Term.lean` denote: a sequence is a
`List`, a multiset (`MSet`) a list up to order, a set (`FSet`) a multiset that
holds nothing twice, a map (`FMap`) a finite domain and a value at each key of
it.  Equality is extensional for each (`MSet.ext`, `FSet.ext`, `FMap.ext`), and
every operation computes, so ground facts are closed by `decide`.
Dependency-free: only core's `List.Perm`.
-/

namespace Solidity.SpecCollections

variable {α β κ ν : Type}

/-! ## Multisets -/

/-- A finite multiset: a list up to the order of its elements. -/
def MSet (α : Type) : Type := Quotient (List.isSetoid α)

/-- The multiset of a list's elements, `multiset(s)`. -/
def MSet.ofList (l : List α) : MSet α := Quotient.mk _ l

theorem MSet.ofList_eq {l l' : List α} : MSet.ofList l = MSet.ofList l' ↔ l.Perm l' :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem MSet.ind {p : MSet α → Prop} (h : ∀ l, p (.ofList l)) (m : MSet α) : p m :=
  Quotient.inductionOn m h

instance [DecidableEq α] : DecidableEq (MSet α) := fun a b =>
  Quotient.recOnSubsingleton₂ a b fun _ _ => decidable_of_iff _ MSet.ofList_eq.symm

namespace MSet

/-- The number of elements, each counted as often as it occurs. -/
def card (m : MSet α) : Nat := Quotient.lift List.length (fun _ _ (h : List.Perm _ _) => h.length_eq) m

/-- `p` of every element. -/
def all (p : α → Bool) (m : MSet α) : Bool :=
  Quotient.lift (List.all · p) (fun _ _ (h : List.Perm _ _) => by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun H x hx => H x (h.mem_iff.2 hx), fun H x hx => H x (h.mem_iff.1 hx)⟩) m

/-- The elements `p` holds of, each as often as before. -/
def filter (p : α → Bool) (m : MSet α) : MSet α :=
  Quotient.lift (fun l => ofList (l.filter p)) (fun _ _ (h : List.Perm _ _) => ofList_eq.2 (h.filter p)) m

/-- The image: `f` of each element, as often as it occurs. -/
def map (f : α → β) (m : MSet α) : MSet β :=
  Quotient.lift (fun l => ofList (l.map f)) (fun _ _ (h : List.Perm _ _) => ofList_eq.2 (h.map f)) m

/-- The sum, Dafny's `+`: multiplicities add. -/
def add (m n : MSet α) : MSet α :=
  Quotient.liftOn₂ m n (fun l l' => ofList (l ++ l')) fun _ _ _ _ h h' => ofList_eq.2 (h.append h')

/-- `a` is an element. -/
def Mem (a : α) (m : MSet α) : Prop :=
  Quotient.lift (a ∈ ·) (fun _ _ (h : List.Perm _ _) => propext h.mem_iff) m

@[simp] theorem card_ofList (l : List α) : (ofList l).card = l.length := rfl
@[simp] theorem all_ofList (p : α → Bool) (l : List α) : (ofList l).all p = l.all p := rfl
@[simp] theorem filter_ofList (p : α → Bool) (l : List α) :
    (ofList l).filter p = ofList (l.filter p) := rfl
@[simp] theorem map_ofList (f : α → β) (l : List α) : (ofList l).map f = ofList (l.map f) := rfl
@[simp] theorem add_ofList (l l' : List α) : (ofList l).add (ofList l') = ofList (l ++ l') := rfl
@[simp] theorem mem_ofList {a : α} {l : List α} : Mem a (ofList l) ↔ a ∈ l := Iff.rfl

theorem all_iff {p : α → Bool} {m : MSet α} : m.all p = true ↔ ∀ a, m.Mem a → p a = true := by
  induction m using ind with | h l => simp [List.all_eq_true]

theorem card_add (m n : MSet α) : (m.add n).card = m.card + n.card := by
  induction m using ind; induction n using ind; simp

theorem mem_add {a : α} {m n : MSet α} : Mem a (m.add n) ↔ Mem a m ∨ Mem a n := by
  induction m using ind; induction n using ind; simp

theorem mem_filter {a : α} {p : α → Bool} {m : MSet α} :
    Mem a (m.filter p) ↔ Mem a m ∧ p a = true := by
  induction m using ind; simp

theorem mem_map {b : β} {f : α → β} {m : MSet α} : Mem b (m.map f) ↔ ∃ a, Mem a m ∧ f a = b := by
  induction m using ind; simp

theorem card_map (f : α → β) (m : MSet α) : (m.map f).card = m.card := by
  induction m using ind; simp

/-- A filter and its complement split the cardinality. -/
theorem filter_congr {p q : α → Bool} {m : MSet α} (h : ∀ a, Mem a m → p a = q a) :
    m.filter p = m.filter q := by
  induction m using ind with
  | h l => exact congrArg ofList (List.filter_congr h)

theorem card_filter_not (p : α → Bool) (m : MSet α) :
    (m.filter p).card + (m.filter fun a => !p a).card = m.card := by
  induction m using ind with
  | h l =>
    simp only [filter_ofList, card_ofList]
    induction l with
    | nil => rfl
    | cons a l ih => cases h : p a <;> simp [h] <;> omega

variable [DecidableEq α]

/-- The multiplicity of `a`, `m[a]`. -/
def count (a : α) (m : MSet α) : Nat :=
  Quotient.lift (List.count a) (fun _ _ (h : List.Perm _ _) => h.count_eq a) m

@[simp] theorem count_ofList (a : α) (l : List α) : (ofList l).count a = l.count a := rfl

theorem ext {m n : MSet α} (h : ∀ a, m.count a = n.count a) : m = n := by
  induction m using ind; induction n using ind
  exact ofList_eq.2 (List.perm_iff_count.2 h)

theorem mem_iff_count {a : α} {m : MSet α} : Mem a m ↔ 0 < m.count a := by
  induction m using ind; simp [List.count_pos_iff]

instance (a : α) (m : MSet α) : Decidable (Mem a m) := decidable_of_iff _ mem_iff_count.symm

theorem count_add (a : α) (m n : MSet α) : (m.add n).count a = m.count a + n.count a := by
  induction m using ind; induction n using ind; simp

theorem count_filter (a : α) (p : α → Bool) (m : MSet α) :
    (m.filter p).count a = if p a then m.count a else 0 := by
  induction m using ind with
  | h l =>
    simp only [filter_ofList, count_ofList]
    split
    · rename_i h; exact List.count_filter h
    · rename_i h; exact List.count_eq_zero.2 fun hm => h (List.mem_filter.1 hm).2

private def diffL (l l' : List α) : List α := l'.foldl List.erase l

private theorem count_diffL (a : α) (l' : List α) : ∀ l : List α,
    (diffL l l').count a = l.count a - l'.count a := by
  induction l' with
  | nil => intro l; rfl
  | cons b l' ih =>
    intro l
    show (diffL (l.erase b) l').count a = _
    rw [ih, List.count_erase, List.count_cons]
    split <;> omega

/-- The difference, Dafny's `-`: multiplicities subtract, down to `0`. -/
def diff (m n : MSet α) : MSet α :=
  Quotient.liftOn₂ m n (fun l l' => ofList (diffL l l')) fun _ _ _ _ h h' =>
    ofList_eq.2 (List.perm_iff_count.2 fun a => by
      rw [count_diffL, count_diffL, h.count_eq a, h'.count_eq a])

theorem count_diff (a : α) (m n : MSet α) : (m.diff n).count a = m.count a - n.count a := by
  induction m using ind; induction n using ind; exact count_diffL ..

/-- The intersection, Dafny's `*`: the smaller multiplicity. -/
def inter (m n : MSet α) : MSet α := m.diff (m.diff n)

theorem count_inter (a : α) (m n : MSet α) :
    (m.inter n).count a = min (m.count a) (n.count a) := by
  rw [inter, count_diff, count_diff]; omega

/-- Dafny's `m[a := n]`: the multiplicity of `a` set to `n`. -/
def update (m : MSet α) (a : α) (n : Nat) : MSet α :=
  (m.filter fun b => !decide (b = a)).add (ofList (List.replicate n a))

theorem count_update (m : MSet α) (a b : α) (n : Nat) :
    (m.update a n).count b = if b = a then n else m.count b := by
  rw [update, count_add, count_filter, count_ofList, List.count_replicate]
  by_cases h : b = a
  · subst h; simp
  · simp [h, Ne.symm h]

end MSet

/-! ## Sets -/

/-- A finite set: a multiset no element of which occurs twice. -/
structure FSet (α : Type) [DecidableEq α] where
  val : MSet α
  nodup : ∀ a, val.count a ≤ 1

namespace FSet

variable [DecidableEq α] [DecidableEq β]

theorem val_inj {s t : FSet α} (h : s.val = t.val) : s = t := by
  cases s; cases t; cases h; rfl

instance : DecidableEq (FSet α) := fun s t =>
  decidable_of_iff (s.val = t.val) ⟨val_inj, congrArg _⟩

/-- `a` is an element. -/
def Mem (a : α) (s : FSet α) : Prop := s.val.Mem a

instance (a : α) (s : FSet α) : Decidable (Mem a s) := inferInstanceAs (Decidable (s.val.Mem a))

/-- The cardinality. -/
def card (s : FSet α) : Nat := s.val.card

theorem count_eq (s : FSet α) (a : α) : s.val.count a = if Mem a s then 1 else 0 := by
  have h := s.nodup a
  split <;> rename_i hm <;> rw [Mem, MSet.mem_iff_count] at hm <;> omega

theorem ext {s t : FSet α} (h : ∀ a, Mem a s ↔ Mem a t) : s = t :=
  val_inj (MSet.ext fun a => by rw [count_eq, count_eq]; simp only [h a])

private def dedupL : List α → List α
  | [] => []
  | a :: l => if a ∈ l then dedupL l else a :: dedupL l

private theorem count_dedupL (a : α) (l : List α) :
    (dedupL l).count a = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [dedupL]
    by_cases hb : b ∈ l
    · rw [if_pos hb, ih]
      by_cases e : a = b
      · subst e; simp [hb]
      · simp [e]
    · rw [if_neg hb, List.count_cons, ih]
      by_cases e : a = b
      · subst e; simp [hb]
      · simp [e, Ne.symm e]

/-- The elements of a multiset, `set(m)`. -/
def ofMSet (m : MSet α) : FSet α where
  val := Quotient.lift (fun l => MSet.ofList (dedupL l)) (fun l l' h =>
    MSet.ofList_eq.2 (List.perm_iff_count.2 fun a => by
      rw [count_dedupL, count_dedupL]; simp only [h.mem_iff])) m
  nodup a := by
    induction m using MSet.ind with
    | h l => show (dedupL l).count a ≤ 1; rw [count_dedupL]; split <;> omega

theorem mem_ofMSet {a : α} {m : MSet α} : Mem a (ofMSet m) ↔ m.Mem a := by
  induction m using MSet.ind with
  | h l =>
    rw [Mem, MSet.mem_iff_count]
    show 0 < (dedupL l).count a ↔ a ∈ l
    rw [count_dedupL]; split <;> simp_all

/-- The elements of a list. -/
def ofList (l : List α) : FSet α := ofMSet (.ofList l)

@[simp] theorem mem_ofList {a : α} {l : List α} : Mem a (ofList l) ↔ a ∈ l := mem_ofMSet

/-- The elements `p` holds of. -/
def filter (p : α → Bool) (s : FSet α) : FSet α where
  val := s.val.filter p
  nodup a := by rw [MSet.count_filter]; have := s.nodup a; split <;> omega

def union (s t : FSet α) : FSet α := ofMSet (s.val.add t.val)
def inter (s t : FSet α) : FSet α := s.filter fun a => decide (Mem a t)
def diff (s t : FSet α) : FSet α := s.filter fun a => !decide (Mem a t)
/-- The image `f(s)`. -/
def image (f : α → β) (s : FSet α) : FSet β := ofMSet (s.val.map f)

theorem mem_filter {a : α} {p : α → Bool} {s : FSet α} : Mem a (s.filter p) ↔ Mem a s ∧ p a = true :=
  MSet.mem_filter
theorem mem_union {a : α} {s t : FSet α} : Mem a (s.union t) ↔ Mem a s ∨ Mem a t :=
  mem_ofMSet.trans MSet.mem_add
theorem mem_inter {a : α} {s t : FSet α} : Mem a (s.inter t) ↔ Mem a s ∧ Mem a t := by
  rw [inter, mem_filter, decide_eq_true_iff]
theorem mem_diff {a : α} {s t : FSet α} : Mem a (s.diff t) ↔ Mem a s ∧ ¬ Mem a t := by
  rw [diff, mem_filter]; simp
theorem mem_image {b : β} {f : α → β} {s : FSet α} : Mem b (s.image f) ↔ ∃ a, Mem a s ∧ f a = b :=
  mem_ofMSet.trans MSet.mem_map

/-- The union of disjoint sets is their sum. -/
theorem union_diff_val (s t : FSet α) : (s.union t).val = s.val.add (t.diff s).val :=
  MSet.ext fun a => by
    rw [MSet.count_add, count_eq, count_eq, count_eq]
    simp only [mem_union, mem_diff]
    by_cases h : Mem a s <;> by_cases h' : Mem a t <;> simp [h, h']

/-- Inclusion and exclusion. -/
theorem card_union (s t : FSet α) : (s.union t).card + (s.inter t).card = s.card + t.card := by
  have h : (s.inter t) = (t.inter s) := ext fun a => by rw [mem_inter, mem_inter, and_comm]
  have hp := MSet.card_filter_not (fun a => decide (Mem a s)) t.val
  rw [h, card, union_diff_val, MSet.card_add]
  show s.val.card + (t.val.filter _).card + (t.val.filter _).card = s.val.card + t.val.card
  omega

/-- A set grown by one element. -/
theorem card_insert (s : FSet α) (a : α) :
    (s.union (.ofList [a])).card = if Mem a s then s.card else s.card + 1 := by
  have hs : card (.ofList [a] : FSet α) = 1 := rfl
  have h := card_union s (.ofList [a])
  rw [hs] at h
  split <;> rename_i ha
  · have e : s.inter (.ofList [a]) = .ofList [a] := ext fun b => by
      rw [mem_inter, mem_ofList, List.mem_singleton]
      exact ⟨And.right, fun e => ⟨e ▸ ha, e⟩⟩
    rw [e, hs] at h; omega
  · have e : s.inter (.ofList [a]) = .ofList [] := ext fun b => by
      rw [mem_inter, mem_ofList, mem_ofList, List.mem_singleton]
      exact ⟨fun e => absurd (e.2 ▸ e.1) ha, fun e => (List.not_mem_nil e).elim⟩
    rw [e] at h; exact h

theorem card_ofMSet_le (m : MSet α) : (ofMSet m).card ≤ m.card := by
  induction m using MSet.ind with
  | h l =>
    show (dedupL l).length ≤ l.length
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih => rw [dedupL]; split <;> simp only [List.length_cons] <;> omega

/-- A list holds nothing twice exactly when its set is as large as it is. -/
theorem card_ofList_eq {l : List α} : (ofList l).card = l.length ↔ l.Nodup := by
  show (dedupL l).length = l.length ↔ _
  induction l with
  | nil => simp [dedupL]
  | cons a l ih =>
    have h : (dedupL l).length ≤ l.length := card_ofMSet_le (.ofList l)
    rw [dedupL, List.nodup_cons]
    by_cases hm : a ∈ l
    · rw [if_pos hm, List.length_cons]
      exact ⟨fun H => absurd H (by omega), fun H => absurd hm H.1⟩
    · rw [if_neg hm, List.length_cons, List.length_cons, ← ih]
      exact ⟨fun H => ⟨hm, by omega⟩, fun H => by rw [H.2]⟩

end FSet

/-! ## Maps -/

/-- A finite map: its domain, and a value at exactly the keys of it. -/
structure FMap (κ ν : Type) [DecidableEq κ] where
  dom : FSet κ
  get? : κ → Option ν
  isSome_iff : ∀ k, (get? k).isSome = true ↔ dom.Mem k

namespace FMap

variable [DecidableEq κ]

theorem ext {m n : FMap κ ν} (h : ∀ k, m.get? k = n.get? k) : m = n := by
  have hd : m.dom = n.dom := FSet.ext fun k => by rw [← m.isSome_iff, ← n.isSome_iff, h k]
  have hg : m.get? = n.get? := funext h
  cases m; cases n; cases hd; cases hg; rfl

instance [DecidableEq ν] : DecidableEq (FMap κ ν) := fun m n =>
  decidable_of_iff (m.dom = n.dom ∧ (m.dom.val.all fun k => decide (m.get? k = n.get? k)) = true)
    ⟨fun ⟨hd, h⟩ => ext fun k => by
        by_cases hk : m.dom.Mem k
        · exact of_decide_eq_true (MSet.all_iff.1 h k hk)
        · have h₁ := mt (m.isSome_iff k).1 hk
          have h₂ := mt (n.isSome_iff k).1 (hd ▸ hk)
          rw [Option.not_isSome_iff_eq_none] at h₁ h₂
          rw [h₁, h₂],
      fun h => by subst h; exact ⟨rfl, MSet.all_iff.2 fun _ _ => decide_eq_true rfl⟩⟩

/-- The map with no key. -/
def empty : FMap κ ν := ⟨.ofList [], fun _ => none, fun k => by simp⟩

/-- `m[k := v]`. -/
def update (m : FMap κ ν) (k : κ) (v : ν) : FMap κ ν where
  dom := m.dom.union (.ofList [k])
  get? k' := if k' = k then some v else m.get? k'
  isSome_iff k' := by
    rw [FSet.mem_union, ← m.isSome_iff, FSet.mem_ofList, List.mem_singleton]
    split <;> simp_all

/-- `m - {k}`. -/
def remove (m : FMap κ ν) (k : κ) : FMap κ ν where
  dom := m.dom.diff (.ofList [k])
  get? k' := if k' = k then none else m.get? k'
  isSome_iff k' := by
    rw [FSet.mem_diff, ← m.isSome_iff, FSet.mem_ofList, List.mem_singleton]
    split <;> simp_all

/-- The union, Dafny's `m + n`: `n`'s value where both have one. -/
def override (m n : FMap κ ν) : FMap κ ν where
  dom := m.dom.union n.dom
  get? k := (n.get? k).or (m.get? k)
  isSome_iff k := by
    rw [FSet.mem_union, ← m.isSome_iff, ← n.isSome_iff, Option.isSome_or, Bool.or_eq_true, or_comm]

/-- `map k in s :: f k`. -/
def ofFun (s : FSet κ) (f : κ → ν) : FMap κ ν where
  dom := s
  get? k := if s.Mem k then some (f k) else none
  isSome_iff k := by split <;> simp_all

/-- The keys `p` holds of kept. -/
def filter (p : κ → Bool) (m : FMap κ ν) : FMap κ ν where
  dom := m.dom.filter p
  get? k := if p k then m.get? k else none
  isSome_iff k := by rw [FSet.mem_filter, ← m.isSome_iff]; split <;> simp_all

end FMap

end Solidity.SpecCollections
