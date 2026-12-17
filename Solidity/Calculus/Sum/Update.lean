import Solidity.Calculus.Sum.Spec
import Solidity.Calculus.TermLaws.Storage

namespace Solidity.MappingSum

/-- An empty range contributes zero, e.g. before the first balance. -/
theorem bsum_empty (f : Nat → Int) : bsum f 0 = 0 := rfl

/-- Split the last key from a nonempty interval, as in KeY's bsum rules. -/
theorem bsum_step (f : Nat → Int) (n : Nat) :
    bsum f (n+1) = bsum f n + f n := rfl

/-- An all-zero mapping has zero sum on every prefix. -/
theorem bsum_zero (n : Nat) : bsum (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bsum_step, ih, Int.add_zero]

/-- Every prefix of unsigned balances has nonnegative sum. -/
theorem bsum_nonneg {f : Nat → Int} (hf : ∀ i, 0 ≤ f i) (n : Nat) :
    0 ≤ bsum f n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => rw [bsum_step]; exact Int.add_nonneg ih (hf n)

/-- A balance within the prefix is bounded by the prefix sum. -/
theorem bsum_member {f : Nat → Int} (hf : ∀ i, 0 ≤ f i) {k n : Nat} (hk : k < n) :
    f k ≤ bsum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bsum_step]
    by_cases h : k = n
    · subst k; have := bsum_nonneg hf n; omega
    · have := ih (by omega); have := hf n; omega

/-- Replacing one summand, with every other observation framed. -/
theorem bsum_replace {f g : Nat → Int} {k : Nat}
    (frame : ∀ i, i ≠ k → g i = f i) (n : Nat) :
    bsum g n = if k < n then bsum f n - f k + g k else bsum f n := by
  induction n with
  | zero => simp only [bsum_empty, Nat.not_lt_zero, ↓reduceIte]
  | succ n ih =>
    rw [bsum_step, bsum_step, ih]
    by_cases e : n = k
    · subst n; split <;> split <;> omega
    · rw [frame n e]; split <;> split <;> omega

theorem word_bounds (k : Word) : 0 ≤ k.val ∧ k.val < ((2^256 : Nat) : Int) :=
  of_decide_eq_true k.property

theorem extend_word (f : Word → Int) (k : Word) : extend f k.val.toNat = f k := by
  have := word_bounds k
  unfold extend
  rw [dif_pos (by omega)]
  exact congrArg f (Subtype.ext (Int.toNat_of_nonneg this.1))

variable {C : Contract}

/-- A successful write of `v` changes the uint read to `v`. -/
theorem read_save {s t : Storage C} {p : SRef C (.prim .uint)} {v : Word}
    (h : s.save p (.prim v) = some t) : readWord t p = v.val := by
  unfold readWord
  rw [Storage.find_save_same h]

/-- Disjoint reads, e.g. totalSupply across a balance write. -/
theorem read_frame {s t : Storage C} {T : Ty} {p : SRef C T} {v : SVal T}
    {q : SRef C (.prim .uint)} (hd : Theory.diverges p.labels q.labels = true)
    (h : s.save p v = some t) : readWord t q = readWord s q := by
  unfold readWord
  rw [Storage.find_save_frame hd h]

/-- The selected balance is at most the sum, also after a debit. -/
theorem MapSlot.le_sum (m : MapSlot C) (s : Storage C) (k : Word) :
    readWord s (m.cell k) ≤ m.sum s := by
  let f := fun j => readWord s (m.cell j)
  have hn : ∀ i, 0 ≤ extend f i := by
    intro i
    unfold extend
    split
    · unfold f readWord
      split
      · exact PrimTy.uint_nonneg _
      · exact Int.le_refl _
    · exact Int.le_refl _
  have h := bsum_member hn (k := k.val.toNat) (n := 2^256) (by have := word_bounds k; omega)
  rw [extend_word] at h
  exact h

/-- `m[k] = v` subtracts the old value exactly once, including for overwrites. -/
theorem MapSlot.sum_save (m : MapSlot C) (s t : Storage C) (k v : Word)
    (h : s.save (m.cell k) (.prim v) = some t) :
    m.sum t = m.sum s - readWord s (m.cell k) + v.val := by
  let f := fun (a : Storage C) j => readWord a (m.cell j)
  have frame : ∀ i, i ≠ k.val.toNat → extend (f t) i = extend (f s) i := by
    intro i hi
    unfold extend
    split
    · rename_i hlt
      let j : Word := ⟨i, PrimTy.inRange_uint_of_lt hlt⟩
      have ne : k ≠ j := by
        intro e
        apply hi
        rw [e]
        exact (Int.toNat_natCast i).symm
      apply read_frame _ h
      unfold SRef.labels
      change Theory.diverges [.root m.name, .key ⟨.uint, k⟩]
        [.root m.name, .key ⟨.uint, j⟩] = true
      simp [Theory.diverges, ne]
    · rfl
  have e := bsum_replace frame (2^256)
  rw [if_pos (by have := word_bounds k; omega), extend_word, extend_word] at e
  exact e.trans (congrArg (fun x => m.sum s - readWord s (m.cell k) + x) (read_save h))

/-- Mapping reads are total, even for an absent key with a nonzero default. -/
theorem MapSlot.total (m : MapSlot C) (s : Storage C) (k : Word) :
    ∃ v : Word, s.find (m.cell k) = some (.prim v) := by
  change ∃ v : Word, (s.get m.typed).find (.key k .nil) = some (.prim v)
  cases s.get m.typed with
  | map entries d =>
    rw [SVal.find_key]
    split
    · rename_i x _
      cases x
      exact ⟨_, rfl⟩
    · cases d
      exact ⟨_, rfl⟩

/-- All keys of a newly deployed mapping read zero. -/
theorem MapSlot.initial (m : MapSlot C) : m.sum (Storage.init C) = 0 := by
  unfold MapSlot.sum
  refine Eq.trans ?_ (bsum_zero (2^256))
  apply congrArg (fun f => bsum f (2^256))
  funext i
  unfold extend
  split
  · unfold readWord Storage.find Storage.init
    dsimp only [MapSlot.cell]
    have hd : SVal.dflt MapTy = .map .nil (.prim (PrimTy.dflt .uint)) := rfl
    rw [SFields.dflt_get m.typed, hd, SVal.find_key, SMap.toList_nil]
    rfl
  · rfl

/-- Framing a whole mapping, e.g. across an allowance update. -/
theorem MapSlot.frame (m : MapSlot C) {s t : Storage C} {T : Ty}
    {p : SRef C T} {x : SVal T} (ne : p.root ≠ m.name) (hs : s.save p x = some t) :
    m.sum t = m.sum s := by
  unfold MapSlot.sum
  congr 2
  funext i
  apply read_frame _ hs
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]
  exact ne

end Solidity.MappingSum
