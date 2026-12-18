import Solidity.Calculus.Sum.Spec
import Solidity.Calculus.TermLaws.Storage

namespace Solidity.MappingSum
variable {C : Contract} {s t : Storage C} {p : SRef C (.prim .uint)}
/-- No keys contribute. -/ theorem bsum_empty (f : Nat → Int) : bsum f 0 = 0 := rfl
/-- Split off the last balance. -/ theorem bsum_step (f : Nat → Int) (n : Nat) : bsum f (n+1) = bsum f n + f n := rfl
/-- Sum of zero balances. -/ theorem bsum_zero (n : Nat) : bsum (fun _ => 0) n = 0 := by
  induction n with | zero => rfl | succ n ih => rw [bsum_step, ih, Int.add_zero]
/-- Peel the last key. The modified key contributes a delta exactly once. -/
theorem bsum_replace {f g : Nat → Int} {k : Nat} (frame : ∀ i, i ≠ k → g i = f i) (n : Nat) :
    bsum g n = if k < n then bsum f n - f k + g k else bsum f n := by
  induction n with
  | zero => simp only [bsum_empty, Nat.not_lt_zero, ↓reduceIte]
  | succ n ih =>
    rw [bsum_step, bsum_step, ih]
    by_cases e : n = k
    · subst n; split <;> split <;> omega
    · rw [frame n e]; split <;> split <;> omega
/-- Range of a uint. -/ theorem word_bounds (k : Word) : 0 ≤ k.val ∧ k.val < Semantics.uintBound := of_decide_eq_true k.property
/-- Range of a slot read. -/ theorem bounds (s : Storage C) (p : SRef C (.prim .uint)) :
    0 ≤ readWord s p ∧ readWord s p < Semantics.uintBound := by
  unfold readWord; split; exact word_bounds _; decide
/-- Typed keys retain their reads. -/ theorem extend_word (f : Word → Int) (k : Word) : extend f k.val.toNat = f k := by
  have h := word_bounds k; unfold Semantics.uintBound at h
  unfold extend; rw [dif_pos (by omega)]; exact congrArg f (Subtype.ext (Int.toNat_of_nonneg h.1))
/-- Read back m[k] = v. -/ theorem read_save {v : Word} (h : s.save p (.prim v) = some t) : readWord t p = v.val := by
  unfold readWord; rw [Storage.find_save_same h]
/-- Frame disjoint slots. -/ theorem read_frame {T : Ty} {r : SRef C T} {v : SVal T}
    (hd : Theory.diverges r.labels p.labels = true) (h : s.save r v = some t) :
    readWord t p = readWord s p := by unfold readWord; rw [Storage.find_save_frame hd h]
namespace MapSlot
variable (m : MapSlot C)
/-- Every m[k] read succeeds, including keys without an explicit entry. -/
theorem total (s : Storage C) (k : Word) : (s.find (m.cell k)).isSome = true := by
  change ((s.get m.typed).find (.key k .nil)).isSome = true
  cases s.get m.typed with
  | map entries d => rw [SVal.find_key]; split <;> rfl
/-- Every balance is at most the sum, also in the intermediate store of a self-transfer. -/
theorem le_sum (s : Storage C) (k : Word) : readWord s (m.cell k) ≤ m.sum s := by
  let f := extend fun j => readWord s (m.cell j)
  have hn (i) : 0 ≤ f i := by unfold f extend; split; exact (bounds _ _).1; omega
  have aux (n) : 0 ≤ bsum f n ∧ ∀ i, i < n → f i ≤ bsum f n := by
    induction n with
    | zero => simp only [bsum_empty, Int.le_refl, Nat.not_lt_zero, false_implies, implies_true, and_self]
    | succ n ih =>
      rw [bsum_step]; refine ⟨Int.add_nonneg ih.1 (hn n), fun i hi => ?_⟩
      by_cases e : i = n
      · subst i; omega
      · have := ih.2 i (by omega); have := hn n; omega
  have h := word_bounds k; unfold Semantics.uintBound at h
  have he := (aux (2^256)).2 k.val.toNat (by omega)
  unfold f at he; rw [extend_word] at he; exact he
/-- Overwriting a cell subtracts its previous observation, even with repeated keys. -/
theorem sum_save (s t : Storage C) (k v : Word) (h : s.save (m.cell k) (.prim v) = some t) :
    m.sum t = m.sum s - readWord s (m.cell k) + v.val := by
  let f := fun (a : Storage C) j => readWord a (m.cell j)
  have frame : ∀ i, i ≠ k.val.toNat → extend (f t) i = extend (f s) i := by
    intro i hi; unfold extend; split
    · rename_i hlt
      let j : Word := ⟨i, PrimTy.inRange_uint_of_lt hlt⟩
      have ne : k ≠ j := by intro e; apply hi; rw [e]; exact (Int.toNat_natCast i).symm
      apply read_frame _ h; unfold SRef.labels
      change Theory.diverges [.root m.name, .key ⟨.uint, k⟩] [.root m.name, .key ⟨.uint, j⟩] = true
      simp [Theory.diverges, ne]
    · rfl
  have e := bsum_replace frame (2^256)
  have hk := word_bounds k; unfold Semantics.uintBound at hk
  rw [if_pos (by omega), extend_word, extend_word] at e
  exact e.trans (congrArg (fun x => m.sum s - readWord s (m.cell k) + x) (read_save h))
/-- Zero balances at deployment. -/ theorem initial : m.sum (Storage.init C) = 0 := by
  unfold sum; refine Eq.trans ?_ (bsum_zero (2^256)); apply congrArg (fun f => bsum f (2^256))
  funext i; unfold extend; split
  · unfold readWord Storage.find Storage.init; dsimp only [cell]
    have hd : SVal.dflt MapTy = .map .nil (.prim (PrimTy.dflt .uint)) := rfl
    rw [SFields.dflt_get m.typed, hd, SVal.find_key, SMap.toList_nil]; rfl
  · rfl
/-- Frame balanceOf on other roots. -/ theorem frame {T : Ty} {r : SRef C T} {x : SVal T} (ne : r.root ≠ m.name)
    (hs : s.save r x = some t) : m.sum t = m.sum s := by
  unfold sum; congr 2; funext i; apply read_frame _ hs
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact ne
end MapSlot
end Solidity.MappingSum
