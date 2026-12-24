import Solidity.Calculus.Sum.Formula

/-! # The own-token clauses keep `sum(M) == S`, once for every contract -/
namespace Solidity.TokenSpec
open MappingSum
variable {C : Contract} {m : MapSlot C} {p : SRef C (.prim .uint)} {s t : Storage C}
/-- A declared operation on an own token, its operands evaluated on entry. -/
inductive Effect where
  | moves (a x y : Word) | mints (a x : Word) | burns (a x : Word) | none
/-- `M[k]`. -/
abbrev bal (m : MapSlot C) (s : Storage C) (k : Word) : Int := readWord s (m.cell k)
/-- What the clauses of `OwnToken.ensures` say of the storage before and after a call. -/
def Effect.Holds (m : MapSlot C) (p : SRef C (.prim .uint)) (s t : Storage C) : Effect → Prop
  | .moves a x y => a.val ≤ bal m s x ∧
      (x ≠ y → bal m t x = bal m s x - a.val ∧ bal m t y = bal m s y + a.val) ∧
      (x = y → bal m t x = bal m s x) ∧ (∀ k, k ≠ x ∧ k ≠ y → bal m t k = bal m s k) ∧
      readWord t p = readWord s p
  | .mints a x => bal m t x = bal m s x + a.val ∧ (∀ k, k ≠ x → bal m t k = bal m s k) ∧
      readWord t p = readWord s p + a.val
  | .burns a x => a.val ≤ bal m s x ∧ bal m t x = bal m s x - a.val ∧
      (∀ k, k ≠ x → bal m t k = bal m s k) ∧ readWord t p = readWord s p - a.val
  | .none => (∀ k, bal m t k = bal m s k) ∧ readWord t p = readWord s p
private def total (f : Word → Int) : Int := bsum (extend f) (2^256)
private theorem sum_eq : m.sum s = total (bal m s) := rfl
/-- Changing one summand changes the sum by the difference. -/
private theorem total_replace {f g : Word → Int} (k : Word) (frame : ∀ j, j ≠ k → g j = f j) :
    total g = total f - f k + g k := by
  have hk := word_bounds k; unfold Semantics.uintBound at hk
  have e := bsum_replace (f := extend f) (g := extend g) (k := k.val.toNat) (fun i hi => by
    unfold extend; split
    · exact frame _ fun e => hi (by rw [← e]; exact (Int.toNat_natCast i).symm)
    · rfl) (2^256)
  rwa [if_pos (by omega), extend_word, extend_word] at e
/-- One operation keeps the invariant. -/
theorem Effect.keeps {e : Effect} (h : e.Holds m p s t) (inv : equals m p s) : equals m p t := by
  unfold equals at *
  rw [sum_eq] at *
  cases e with
  | moves a x y =>
    obtain ⟨_, two, one, rest, sup⟩ := h
    rw [sup, ← inv]
    by_cases e : x = y
    · subst e
      exact congrArg total (funext fun k => if hk : k = x then hk ▸ one rfl else rest k ⟨hk, hk⟩)
    · obtain ⟨hx, hy⟩ := two e
      -- the receiver first, then the sender
      let mid : Word → Int := fun k => if k = y then bal m t y else bal m s k
      have h₁ : total mid = _ := total_replace y fun j hj => if_neg hj
      have h₂ : total (bal m t) = _ := total_replace (f := mid) x fun j hj =>
        if hy' : j = y then by subst hy'; exact (if_pos rfl).symm
        else (rest j ⟨hj, hy'⟩).trans (if_neg hy').symm
      rw [h₂, h₁, show mid x = _ from if_neg e, show mid y = _ from if_pos rfl, hx, hy]
      generalize total (bal m s) = z
      omega
  | mints a x =>
    rw [total_replace x h.2.1, inv, h.1, h.2.2]
    generalize readWord s p = z; omega
  | burns a x =>
    rw [total_replace x h.2.2.1, inv, h.2.1, h.2.2.2]
    generalize readWord s p = z; omega
  | none => rw [h.2, ← inv]; exact congrArg total (funext h.1)
/-- A list of operations, each storage change meeting its operation's clauses. -/
inductive Changes (m : MapSlot C) (p : SRef C (.prim .uint)) :
    Storage C → List Effect → Storage C → Prop
  | nil {s : Storage C} : Changes m p s [] s
  | cons {s t u : Storage C} {e : Effect} {es : List Effect} :
      e.Holds m p s t → Changes m p t es u → Changes m p s (e :: es) u
/-- Conservation, for any contract and any list of declared operations. -/
theorem Changes.keeps {es : List Effect} (h : Changes m p s es t) (inv : equals m p s) :
    equals m p t := by
  induction h with
  | nil => exact inv
  | cons h _ ih => exact ih (Effect.keeps h inv)
end Solidity.TokenSpec
