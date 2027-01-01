import Solidity.Calculus.SpecCollections.Sets

/-!
# The laws of sets and multisets, used

A rule rewrites a whole term; a condition it rewrites still holds.
-/

namespace Solidity.Examples.SpecCollections.Sets

open Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {p : PrimTy} {σ : State C Γ} {ρ : CEnv Δ}
  (s t : CTm C Γ Δ (.seq p)) (i j : CTm C Γ Δ .int) (S T : CTm C Γ Δ (.set p))
  (m n : CTm C Γ Δ (.mset p)) (x y : CTm C Γ Δ (.val p))

/-! ## Members of sets -/

/-- No value is in the empty set. -/
example : ¬ (dl{cfml x ∈ set[(.seq : Dom (.seq p) p)](seqEmpty)}).sat σ ρ := fun h =>
  nomatch elementOfEmpty x σ ρ _ h

/-- The only member of `set([y])` is `y`. -/
example (h : (dl{cfml x ∈ set([y])}).sat σ ρ) : (dl{cfml x == y}).sat σ ρ :=
  elementOfSingleton x y σ ρ _ h

/-- A member of the set of `s` is one of `s`. -/
example (h : (dl{cfml x ∈ set(s)}).sat σ ρ) : (dl{cfml x ∈ s}).sat σ ρ :=
  elementOfSetOf .seq x s σ ρ _ h

/-- A member of the common part is a member of the whole. -/
example (h : (dl{cfml x ∈ (S ∩ T)}).sat σ ρ) : (dl{cfml x ∈ S}).sat σ ρ ∧ (dl{cfml x ∈ T}).sat σ ρ := by
  have h : (dl{cfml (x ∈[.set] S) ∧ (x ∈[.set] T)}).sat σ ρ := elementOfIntersect x S T σ ρ _ h
  exact sat_and.1 h

/-- What a union and a difference say of a member. -/
example : dl{cterm x ∈ (S ∪ T) ⇝ (x ∈ S) ∨ (x ∈ T)} ∧ dl{cterm x ∈ (S \ T) ⇝ (x ∈ S) ∧ ¬(x ∈ T)} :=
  ⟨elementOfUnion x S T, elementOfSetMinus x S T⟩

/-- Two sets with the same members are equal. -/
example (hS : (CFml.wd S).sat σ ρ) (hT : (CFml.wd T).sat σ ρ)
    (h : (dl{cfml (∀ x : p; x ∈ ‹S.up› -> x ∈ ‹T.up›)}).sat σ ρ)
    (h' : (dl{cfml (∀ x : p; x ∈ ‹T.up› -> x ∈ ‹S.up›)}).sat σ ρ) : (dl{cfml S == T}).sat σ ρ :=
  (equalityToElementOf S T σ ρ).2
    ⟨(subsetToElementOf S T σ ρ).2 ⟨hS, hT, h⟩, (subsetToElementOf T S σ ρ).2 ⟨hT, hS, h'⟩⟩

/-! ## Cardinalities -/

/-- The counter of a member list: one more exactly for a new member. -/
example : dl{cterm |set(s) ∪ set([x])| ⇝ (x ∈ set(s)) ? |set(s)| : |set(s)| + 1} :=
  cardOfInsert _ x

/-- Two sets together, and the set of a sequence against its length. -/
example (h : (CFml.wd s).sat σ ρ) : dl{cterm |S ∪ T| + |S ∩ T| ⇝ |S| + |T|} ∧
    (dl{cfml |set(s)| <= |s|}).sat σ ρ := ⟨cardOfUnion S T, (cardOfSetOf .seq s σ ρ).2 h⟩

/-- The multiset of a sequence counts repetitions, so it is as large as the sequence. -/
example : dl{cterm |multiset(s)| ⇝ |s|} ∧ dl{cterm |m ⊎ n| ⇝ |m| + |n|} :=
  ⟨cardOfMsetOf .seq s, cardOfMsetUnion m n⟩

/-! ## Multiplicities -/

/-- A member occurs at least once. -/
example (h : (dl{cfml x ∈ m}).sat σ ρ) : (dl{cfml 0 < count(m, x)}).sat σ ρ :=
  elementOfMset x m σ ρ _ h

/-- One element more in a sequence is one occurrence more. -/
example : dl{cterm multiset(s ++ [x]) ⇝ multiset(s) ⊎ multiset([x])} ∧
    dl{cterm count(multiset(s) ⊎ multiset([x]), y) ⇝ count(multiset(s), y) + count(multiset([x]), y)} ∧
    dl{cterm count(multiset([x]), y) ⇝ (x == y) ? 1 : 0} :=
  ⟨msetOfSeqConcat s _, countOfMsetUnion _ _ y, countOfSingleton x y⟩

/-- The smaller multiplicity, the difference down to zero, and one set outright. -/
example : dl{cterm count(m ⊓ n, x) ⇝ (count(m, x) <= count(n, x)) ? count(m, x) : count(n, x)} ∧
    dl{cterm count(m ∸ n, x) ⇝ (count(n, x) <= count(m, x)) ? count(m, x) - count(n, x) : 0} ∧
    dl{cterm count(msetUpdate(m, x, i), y) ⇝ (y == x) ? i : count(m, y)} :=
  ⟨countOfMsetInter m n x, countOfMsetMinus m n x, countOfMsetUpd m x y i⟩

/-- Equal multisets count every value alike. -/
example (h : (dl{cfml m == n}).sat σ ρ) :
    (dl{cfml (∀ x : p; count(‹m.up›, x) == count(‹n.up›, x))}).sat σ ρ :=
  ((equalityToCount m n σ ρ).1 h).2.2

/-! ## Updates of a sequence -/

/-- An update takes one occurrence of the old element and adds one of the new. -/
example : dl{cterm count(multiset(s[i := x]), y) ⇝
    (count(multiset(s), y) - ((s[i] == y) ? 1 : 0)) + ((x == y) ? 1 : 0)} := countOfSeqUpd s i x y

/-- Two elements exchanged, by two updates in a row, keep the multiset. -/
example (h : (CFml.wd dl{cterm multiset(s[i := s[j]][j := s[i]])}).sat σ ρ) :
    (dl{cfml multiset(s[i := s[j]][j := s[i]]) == multiset(s)}).sat σ ρ :=
  let ⟨a, h⟩ := sat_wd.1 h
  sat_eq.2 ⟨a, h, seqSwapPreservesMultiset s i j σ ρ a h⟩

end Solidity.Examples.SpecCollections.Sets
