import Solidity.Examples.Stress.Base64Lib.Import
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Closers

/-!
# `Base64Lib`: the functions over words

The specifications of the constructor, `transferOwnership`, `setMaxInput`,
`setPaused` and `encodedLength` (`spec!`, from the source's NatSpec clauses).
Each clause of `sextet` is proved as a goal of its own: `spec!{ sextet }`
elaborates, but no closer proved it within the standard budget.
"Nothing else changes" ranges over the contract's state variables.

The three owner functions carry `assignable`, whose frame ranges over
`mapping(uint256 => string) texts`. The standard closer leaves the elements of
`texts[k]` open, since it does not turn `j < texts[k].length` into a bounds check;
`index_below` is that step and `frame_close` applies it.
-/

namespace Solidity.Examples.Stress.Base64Lib
local instance specsContract : InContract := ⟨Base64Lib⟩
open scoped Scoped

section Frame
variable {C : Contract} {E : Ty} {st : Storage C}

/-- The length goal the closer leaves: on a total path the length is defined, and equal to itself. -/
theorem len_same (r : SRef C (.ref (.array E))) (h : r.path.total = true) :
    ∃ a, st.len r = some a ∧ ∃ b, st.len r = some b ∧ a.val = b.val := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total st r h)
  have hl : ∃ n, st.len r = some n :=
    ⟨_, by simp only [Storage.len, hv, Option.bind_eq_bind, Option.bind_some]; rfl⟩
  exact hl.elim fun n hl => ⟨n, hl, n, hl, rfl⟩

/-- An index below a storage array's length is in bounds and names an element. -/
theorem index_below {r : SRef C (.ref (.array E))} {n i : Int} {hn hi}
    (h : st.len r = some ⟨n, hn⟩) (hij : i < n) :
    st.checkIndex r (.arr .dyn) ⟨i, hi⟩ = some () ∧
      ∃ a, st.find (r.append (.at ⟨i, hi⟩ .nil)) = some a := by
  rw [Storage.find_append]
  simp only [Storage.len, Storage.checkIndex, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨v, hv, hn'⟩ := h
  rw [hv]
  revert hn'
  cases v with
  | @array _ k e sh hk =>
    intro hn'
    have h0 : 0 ≤ i := PrimTy.uint_nonneg ⟨i, hi⟩
    have h1 : (k : Int) = n := congrArg Subtype.val (Option.some.inj hn')
    have hk2 : i.toNat < k := by omega
    have hl : i.toNat < (e.toList ++ sh.toList).length := by
      rw [List.length_append, SVec.length_toList]; omega
    refine ⟨⟨_, rfl, if_pos hk2⟩, (e.toList ++ sh.toList)[i.toNat], _, rfl, ?_⟩
    rw [SVal.find_at, List.getElem?_eq_getElem hl]
    rfl
end Frame

/-- The element goal the closer leaves of a frame over a mapping to byte strings. -/
theorem elem_same {C : Contract} {st : Storage C} {x : Name} {k : PrimTy}
    {hx : C.rootType x = some (.ref (.mapping k (.ref (.array .uint))))} {key : k.Denote}
    {n i : Int} {hn hi} {P : Prop}
    (h : st.len ((SRef.ofRoot x hx).append (.key key .nil)) = some ⟨n, hn⟩) (hij : i < n) :
    ∃ a, st.find ((SRef.ofRoot x hx).append (.key key (.at ⟨i, hi⟩ .nil))) = some a ∧
      st.checkIndex ((SRef.ofRoot x hx).append (.key key .nil)) (.arr .dyn) ⟨i, hi⟩ = some () ∧
      ∃ b, st.find ((SRef.ofRoot x hx).append (.key key (.at ⟨i, hi⟩ .nil))) = some b ∧
        (P → a.view.val = b.view.val) := by
  obtain ⟨hc, a, ha⟩ := index_below (hi := hi) h hij
  have ha' : st.find ((SRef.ofRoot x hx).append (.key key (.at ⟨i, hi⟩ .nil))) = some a := by
    rw [← ha, SRef.append_append, Path.append_key, Path.append_nil]
  exact ⟨a, ha', hc, a, ha', fun _ => rfl⟩

/-- Close what the element frame of a `mapping(uint256 => string)` leaves. -/
macro "frame_close" : tactic => `(tactic| first
  | exact len_same _ (CloseS.total_ofRoot_append _ _ _ rfl)
  | (rename Storage.len _ _ = some _ => hl
     rename _ < _ => hj
     first | exact (index_below hl hj).1 | exact elem_same hl hj))

/-! ## Constructor and owner functions -/

/-- A deployment that returns: the sender owns the contract, the limit is the argument, at most 24576. -/
theorem constructor_spec : ⊢ spec!{ constructor } := by sol_prove

/-- `transferOwnership`: the old owner called, the new one is not zero, nothing else changes. -/
theorem transferOwnership_spec : ⊨ᶠ spec!{ transferOwnership } := by
  sol_spec_try
  all_goals frame_close

/-- `setMaxInput`: the owner called, the limit is `newMax`, nothing else changes. -/
theorem setMaxInput_spec : ⊨ᶠ spec!{ setMaxInput } := by
  sol_spec_try
  all_goals frame_close

/-- `setPaused`: the owner called, the flag is `value`, nothing else changes. -/
theorem setPaused_spec : ⊨ᶠ spec!{ setPaused } := by
  sol_spec_try
  all_goals frame_close

/-- The owner's call succeeds. -/
theorem transferOwnership_succeeds : ⊢ dl!{ owner = msg.sender → ¬(a = 0) →
    ⟨ transferOwnership(a); ⟩ owner = a } := by sol_prove
theorem setMaxInput_succeeds : ⊢ dl!{ owner = msg.sender → n <= 24576 →
    ⟨ setMaxInput(n); ⟩ maxInput = n } := by sol_prove
theorem setPaused_succeeds : ⊢ dl!{ ∀ bool b; (owner = msg.sender →
    ⟨ setPaused(b); ⟩ paused = b) } := by sol_prove

/-- Anyone else's call reverts, and so does a zero owner or a limit above 24576. -/
theorem transferOwnership_notOwner : ⊢ dl!{ ¬(owner = msg.sender) →
    [ transferOwnership(a); ] false } := by sol_prove
theorem transferOwnership_zero : ⊢ dl!{ [ transferOwnership(0); ] false } := by sol_prove
theorem setMaxInput_notOwner : ⊢ dl!{ ¬(owner = msg.sender) →
    [ setMaxInput(n); ] false } := by sol_prove
theorem setMaxInput_tooHigh : ⊢ dl!{ n > 24576 → [ setMaxInput(n); ] false } := by sol_prove
theorem setPaused_notOwner : ⊢ dl!{ ∀ bool b; (¬(owner = msg.sender) →
    [ setPaused(b); ] false) } := by sol_prove

/-! ## `encodedLength` -/

/-- `encodedLength(n)` is `4 * (n / 3)`, and one group more where 3 does not divide `n`. -/
theorem encodedLength_spec : ⊨ᶠ spec!{ encodedLength } := by
  sol_symex
  sol_spec_prep
  all_goals simp (discharger := omega) only
    [Int.tdiv_eq_ediv_of_nonneg, Int.tmod_eq_emod_of_nonneg] at *
  all_goals omega

/-- Within the hard limit it returns (`n + 2` does not overflow). -/
theorem encodedLength_returns : ⊢ dl!{ n <= 24576 →
    ⟨ uint256 r = encodedLength(n); ⟩ r = 4 * ((n + 2) / 3) } := by sol_auto

/-- Above `2^256 - 3` the addition overflows and it reverts. -/
theorem encodedLength_overflow : ⊨ᶠ dl!{
    n > 115792089237316195423570985008687907853269984665640564039457584007913129639933 →
    [ uint256 r = encodedLength(n); ] false } := by sol_spec_try

/-! ## `sextet` -/

/-- Every returned value has 6 bits. -/
theorem sextet_bound : ⊢ dl!{ [ uint256 r = sextet(uint8(c)); ] r < 64 } := by sol_prove

/-- The three ranges and the two symbols of the alphabet: each call returns its value. -/
theorem sextet_upper : ⊢ dl!{ c >= 65 → c <= 90 →
    ⟨ uint256 r = sextet(uint8(c)); ⟩ r = c - 65 } := by sol_prove
theorem sextet_lower : ⊢ dl!{ c >= 97 → c <= 122 →
    ⟨ uint256 r = sextet(uint8(c)); ⟩ r = c - 71 } := by sol_prove
theorem sextet_digit : ⊢ dl!{ c >= 48 → c <= 57 →
    ⟨ uint256 r = sextet(uint8(c)); ⟩ r = c + 4 } := by sol_prove
theorem sextet_symbols : ⊢ dl!{ ⟨ uint256 r = sextet(43); uint256 s = sextet(47); ⟩
    (r = 62 ∧ s = 63) } := by sol_prove

/-- Any other character reverts: a call that returns had one of the 64. -/
theorem sextet_rejects : ⊢ dl!{ [ uint256 r = sextet(uint8(c)); ] (c < 256 →
    ((c >= 65 ∧ c <= 90) ∨ (c >= 97 ∧ c <= 122) ∨ (c >= 48 ∧ c <= 57) ∨ c = 43 ∨ c = 47)) } := by
  sol_prove

/-- info: 'Solidity.Examples.Stress.Base64Lib.setMaxInput_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setMaxInput_spec
/-- info: 'Solidity.Examples.Stress.Base64Lib.encodedLength_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encodedLength_spec
/-- info: 'Solidity.Examples.Stress.Base64Lib.sextet_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sextet_rejects

end Solidity.Examples.Stress.Base64Lib
