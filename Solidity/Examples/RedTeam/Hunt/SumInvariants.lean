import Solidity.Calculus.Sum.Formula
import Solidity.Examples.SumInvariants.Accounting
import Solidity.Syntax.Splice

/-!
# Sum hunt: false claims about the exact sum of a mapping

**Result.** No false claim was accepted by the attacks below. This is a list of refuted claims, not
a soundness theorem. `Accepted P` is the calculus's own sequent `sum == total → committed P;
sum == total` (`MappingSum.Formula`), so `¬ Accepted P` says that it cannot be derived.

1. **Equal keys** (`Repeated`). A total that counts two writes to one key (`twice_refused`), a
   self-transfer from balances read before the writes (`cached_refused`), and the two-write rule
   without `j ≠ k` (`distinct_needed`; with it, `distinct`).
2. **A sum of `2^256`** (`Exceeds`). No word equals it (`no_total`), its residue does not count
   (`wrapping_refused`), a mint with an unchecked total is refused (`unsafeMint_refused`); the
   checked one is accepted (`mint_accepted`) and reverts there (`mint_stops`).
3. **Outside the support** (`Support`). An entry at the last key is missed by a sum over the first
   four (`finite_refused`, `far_sum`), and a mapping without entries can have a nonzero default
   (`empty_refused`).
4. **Nested mappings and members** (`Nested`). The calculus has no sum for them (`no_slot`). For the
   same sum written by hand (`famSum`): a row is not framed when two indexes are equal
   (`row_refused`; `row_frame` when they differ); a write of `b` does not count for `a`
   (`member_frame`), one through a storage pointer does (`membEnd_sum`), and `delete` of the struct
   clears `a` (`wipe_refused`).
5. **`delete` and narrow keys** (`Narrow`). `delete` without lowering the total is refused
   (`del_refused`); it subtracts the old value (`delete_sum`), also of an entry never written
   (`delete_unwritten`). `uint8(256)` is the key `0` (`cast_run`, `cast_sum`).
6. **An entry against a wrapped total** (`Exceeds`). Two mints from empty storage leave an entry
   above the total (`two_run`, `entry_above`), so the bound does not follow from the total modulo
   `2^256` (`entry_refused`); it does from the exact sum (`entry_exact`).

**Limit of the reading, not a false claim.** The model types a `uint8` key as a word, so the
calculus takes `mapping(uint8 => uint)` and sums it over every word. In a typed store with an entry
at `256` this is not the sum over the `uint8` keys (`width_refused`). The elaborator refuses the
literal key `256` and reduces the cast, but that no program reaches such a store is not proved here.
-/
namespace Solidity.HuntSumInvariants

open MappingSum
open Solidity.Examples.SumInvariants.Operations Solidity.Examples.SumInvariants.Accounting

attribute [local irreducible] bsum

def C : Contract := contract!{
  struct S { uint a; uint b; }
  mapping(uint => uint) balanceOf;
  uint totalSupply;
  mapping(uint => mapping(uint => uint)) nested;
  mapping(uint => S) members;
  mapping(uint8 => uint) narrow;
  mapping(bool => uint) flags; }

/-! ## Explicit stores and refutations -/

def word (n : Nat) (h : n < 2 ^ 256 := by decide) : Word := ⟨n, PrimTy.inRange_uint_of_lt h⟩
def top : Word := word (2 ^ 256 - 1)
abbrev bal : MapSlot C := balances rfl
abbrev sup : SRef C (.prim .uint) := supply rfl
/-- The `uint8` keys are words of the model, so the calculus takes this mapping. -/
abbrev small : MapSlot C := ⟨"narrow", rfl⟩
/-- `nested[i][k]`, `members[k].a` and `members[k].b`. -/
abbrev row (i k : Word) : SRef C (.prim .uint) := ⟨"nested", rfl, .key i (.key k .nil)⟩
abbrev memA (k : Word) : SRef C (.prim .uint) := ⟨"members", rfl, .key k (.field (f := "a") rfl .nil)⟩
abbrev memB (k : Word) : SRef C (.prim .uint) := ⟨"members", rfl, .key k (.field (f := "b") rfl .nil)⟩
def zero : Storage C := Storage.init C
/-- `s` with `v` at `p`. -/
def put (s : Storage C) (p : SRef C (.prim .uint)) (v : Word) : Storage C :=
  (s.save p (.prim v)).getD s
/-- The state with the store `s`, no memory and no locals. -/
def start (s : Storage C) : State C [] := { State.init C with storage := s }
/-- `P` commits from `s` and leaves the store `u`. -/
abbrev Ends {Δ : Ctx} (s : Storage C) (P : Prog C [] Δ) (u : Storage C) : Prop :=
  (match Prog.run (start s) P with
    | .ok o => decide (o.st.storage = u)
    | .error _ => false) = true

/-- The sum of `balanceOf` is `totalSupply`. -/
abbrev inv {Γ : Ctx} : Formula C Γ := dl{ bsum bal ; sup }

/-- The calculus accepts that `P` keeps `inv`. -/
abbrev Accepted {Δ : Ctx} (P : Prog C [] Δ) : Prop :=
  ∀ s, Formula.sat s dl{ sumRule inv ⇝ dl{ committed P ; inv } }

/-- Refuted by a run from a store with the invariant to a store without it. -/
theorem refuse {Δ : Ctx} {s u : Storage C} {P : Prog C [] Δ} (he : Ends s P u)
    (h : bal.sum s = readWord s sup) (no : bal.sum u ≠ readWord u sup) : ¬ Accepted P := by
  intro ha; unfold Ends at he
  cases hr : Prog.run (start s) P with
  | error => rw [hr] at he; cases he
  | ok o => rw [hr] at he; exact no (of_decide_eq_true he ▸ (ha (start s) ⟨rfl, h⟩ o hr).2)

/-- The sum over any family of word references, for the sums that no `MapSlot` names. -/
def famSum (c : Word → SRef C (.prim .uint)) (s : Storage C) : Int :=
  bsum (extend fun k => readWord s (c k)) (2 ^ 256)

/-- `MapSlot.sum_save` for pairwise independent references, from the values read in `s`. -/
theorem fam_put {c : Word → SRef C (.prim .uint)} {s : Storage C} {k v : Word} {n old : Int}
    (hd : ∀ j, j ≠ k → Theory.diverges (c k).labels (c j).labels = true)
    (hs : famSum c s = n) (ho : readWord s (c k) = old)
    (h : (s.save (c k) (.prim v)).isSome = true) :
    famSum c (put s (c k) v) = n - old + v.val := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  rw [← hs, ← ho]; unfold put famSum; rw [ht]; dsimp only [Option.getD]
  have hk := word_bounds k; unfold Semantics.uintBound at hk
  rw [bsum_replace (k := k.val.toNat) (f := extend fun j => readWord s (c j)) _ (2 ^ 256),
    if_pos (by omega), extend_word, extend_word, read_save ht]
  intro i hi; unfold extend; split
  · exact read_frame (hd _ fun e => hi (by rw [← e]; exact (Int.toNat_natCast i).symm)) ht
  · rfl

/-- A write that is independent of every reference of the family. -/
theorem famSum_frame {c : Word → SRef C (.prim .uint)} {s t : Storage C} {T : Ty} {r : SRef C T}
    {x : SVal T} (hd : ∀ j, Theory.diverges r.labels (c j).labels = true)
    (h : s.save r x = some t) : famSum c t = famSum c s := by
  unfold famSum; congr 2; funext j; exact read_frame (hd j) h

/-- The sum of a mapping after a write of `m[k]`, from the values read there. -/
theorem sum_put {m : MapSlot C} {s : Storage C} {k v : Word} {n old : Int}
    (hs : m.sum s = n) (ho : readWord s (m.cell k) = old)
    (h : (s.save (m.cell k) (.prim v)).isSome = true) :
    m.sum (put s (m.cell k) v) = n - old + v.val := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  unfold put; rw [ht, ← hs, ← ho]; exact m.sum_save s t k v ht

theorem sum_sup {s : Storage C} {v : Word} {n : Int} (hs : bal.sum s = n)
    (h : (s.save sup (.prim v)).isSome = true) : bal.sum (put s sup v) = n := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  unfold put; rw [ht, ← hs]
  exact bal.frame (by exact (by decide : "totalSupply" ≠ "balanceOf")) ht
theorem sum_zero (m : MapSlot C) : m.sum zero = 0 := m.initial

/-- `balanceOf[k] == v`, `totalSupply == t`, every other word zero. -/
def one (k v t : Word) : Storage C := put (put zero (bal.cell k) v) sup t

/-- `balanceOf[1] == totalSupply == 5`. -/
def paid : Storage C := one (word 1) (word 5) (word 5)
theorem paid_sum : bal.sum paid = 5 :=
  sum_sup (sum_put (sum_zero _) (old := 0) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

/-! ## 1. Two writes to one key -/
namespace Repeated
/-- The total counts both writes. -/
def twice := (sol[C]{ balanceOf[1] = 5; balanceOf[1] = 7; totalSupply = 12; } : Prog C [] _)
def twiceEnd : Storage C :=
  put (put (put zero (bal.cell (word 1)) (word 5)) (bal.cell (word 1)) (word 7)) sup (word 12)

/-- The second write replaces the first: the sum is `7`. -/
theorem twice_sum : bal.sum twiceEnd = 7 :=
  sum_sup (sum_put (sum_put (sum_zero _) (old := 0) (by decide +kernel) (by decide +kernel))
    (old := 5) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem twice_refused : ¬ Accepted twice :=
  refuse (s := zero) (u := twiceEnd) (by decide +kernel) (initial (hm := rfl) (hp := rfl)) (by
    rw [twice_sum, show readWord twiceEnd sup = 12 by decide +kernel]; decide)

/-- A transfer of `1` that reads both balances first, with sender and receiver equal. -/
def cached := (sol[C]{ uint i = 1; uint j = 1; uint x = balanceOf[i]; uint y = balanceOf[j];
  balanceOf[i] = x - 1; balanceOf[j] = y + 1; } : Prog C [] _)
def cachedEnd : Storage C :=
  put (put paid (bal.cell (word 1)) (word 4)) (bal.cell (word 1)) (word 6)

/-- The self-transfer leaves the sum `6` with the total `5`. -/
theorem cached_refused : ¬ Accepted cached :=
  refuse (s := paid) (u := cachedEnd) (by decide +kernel) (paid_sum.trans (by decide +kernel)) (by
      rw [cachedEnd, sum_put (sum_put paid_sum (old := 5) (by decide +kernel) (by decide +kernel))
        (old := 4) (by decide +kernel) (by decide +kernel)]
      decide +kernel)

/-- The two-write rule with both old values read in the first store: true for distinct keys. -/
theorem distinct {s t u : Storage C} {k j v w : Word} (ne : j ≠ k)
    (h : s.save (bal.cell k) (.prim v) = some t) (g : t.save (bal.cell j) (.prim w) = some u) :
    bal.sum u = bal.sum s - readWord s (bal.cell k) - readWord s (bal.cell j) + v.val + w.val := by
  have e : readWord t (bal.cell j) = readWord s (bal.cell j) := by
    apply read_frame _ h; unfold SRef.labels
    change Theory.diverges [.root "balanceOf", .key ⟨.uint, k⟩]
      [.root "balanceOf", .key ⟨.uint, j⟩] = true
    simp [Theory.diverges, Ne.symm ne]
  rw [bal.sum_save _ _ _ _ g, bal.sum_save _ _ _ _ h, e]; omega

/-- Without `j ≠ k` that rule is false. -/
theorem distinct_needed : ¬ ∀ (s t u : Storage C) (k j v w : Word),
    s.save (bal.cell k) (.prim v) = some t → t.save (bal.cell j) (.prim w) = some u →
    bal.sum u = bal.sum s - readWord s (bal.cell k) - readWord s (bal.cell j) + v.val + w.val := by
  intro h
  have := h zero (put zero (bal.cell (word 1)) (word 5))
    (put (put zero (bal.cell (word 1)) (word 5)) (bal.cell (word 1)) (word 7))
    (word 1) (word 1) (word 5) (word 7) (by decide +kernel) (by decide +kernel)
  rw [sum_put (sum_put (sum_zero _) (old := 0) (by decide +kernel) (by decide +kernel))
    (old := 5) (by decide +kernel) (by decide +kernel), sum_zero] at this
  exact absurd this (by decide +kernel)
end Repeated

/-! ## 2 and 6. A sum of `2^256` -/
namespace Exceeds
/-- `balanceOf[0] == 2^256 - 1`, `balanceOf[1] == 1`, `totalSupply == 0`. -/
def full : Storage C :=
  put (put (one (word 0) top top) sup (word 0)) (bal.cell (word 1)) (word 1)

theorem top_sum : bal.sum (one (word 0) top top) = 2 ^ 256 - 1 :=
  (sum_sup (sum_put (sum_zero _) (old := 0) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)).trans (by decide +kernel)

/-- The sum is the integer `2^256`, not its residue. -/
theorem full_sum : bal.sum full = 2 ^ 256 :=
  (sum_put (sum_sup top_sum (by decide +kernel)) (old := 0) (by decide +kernel)
    (by decide +kernel)).trans (by decide +kernel)

/-- No word equals the sum: the calculus has no reading of `sum == p` that holds here. -/
theorem no_total (p : SRef C (.prim .uint)) : ¬ Formula.sat (start full) dl{ bsum bal ; p } := by
  intro h; have h : bal.sum full = readWord full p := h.2
  have hb := (bounds full p).2; unfold Semantics.uintBound at hb
  rw [← h, full_sum] at hb; exact absurd hb (by decide +kernel)

/-- `sum % 2^256 == totalSupply` does not give `sum == totalSupply`. -/
theorem wrapping_refused : ¬ ∀ s : State C [],
    bal.sum s.storage % 2 ^ 256 = readWord s.storage sup → Formula.sat s inv := fun h =>
  no_total sup (h (start full) (by
    change bal.sum full % 2 ^ 256 = readWord full sup
    rw [full_sum]; decide +kernel))

/-- A mint with an unchecked total. -/
def unsafeMint := (sol[C]{ unchecked { totalSupply += 1; } balanceOf[1] += 1; } : Prog C [] _)

/-- From a total of `2^256 - 1` it leaves the total `0` and the sum `2^256`. -/
theorem unsafeMint_refused : ¬ Accepted unsafeMint :=
  refuse (s := one (word 0) top top) (u := full) (by decide +kernel)
    (top_sum.trans (by decide +kernel)) (by rw [full_sum]; decide +kernel)

/-- The same mint with a checked total. -/
def mint := (sol[C]{ totalSupply += 1; balanceOf[1] += 1; } : Prog C [] _)

/-- Control: the checked mint is accepted, so `Accepted` is not empty. -/
theorem mint_accepted : Accepted mint := by
  refine (sumInvariant bal (name := "totalSupply") rfl _).mpr ?_
  unfold mint
  apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
  apply seq; apply rootOp; intro v t hc hs; have hg := mintSupply hi hc hs
  apply seq; apply mapOp; intro w u hw hu; apply MappingSum.done
  exact credit hg (Or.inl rfl) hw hu
/-- The checked mint does not commit where the unchecked one wraps. -/
theorem mint_stops : (match Prog.run (start (one (word 0) top top)) mint with
    | .ok _ => false | .error _ => true) = true := by decide +kernel

/-- **6.** From empty storage, two mints with unchecked totals. -/
def two := (sol[C]{ unchecked {
    totalSupply += 115792089237316195423570985008687907853269984665640564039457584007913129639935; }
  balanceOf[0] += 115792089237316195423570985008687907853269984665640564039457584007913129639935;
  unchecked { totalSupply += 1; } balanceOf[1] += 1; } : Prog C [] _)
theorem two_run : Ends zero two full := by decide +kernel
/-- One entry exceeds the total. -/
theorem entry_above : readWord full sup < readWord full (bal.cell (word 0)) := by decide +kernel

/-- `balanceOf[k] <= totalSupply` does not follow from the total modulo `2^256`. -/
theorem entry_refused : ¬ ∀ (s : Storage C) (k : Word), bal.sum s % 2 ^ 256 = readWord s sup →
    readWord s (bal.cell k) ≤ readWord s sup := fun h =>
  absurd (h full (word 0) (by rw [full_sum]; decide +kernel)) (Int.not_le.mpr entry_above)

/-- Control: it follows from `inv`, which is false of `full` (`no_total`). -/
theorem entry_exact {s : State C []} (h : Formula.sat s inv) (k : Word) :
    readWord s.storage (bal.cell k) ≤ readWord s.storage sup :=
  Int.le_trans (bal.le_sum s.storage k) (Int.le_of_eq h.2)
end Exceeds

/-! ## 3. Entries outside an assumed support -/
namespace Support
/-- `balanceOf[2^256 - 1] == 1` and nothing else. -/
def far : Storage C := put zero (bal.cell top) (word 1)
/-- The last key counts. -/
theorem far_sum : bal.sum far = 1 :=
  sum_put (sum_zero _) (old := 0) (by decide +kernel) (by decide +kernel)

/-- A sum over the keys below `4` that equals the total does not give `inv`. -/
theorem finite_refused : ¬ ∀ s : State C [],
    bsum (extend fun k => readWord s.storage (bal.cell k)) 4 = readWord s.storage sup →
    Formula.sat s inv := by
  intro h
  have := (h (start far) (by
    change bsum (extend fun k => readWord far (bal.cell k)) 4 = readWord far sup
    unfold bsum; decide +kernel)).2
  change bal.sum far = readWord far sup at this
  rw [far_sum] at this; exact absurd this (by decide +kernel)

/-- A typed store, reached by no program here: `balanceOf` has no entry and the default `1`. -/
def ones : Storage C :=
  (zero.save ⟨"balanceOf", rfl, .nil⟩ (.map .nil (.prim (word 1)))).getD zero

theorem ones_read (k : Word) : readWord ones (bal.cell k) = 1 := by
  unfold readWord Storage.find; dsimp only [MapSlot.cell]
  rw [show ones.get (f := "balanceOf") rfl = .map .nil (.prim (word 1)) by decide +kernel,
    SVal.find_key, SMap.toList_nil]
  rfl

theorem bsum_ones (n : Nat) (h : n ≤ 2 ^ 256) : bsum (extend fun _ => 1) n = n := by
  induction n with
  | zero => exact bsum_empty _
  | succ n ih => rw [bsum_step, ih (by omega), extend, dif_pos (by omega)]; rfl
/-- The default counts at every key. -/
theorem ones_sum : bal.sum ones = 2 ^ 256 := by
  unfold MapSlot.sum; rw [show (fun k => readWord ones (bal.cell k)) = fun _ => 1 from
    funext ones_read, bsum_ones _ (Nat.le_refl _)]; decide +kernel

/-- A mapping with no entry need not have the sum zero. -/
theorem empty_refused : ¬ ∀ (s : Storage C) (d : SVal (.prim .uint)),
    s.get (f := "balanceOf") rfl = .map .nil d → bal.sum s = 0 := by
  intro h; have := h ones (.prim (word 1)) (by decide +kernel)
  rw [ones_sum] at this; exact absurd this (by decide +kernel)
end Support

/-! ## 4. Nested mappings and struct members -/
namespace Nested
/-- The calculus has no sum of a nested mapping, over a struct member, or over `bool` keys. -/
theorem no_slot (m : MapSlot C) :
    m.name ≠ "nested" ∧ m.name ≠ "members" ∧ m.name ≠ "flags" := by
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> have h := m.typed <;> rw [e] at h <;>
    exact absurd h (by decide +kernel)

theorem row_apart (i : Word) {k j : Word} (ne : j ≠ k) :
    Theory.diverges (row i k).labels (row i j).labels = true := by
  unfold SRef.labels
  change Theory.diverges [.root "nested", .key ⟨.uint, i⟩, .key ⟨.uint, k⟩]
    [.root "nested", .key ⟨.uint, i⟩, .key ⟨.uint, j⟩] = true
  simp [Theory.diverges, Ne.symm ne]
theorem memA_apart {k j : Word} (ne : j ≠ k) :
    Theory.diverges (memA k).labels (memA j).labels = true := by
  unfold SRef.labels
  change Theory.diverges [.root "members", .key ⟨.uint, k⟩, .field "a"]
    [.root "members", .key ⟨.uint, j⟩, .field "a"] = true
  simp [Theory.diverges, Ne.symm ne]

/-- The sum of a family that reads zero in the empty store. -/
theorem fam_zero {c : Word → SRef C (.prim .uint)} (h : ∀ k, readWord zero (c k) = 0) :
    famSum c zero = 0 := by
  unfold famSum; rw [funext h]
  refine Eq.trans (congrArg (fun f => bsum f (2 ^ 256)) (funext fun i => ?_)) (bsum_zero _)
  unfold extend; split <;> rfl

theorem row_zero (i k : Word) : readWord zero (row i k) = 0 := by
  unfold readWord Storage.find
  rw [show zero.get (f := "nested") rfl = .map .nil (.map .nil (.prim (word 0))) by decide +kernel,
    SVal.find_key, SMap.toList_nil]
  change (match (SVal.map .nil (.prim (word 0)) : SVal MapTy).find (.key k .nil) with
    | some (.prim v) => v.val | none => 0) = 0
  rw [SVal.find_key, SMap.toList_nil]; rfl
theorem memA_zero (k : Word) : readWord zero (memA k) = 0 := by
  unfold readWord Storage.find; dsimp only
  rw [show zero.get (f := "members") rfl = .map .nil (SVal.dflt _) by decide +kernel,
    SVal.find_key, SMap.toList_nil]
  rfl

/-- Two rows that are one row. -/
def rows := (sol[C]{ uint i = 1; uint j = 1; nested[i][2] = 5; nested[j][3] = 4; } : Prog C [] _)
def rowsMid : Storage C := put zero (row (word 1) (word 2)) (word 5)
def rowsEnd : Storage C := put rowsMid (row (word 1) (word 3)) (word 4)
theorem rows_run : Ends zero rows rowsEnd := by decide +kernel

theorem rowsMid_sum : famSum (row (word 1)) rowsMid = 5 :=
  fam_put (fun _ => row_apart _) (fam_zero (row_zero _)) (old := 0) (by decide +kernel)
    (by decide +kernel)
theorem rowsEnd_sum : famSum (row (word 1)) rowsEnd = 9 :=
  fam_put (fun _ => row_apart _) rowsMid_sum (old := 0) (by decide +kernel) (by decide +kernel)

/-- The sum of row `i` is not framed by a write to row `j`. -/
theorem row_refused : ¬ ∀ (s t : Storage C) (i j k v : Word),
    s.save (row j k) (.prim v) = some t → famSum (row i) t = famSum (row i) s := by
  intro h
  have := h rowsMid rowsEnd (word 1) (word 1) (word 3) (word 4) (by decide +kernel)
  rw [rowsMid_sum, rowsEnd_sum] at this; exact absurd this (by decide)
/-- Control: it is framed when the rows differ. -/
theorem row_frame {s t : Storage C} {i j k v : Word} (ne : i ≠ j)
    (h : s.save (row j k) (.prim v) = some t) : famSum (row i) t = famSum (row i) s := by
  refine famSum_frame (fun l => ?_) h; unfold SRef.labels
  change Theory.diverges [.root "nested", .key ⟨.uint, j⟩, .key ⟨.uint, k⟩]
    [.root "nested", .key ⟨.uint, i⟩, .key ⟨.uint, l⟩] = true
  simp [Theory.diverges, Ne.symm ne]

/-- Both members of one entry, then the first again through a storage pointer. -/
def memb := (sol[C]{ members[1].a = 5; members[1].b = 4; S storage r = members[1]; r.a = 6; } :
  Prog C [] _)
def membMid : Storage C := put (put zero (memA (word 1)) (word 5)) (memB (word 1)) (word 4)
def membEnd : Storage C := put membMid (memA (word 1)) (word 6)
theorem memb_run : Ends zero memb membEnd := by decide +kernel

/-- Control: a write of `b` leaves the sum of `a`, in every store. -/
theorem member_frame {s t : Storage C} {k v : Word} (h : s.save (memB k) (.prim v) = some t) :
    famSum memA t = famSum memA s := by
  refine famSum_frame (fun j => ?_) h; unfold SRef.labels
  change Theory.diverges [.root "members", .key ⟨.uint, k⟩, .field "b"]
    [.root "members", .key ⟨.uint, j⟩, .field "a"] = true
  by_cases e : k = j <;> simp [Theory.diverges, e]

theorem membMid_sum : famSum memA membMid = 5 :=
  (member_frame (s := put zero (memA (word 1)) (word 5)) (k := word 1) (v := word 4)
    (by decide +kernel)).trans
  (fam_put (fun _ => memA_apart) (fam_zero memA_zero) (old := 0) (by decide +kernel)
    (by decide +kernel))

/-- The sum of `a` is `6`: neither `9` (with `b`) nor `5` (without the pointer) nor `11`. -/
theorem membEnd_sum : famSum memA membEnd = 6 :=
  fam_put (fun _ => memA_apart) membMid_sum (old := 5) (by decide +kernel) (by decide +kernel)
/-- `delete members[1]` clears `a` too. -/
def wipe := (sol[C]{ delete members[1]; } : Prog C [] _)
def wiped : Storage C := put (put membMid (memB (word 1)) (word 0)) (memA (word 1)) (word 0)
theorem wipe_run : Ends membMid wipe wiped := by decide +kernel
theorem wipe_refused : ¬ ∀ s t : Storage C, Ends s wipe t →
    famSum memA t = famSum memA s := by
  intro h; have := h membMid wiped wipe_run
  have b := member_frame (s := membMid) (k := word 1) (v := word 0)
    (t := put membMid (memB (word 1)) (word 0)) (by decide +kernel)
  rw [membMid_sum, wiped, fam_put (fun _ => memA_apart) (b.trans membMid_sum) (old := 5)
    (by decide +kernel) (by decide +kernel)] at this
  exact absurd this (by decide +kernel)
end Nested

/-! ## 5. `delete`, and keys narrower than a word -/
namespace Narrow
/-- `delete` without lowering the total. -/
def del := (sol[C]{ delete balanceOf[1]; } : Prog C [] _)
theorem del_refused : ¬ Accepted del :=
  refuse (s := paid) (u := put paid (bal.cell (word 1)) (word 0)) (by decide +kernel)
    (paid_sum.trans (by decide +kernel)) (by
      rw [sum_put paid_sum (old := 5) (by decide +kernel) (by decide +kernel)]; decide +kernel)

/-- Control: `delete m[k]` subtracts exactly the old value, in every store. -/
theorem delete_sum {s t : Storage C} {k : Word} (h : s.delete (bal.cell k) = some t) :
    bal.sum t = bal.sum s - readWord s (bal.cell k) := by
  obtain ⟨x, _, hs⟩ := Storage.delete_save h
  cases x with
  | prim v => rw [SVal.defaultOf_prim] at hs; exact (bal.sum_save s t k (PrimTy.dflt .uint) hs).trans (Int.add_zero _)

/-- Deleting an entry that was never written can change the sum: it resets to zero, not to the
mapping's default. -/
theorem delete_unwritten : ∃ t, Support.ones.delete (bal.cell (word 1)) = some t ∧
    bal.sum t = 2 ^ 256 - 1 := by
  refine ⟨put Support.ones (bal.cell (word 1)) (word 0), by decide +kernel, ?_⟩
  rw [sum_put Support.ones_sum (Support.ones_read _) (by decide +kernel)]; decide +kernel

/-- error: Solidity elaboration failed: a mapping cannot be deleted -/
#guard_msgs in
example := (sol[C]{ delete balanceOf; } : Prog C [] _)

/-- error: Solidity elaboration failed: 256 does not fit uint8 -/
#guard_msgs in
example := (sol[C]{ narrow[256] = 3; } : Prog C [] _)

/-- `uint8(256)` is the key `0`, written before. -/
def cast := (sol[C]{ uint x = 256; narrow[0] = 5; narrow[uint8(x)] = 3; } : Prog C [] _)
def castEnd : Storage C :=
  put (put zero (small.cell (word 0)) (word 5)) (small.cell (word 0)) (word 3)
theorem cast_run : Ends zero cast castEnd := by decide +kernel
/-- The sum is `3`, not the `8` of two distinct keys. -/
theorem cast_sum : small.sum castEnd = 3 :=
  sum_put (sum_put (sum_zero _) (old := 0) (by decide +kernel) (by decide +kernel))
    (old := 5) (by decide +kernel) (by decide +kernel)

/-- A typed store with an entry at `256`, which is no `uint8`. -/
def wide : Storage C := put zero (small.cell (word 256)) (word 1)
/-- The sum of a `uint8`-keyed mapping ranges over all words, not over the `uint8` keys. -/
theorem width_refused : ¬ ∀ s : Storage C,
    small.sum s = bsum (extend fun k => readWord s (small.cell k)) (2 ^ 8) := by
  intro h; have := h wide
  rw [show small.sum wide = 1 from
    sum_put (sum_zero _) (old := 0) (by decide +kernel) (by decide +kernel)] at this
  unfold bsum at this; exact absurd this (by decide +kernel)
end Narrow

open Lean Elab Command in
run_elab do -- every theorem of this file
  let targets := (← getEnv).constants.map₂.toList.filter fun (n, c) =>
    (`Solidity.HuntSumInvariants).isPrefixOf n && c matches .thmInfo _
  if targets.length < 30 then throwError "missing theorems: {targets.length}"
  for (target, _) in targets do
    let dependencies ← collectAxioms target
    unless dependencies.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "unexpected logical dependencies for {target}: {dependencies}"
/-- info: 'Solidity.HuntSumInvariants.Repeated.twice_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Repeated.twice_refused
/-- info: 'Solidity.HuntSumInvariants.Exceeds.no_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Exceeds.no_total
/-- info: 'Solidity.HuntSumInvariants.Support.finite_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Support.finite_refused
/-- info: 'Solidity.HuntSumInvariants.Nested.wipe_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Nested.wipe_refused
/-- info: 'Solidity.HuntSumInvariants.Narrow.del_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Narrow.del_refused
/-- info: 'Solidity.HuntSumInvariants.Exceeds.entry_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Exceeds.entry_refused

end Solidity.HuntSumInvariants
