import Solidity.Precompiles.Osaka
import Solidity.Frontend.Static.Closure
import Solidity.Semantics.Nondeterminism.Fork

/-!
# `ECADD` and `ECMUL` compute EIP-196's reference

The reference follows EIP-196: points of `y² = x³ + 3` over `F_p`, addition by the
chord-and-tangent rule, multiplication by repeated addition, big-endian words, input read as
if followed by zeros. It uses nothing of `Solidity/Precompiles/`. `add_eq_ecadd` and
`mul_eq_ecmul` hold for every input, without a premise. The first rests on the primality of
`P`, certified here, the second also on `add_assoc`. `add_rejects` and `mul_rejects` say which
inputs fail; `overlong` and `short` treat input of the wrong length.
-/

namespace Solidity.Bn254Spec

open Solidity.Roadmap.Evm (Bytes)

/-- The field modulus. -/
def P : Nat := 21888242871839275222246405745257275088696311157297823662689037894645226208583

instance : NeZero P := ⟨by decide⟩

abbrev F := Fin P

/-- The quotient `a / b` in `F_p`: the `c` with `c * b = a`, for `b ≠ 0`. -/
noncomputable def quotient (a b : F) : F := Classical.epsilon fun c => c * b = a

/-- A point of `y² = x³ + 3`, or the point at infinity. -/
inductive Point where
  | infinity
  | affine (x y : F)

def Point.OnCurve : Point → Prop
  | infinity => True
  | affine x y => y * y = x * x * x + 3

def neg : Point → Point
  | .infinity => .infinity
  | .affine x y => .affine x (-y)

/-- Chord-and-tangent addition: a vertical line gives infinity; otherwise the line of slope
`l` through both points (the tangent, if they are equal) meets the curve in a third point,
whose reflection is the sum. -/
noncomputable def add : Point → Point → Point
  | .infinity, Q => Q
  | R, .infinity => R
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ = x₂ ∧ y₁ = -y₂ then .infinity else
      let l := if x₁ = x₂ then quotient (3 * x₁ * x₁) (2 * y₁) else quotient (y₂ - y₁) (x₂ - x₁)
      let x₃ := l * l - x₁ - x₂
      .affine x₃ (l * (x₁ - x₃) - y₁)

/-- Scalar multiplication is repeated addition. -/
noncomputable def times : Nat → Point → Point
  | 0, _ => .infinity
  | k + 1, Q => add (times k Q) Q

/-- Byte `i` of the input; past its end the input reads as zeros. -/
def byteAt (d : Bytes) (i : Nat) : Nat := (d.getD i 0).toNat

/-- The 32-byte big-endian number at offset `i`. -/
def wordAt (d : Bytes) (i : Nat) : Nat :=
  (List.range 32).foldl (fun n j => 256 * n + byteAt d (i + j)) 0

/-- The point at offset `i`: `(0, 0)` is infinity; a coordinate not below `P` or a pair off
the curve is no point. -/
def pointAt (d : Bytes) (i : Nat) : Option Point :=
  if h : wordAt d i < P ∧ wordAt d (i + 32) < P then
    let x : F := ⟨wordAt d i, h.1⟩
    let y : F := ⟨wordAt d (i + 32), h.2⟩
    if x = 0 ∧ y = 0 then some .infinity
    else if y * y = x * x * x + 3 then some (.affine x y)
    else none
  else none

/-- A number as 32 big-endian bytes. -/
def encodeWord (n : Nat) : Bytes := (List.range 32).map fun j => UInt8.ofNat (n / 256 ^ (31 - j))

def encode : Point → Bytes
  | .infinity => encodeWord 0 ++ encodeWord 0
  | .affine x y => encodeWord x.val ++ encodeWord y.val

/-- `ECADD` (address 6): two points in, their sum out; `none` is failure. -/
noncomputable def ecadd (d : Bytes) : Option Bytes := do
  let Q ← pointAt d 0
  let R ← pointAt d 64
  return encode (add Q R)

/-- `ECMUL` (address 7): a point and any 256-bit scalar in, the multiple out. -/
noncomputable def ecmul (d : Bytes) : Option Bytes := do
  let Q ← pointAt d 0
  return encode (times (wordAt d 64) Q)

open Solidity.Precompiles

/-! ## `P` is prime, so nonzero residues have inverses (Pratt certificate) -/

/-- Every nonzero residue satisfies Fermat's equation; this makes `n` prime. -/
def Fermat (n : Nat) : Prop := 1 < n ∧ ∀ a, 0 < a → a < n → a ^ (n - 1) % n = 1

theorem powMod_go (m : Nat) : ∀ (n b e r : Nat), e < 2 ^ n →
    powMod.go m n b e r % m = r * b ^ e % m
  | 0, b, e, r, h => by simp [powMod.go, show e = 0 by simpa using h]
  | n + 1, b, e, r, h => by
    rw [powMod.go]
    by_cases h0 : e = 0
    · simp [h0]
    · rw [if_neg h0, powMod_go m n _ _ _ (by rw [Nat.pow_succ] at h; omega)]
      have hb : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
      rw [Nat.mul_mod, hb, ← Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
      · rw [if_neg (by omega), show 2 * (e / 2) = e by omega]
      · rw [if_pos h2, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_succ',
          show (2 * (e / 2)).succ = e by omega]

theorem lt_two_pow_bitLength (e : Nat) : e < 2 ^ bitLength e := by
  unfold bitLength
  split
  · simp [*]
  · exact Nat.lt_log2_self

theorem powMod_mod (b e m : Nat) : powMod b e m % m = b ^ e % m := by
  rw [powMod, powMod_go m _ _ _ _ (lt_two_pow_bitLength e),
    Nat.mod_mul_mod, Nat.one_mul, ← Nat.pow_mod]

theorem Fermat.dvd_mul {n a b : Nat} (h : Fermat n) (hd : n ∣ a * b) : n ∣ a ∨ n ∣ b := by
  by_cases ha : a % n = 0
  · exact .inl (Nat.dvd_of_mod_eq_zero ha)
  · have h1 := h.2 (a % n) (by omega) (Nat.mod_lt _ (by have := h.1; omega))
    rw [← Nat.pow_mod] at h1
    refine .inr ((Nat.dvd_iff_mod_eq_zero ..).2 ?_)
    have h3 : n ∣ a ^ (n - 1) * b := by
      rw [show n - 1 = (n - 2) + 1 by have := h.1; omega, Nat.pow_succ, Nat.mul_assoc]
      exact Nat.dvd_mul_left_of_dvd hd _
    have h4 := Nat.mod_eq_zero_of_dvd h3
    rwa [Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod] at h4

theorem factor_dvd : ∀ (qs : List Nat) (k : Nat), (∀ q ∈ qs, Fermat q) → 1 < k →
    k ∣ qs.foldr (· * ·) 1 → ∃ q ∈ qs, q ∣ k
  | [], k, _, h1, hd => by have := Nat.le_of_dvd Nat.one_pos hd; omega
  | q :: qs, k, hq, h1, ⟨j, hj⟩ => by
    simp only [List.foldr_cons] at hj
    rcases (hq q (by simp)).dvd_mul ⟨_, hj.symm⟩ with h | ⟨i, hi⟩
    · exact ⟨q, by simp, h⟩
    · have hd : k ∣ qs.foldr (· * ·) 1 := ⟨i, Nat.eq_of_mul_eq_mul_left
        (Nat.lt_trans Nat.one_pos (hq q (by simp)).1) (by rw [hj, hi]; ac_rfl)⟩
      obtain ⟨q', hm, h⟩ := factor_dvd qs k (fun q h => hq q (by simp [h])) h1 hd
      exact ⟨q', by simp [hm], h⟩

theorem pow_dvd_one {n g a b : Nat} (h1 : 1 < n) (h : g ^ a % n = 1) (hd : a ∣ b) :
    g ^ b % n = 1 := by
  obtain ⟨c, rfl⟩ := hd
  rw [Nat.pow_mul, Nat.pow_mod, h, Nat.one_pow, Nat.mod_eq_of_lt h1]

theorem pow_gcd {n g : Nat} (h1 : 1 < n) (a b : Nat) :
    g ^ a % n = 1 → g ^ b % n = 1 → g ^ Nat.gcd a b % n = 1 := by
  induction a, b using Nat.gcd.induction with
  | H0 b => intro _ h; rwa [Nat.gcd_zero_left]
  | H1 a b _ ih =>
    intro ha hb
    rw [Nat.gcd_rec]
    refine ih ?_ ha
    rw [← Nat.div_add_mod b a, Nat.pow_add, Nat.mul_mod,
      pow_dvd_one h1 ha (Nat.dvd_mul_right ..), Nat.one_mul, Nat.mod_mod] at hb
    exact hb

/-- Lucas's test: a `g` of order `n - 1` generates every nonzero residue. -/
theorem lucas {n g : Nat} {qs : List Nat} (h1 : 1 < n) (hg : g ^ (n - 1) % n = 1)
    (hqs : qs.foldr (· * ·) 1 = n - 1)
    (hq : ∀ q ∈ qs, Fermat q ∧ g ^ ((n - 1) / q) % n ≠ 1) : Fermat n := by
  have order (e : Nat) (h0 : 0 < e) (he : e < n - 1) : g ^ e % n ≠ 1 := fun h => by
    have hd := pow_gcd h1 _ _ h hg
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right e (n - 1)
    have hle := Nat.le_of_dvd h0 (Nat.gcd_dvd_left e (n - 1))
    have hk1 : 1 < k := by
      rcases k with _ | _ | k
      · omega
      · omega
      · omega
    obtain ⟨q, hm, j, rfl⟩ := factor_dvd qs k (fun q h => (hq q h).1) hk1
      ⟨Nat.gcd e (n - 1), by rw [hqs, Nat.mul_comm]; exact hk⟩
    refine (hq q hm).2 (pow_dvd_one h1 hd ⟨j, ?_⟩)
    refine Nat.div_eq_of_eq_mul_right (Nat.lt_trans Nat.one_pos (hq q hm).1.1) ?_
    exact hk.trans (by ac_rfl)
  have inj (i j : Nat) (hij : i < j) (hj : j < n - 1) : g ^ i % n ≠ g ^ j % n := fun h => by
    refine order (j - i) (by omega) (by omega) ?_
    have h2 : g ^ (i + (n - 1 - i)) % n = g ^ (j + (n - 1 - i)) % n := by
      rw [Nat.pow_add, Nat.mul_mod, h, ← Nat.mul_mod, ← Nat.pow_add]
    rw [show i + (n - 1 - i) = n - 1 by omega, hg,
      show j + (n - 1 - i) = (n - 1) + (j - i) by omega, Nat.pow_add, Nat.mul_mod, hg,
      Nat.one_mul, Nat.mod_mod] at h2
    exact h2.symm
  refine ⟨h1, fun a ha0 ha => ?_⟩
  let L := (List.range (n - 1)).map (g ^ · % n)
  have hL : L.Nodup := List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun _ hb hab =>
    inj _ _ hab (List.mem_range.1 hb))
  have hpos (i : Nat) (hi : i < n - 1) : 0 < g ^ i % n := Nat.pos_of_ne_zero fun h => by
    rw [show n - 1 = i + (n - 1 - i) by omega, Nat.pow_add, Nat.mul_mod, h] at hg
    simp at hg
  by_cases hm : a ∈ L
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hm
    rw [← Nat.pow_mod, ← Nat.pow_mul]
    exact pow_dvd_one h1 hg (Nat.dvd_mul_left ..)
  · have := Solidity.Frontend.Static.Nodup.length_le_of_subset
      (U := (List.range (n - 1)).map (· + 1)) (List.nodup_cons.2 ⟨hm, hL⟩) (by
        intro b hb
        rw [List.mem_map]
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨b - 1, List.mem_range.2 (by omega), by omega⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
          have := hpos i (List.mem_range.1 hi)
          have := Nat.mod_lt (g ^ i) (show 0 < n by omega)
          exact ⟨g ^ i % n - 1, List.mem_range.2 (by omega), by omega⟩)
    simp only [L, List.length_cons, List.length_map, List.length_range] at this
    omega

/-- Checks rows `(n, g, prime factors of n - 1)`, each factor certified before its use. -/
def certified : List Nat → List (Nat × Nat × List Nat) → Bool
  | _, [] => true
  | known, (n, g, qs) :: rows =>
    decide (1 < n) && powMod g (n - 1) n % n == 1 && qs.foldr (· * ·) 1 == n - 1 &&
      qs.all (fun q => known.contains q && powMod g ((n - 1) / q) n % n != 1) &&
      certified (n :: known) rows

theorem certified_sound : ∀ (rows : List (Nat × Nat × List Nat)) (known : List Nat),
    (∀ q ∈ known, Fermat q) → certified known rows = true → ∀ r ∈ rows, Fermat r.1
  | [], _, _, _, _, hr => nomatch hr
  | (n, g, qs) :: rows, known, hk, h, r, hr => by
    simp only [certified, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.contains_iff_mem, bne_iff_ne, powMod_mod] at h
    obtain ⟨⟨⟨⟨h1, hg⟩, hp⟩, hq⟩, hrows⟩ := h
    have hn : Fermat n := lucas h1 hg hp fun q hm => ⟨hk q (hq q hm).1, (hq q hm).2⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hn
    · exact certified_sound rows (n :: known)
        (fun q hm => (List.mem_cons.1 hm).elim (· ▸ hn) (hk q)) hrows r hr

def rows : List (Nat × Nat × List Nat) :=
  [(3, 2, [2]), (5, 2, [2, 2]), (7, 3, [2, 3]), (11, 2, [2, 5]), (13, 2, [2, 2, 3]),
   (17, 3, [2, 2, 2, 2]), (19, 2, [2, 3, 3]), (29, 2, [2, 2, 7]), (31, 3, [2, 3, 5]),
   (37, 2, [2, 2, 3, 3]), (41, 6, [2, 2, 2, 5]), (67, 2, [2, 3, 11]), (73, 5, [2, 2, 2, 3, 3]),
   (89, 3, [2, 2, 2, 11]), (109, 6, [2, 2, 3, 3, 3]), (127, 3, [2, 3, 3, 7]),
   (229, 6, [2, 2, 3, 19]), (233, 3, [2, 2, 2, 29]), (271, 6, [2, 3, 3, 3, 5]),
   (311, 17, [2, 5, 31]), (491, 2, [2, 5, 7, 7]), (911, 17, [2, 5, 7, 13]), (983, 5, [2, 491]),
   (1231, 3, [2, 3, 5, 41]), (2221, 2, [2, 2, 3, 5, 37]), (3557, 2, [2, 2, 7, 127]),
   (3691, 2, [2, 3, 3, 5, 41]), (4999, 3, [2, 3, 7, 7, 17]), (5501, 2, [2, 2, 5, 5, 5, 11]),
   (11003, 2, [2, 5501]), (13327, 3, [2, 3, 2221]), (327599, 19, [2, 19, 37, 233]),
   (1853641, 17, [2, 2, 2, 3, 3, 5, 19, 271]), (4562087, 5, [2, 17, 109, 1231]),
   (173171039, 13, [2, 73, 89, 13327]), (405928799, 22, [2, 11, 3691, 4999]),
   (1263766531, 10, [2, 3, 5, 13, 911, 3557]),
   (11465965001, 3, [2, 2, 2, 5, 5, 5, 5, 7, 327599]), (35385462869, 2, [2, 2, 7, 1263766531]),
   (2480874801745591, 6, [2, 3, 3, 5, 19, 41, 35385462869]),
   (13427688667394608761327070753331941386769, 17,
     [2, 2, 2, 2, 3, 7, 11, 1853641, 4562087, 173171039, 2480874801745591]),
   (P, 3, [2, 3, 3, 13, 29, 67, 229, 311, 983, 11003, 405928799, 11465965001,
     13427688667394608761327070753331941386769])]

theorem fermat_two : Fermat 2 :=
  ⟨by decide, fun a h0 h1 => by rw [show a = 1 by omega]⟩

theorem fermat_P : Fermat P :=
  certified_sound rows [2] (fun _ h => List.mem_singleton.1 h ▸ fermat_two)
    (by decide +kernel) (P, _, _) (List.mem_of_getLast? (by rfl))

/-! ## Division in `F_p` -/

theorem mul_inv (a : F) (ha : a ≠ 0) : a * FieldOps.inv a = 1 := by
  have h := fermat_P.2 a.val (Nat.pos_of_ne_zero fun h => ha (Fin.ext h)) a.isLt
  apply Fin.ext
  show a.val * (powMod a.val (P - 2) P % P) % P = 1
  rw [powMod_mod, Nat.mul_mod_mod, ← Nat.pow_succ']
  exact h

section GroupLaws

local instance : Inv F := ⟨FieldOps.inv⟩

theorem inv_mul_eq {a b : F} (h : a * b = 1) : FieldOps.inv a = b := by
  have h0 : a ≠ 0 := by
    rintro rfl; rw [Lean.Grind.Semiring.zero_mul] at h; exact absurd h (by decide)
  have := mul_inv a h0
  grind

theorem inv_zero' : FieldOps.inv (0 : F) = 0 := by decide +kernel

theorem inv_inv' (a : F) : FieldOps.inv (FieldOps.inv a) = a := by
  by_cases h : a = 0
  · rw [h, inv_zero', inv_zero']
  · exact inv_mul_eq (by have := mul_inv a h; grind)

/-- `F_p` is a field, for `grind`'s ring solver. -/
local instance : Lean.Grind.Field F where
  inv := FieldOps.inv
  div a b := a * FieldOps.inv b
  zpow := ⟨fun a n => match n with
    | .ofNat n => a ^ n
    | .negSucc n => FieldOps.inv (a ^ (n + 1))⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by decide
  inv_zero := inv_zero'
  mul_inv_cancel := mul_inv _
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg a n := match n with
    | .ofNat 0 => (inv_mul_eq (Lean.Grind.Semiring.mul_one 1)).symm
    | .ofNat (_ + 1) => rfl
    | .negSucc _ => (inv_inv' _).symm

theorem quotient_mul (a : F) {b : F} (hb : b ≠ 0) : quotient a b * b = a :=
  Classical.epsilon_spec (p := fun c => c * b = a) ⟨a * FieldOps.inv b, by
    have := mul_inv b hb; grind⟩

/-! ## The group law -/

section Line
variable {K : Type} [Lean.Grind.Field K]

/-- `l` is the slope of the chord, or tangent, through two curve points. -/
def Line (x₁ y₁ x₂ y₂ l : K) : Prop :=
  y₁ = y₂ + l * (x₁ - x₂) ∧ l * (y₁ + y₂) = x₁ * x₁ + x₁ * x₂ + x₂ * x₂

theorem Line.key {x₁ y₁ x₂ y₂ x₃ y₃ l m : K} (h : Line x₁ y₁ x₂ y₂ l)
    (h' : Line x₂ y₂ x₃ y₃ m) :
    (l - m) * ((l + m) * (x₃ - x₂) + 2 * y₂) = (x₁ - x₃) * (x₁ + x₂ + x₃ - l * l) := by
  unfold Line at *; grind

theorem Line.unique {x₁ y₁ x₂ y₂ l m : K} (h : Line x₁ y₁ x₂ y₂ l) (h' : Line x₁ y₁ x₂ y₂ m)
    (hn : ¬(x₁ = x₂ ∧ y₁ = -y₂)) : l = m := by
  unfold Line at *; grind

theorem Line.left {x₁ y₁ x₂ y₂ x₃ y₃ l m k : K} (h : Line x₁ y₁ x₂ y₂ l)
    (h' : Line x₂ y₂ x₃ y₃ m) (hk : k * (l - m) = x₁ - x₃) (hn : l ≠ m) :
    Line (l * l - x₁ - x₂) (l * (x₁ - (l * l - x₁ - x₂)) - y₁) x₃ y₃ (k - l) := by
  have hi : (l - m) * (l - m)⁻¹ = 1 := by grind
  unfold Line at *; constructor <;> grind

theorem Line.right {x₁ y₁ x₂ y₂ x₃ y₃ l m k : K} (h : Line x₁ y₁ x₂ y₂ l)
    (h' : Line x₂ y₂ x₃ y₃ m) (hk : k * (l - m) = x₁ - x₃) (hn : l ≠ m) :
    Line x₁ y₁ (m * m - x₂ - x₃) (m * (x₂ - (m * m - x₂ - x₃)) - y₂) (k - m) := by
  have hi : (l - m) * (l - m)⁻¹ = 1 := by grind
  unfold Line at *; constructor <;> grind

end Line

/-- The sum along a line of slope `l`. -/
def third (x₁ y₁ x₂ l : F) : Point :=
  .affine (l * l - x₁ - x₂) (l * (x₁ - (l * l - x₁ - x₂)) - y₁)

theorem add_vertical {x₁ y₁ x₂ y₂ : F} (h : x₁ = x₂ ∧ y₁ = -y₂) :
    add (.affine x₁ y₁) (.affine x₂ y₂) = .infinity := if_pos h

/-- Two curve points not on a vertical line have a slope, and it gives their sum. -/
theorem exists_line {x₁ y₁ x₂ y₂ : F} (h₁ : Point.OnCurve (.affine x₁ y₁))
    (h₂ : Point.OnCurve (.affine x₂ y₂)) (hn : ¬(x₁ = x₂ ∧ y₁ = -y₂)) :
    ∃ l, Line x₁ y₁ x₂ y₂ l ∧ add (.affine x₁ y₁) (.affine x₂ y₂) = third x₁ y₁ x₂ l := by
  refine ⟨_, ?_, if_neg hn⟩
  simp only [Point.OnCurve] at h₁ h₂
  split
  · have hy : y₁ = y₂ := by grind
    have := quotient_mul (3 * x₁ * x₁) (b := 2 * y₁) (by grind)
    unfold Line; constructor <;> grind
  · have := quotient_mul (y₂ - y₁) (b := x₂ - x₁) (by grind)
    unfold Line; constructor <;> grind

theorem add_line {x₁ y₁ x₂ y₂ l : F} (h₁ : Point.OnCurve (.affine x₁ y₁))
    (h₂ : Point.OnCurve (.affine x₂ y₂)) (hn : ¬(x₁ = x₂ ∧ y₁ = -y₂))
    (hl : Line x₁ y₁ x₂ y₂ l) : add (.affine x₁ y₁) (.affine x₂ y₂) = third x₁ y₁ x₂ l := by
  obtain ⟨m, hm, h⟩ := exists_line h₁ h₂ hn
  rw [h, hl.unique hm hn]

theorem add_infinity (Q : Point) : add Q .infinity = Q := by cases Q <;> rfl

theorem infinity_add (Q : Point) : add .infinity Q = Q := by cases Q <;> rfl

theorem add_neg (Q : Point) : add Q (neg Q) = .infinity := by
  cases Q with
  | infinity => rfl
  | affine x y => exact add_vertical (by grind)

theorem neg_neg (Q : Point) : neg (neg Q) = Q := by
  cases Q <;> simp only [neg, Point.affine.injEq, true_and]; grind

theorem neg_onCurve {Q : Point} (h : Q.OnCurve) : (neg Q).OnCurve := by
  cases Q <;> simp only [neg, Point.OnCurve] at *; grind

theorem add_onCurve {Q R : Point} (hQ : Q.OnCurve) (hR : R.OnCurve) : (add Q R).OnCurve := by
  cases Q with
  | infinity => rwa [infinity_add]
  | affine x₁ y₁ =>
    cases R with
    | infinity => exact hQ
    | affine x₂ y₂ =>
      by_cases hn : x₁ = x₂ ∧ y₁ = -y₂
      · rw [add_vertical hn]; trivial
      · obtain ⟨l, hl, h⟩ := exists_line hQ hR hn
        rw [h]; simp only [third, Point.OnCurve, Line] at *; grind

theorem add_comm {Q R : Point} (hQ : Q.OnCurve) (hR : R.OnCurve) : add Q R = add R Q := by
  cases Q with
  | infinity => rw [infinity_add, add_infinity]
  | affine x₁ y₁ =>
    cases R with
    | infinity => rfl
    | affine x₂ y₂ =>
      by_cases hn : x₁ = x₂ ∧ y₁ = -y₂
      · rw [add_vertical hn, add_vertical (by grind)]
      · obtain ⟨l, hl, h⟩ := exists_line hQ hR hn
        rw [h, add_line (l := l) hR hQ (by grind) (by unfold Line at *; grind)]
        simp only [third, Line, Point.affine.injEq] at *; grind

theorem neg_add {Q R : Point} (hQ : Q.OnCurve) (hR : R.OnCurve) :
    neg (add Q R) = add (neg Q) (neg R) := by
  cases Q with
  | infinity => rw [infinity_add]; exact (infinity_add _).symm
  | affine x₁ y₁ =>
    cases R with
    | infinity => rfl
    | affine x₂ y₂ =>
      by_cases hn : x₁ = x₂ ∧ y₁ = -y₂
      · rw [add_vertical hn]; exact (add_vertical (by grind)).symm
      · obtain ⟨l, hl, h⟩ := exists_line hQ hR hn
        rw [h]
        refine .trans ?_ (add_line (l := -l) (neg_onCurve hQ) (neg_onCurve hR) (by grind)
          (by unfold Line at *; grind)).symm
        simp only [third, neg, Point.affine.injEq]; grind

theorem neg_add_cancel {Q R : Point} (hQ : Q.OnCurve) (hR : R.OnCurve) :
    add (neg Q) (add Q R) = R := by
  cases Q with
  | infinity => rw [infinity_add]; exact infinity_add R
  | affine x₁ y₁ =>
    cases R with
    | infinity => exact (add_comm (neg_onCurve hQ) hQ).trans (add_neg _)
    | affine x₂ y₂ =>
      by_cases hn : x₁ = x₂ ∧ y₁ = -y₂
      · rw [add_vertical hn, add_infinity]; simp only [neg, Point.affine.injEq]; grind
      · obtain ⟨l, hl, h⟩ := exists_line hQ hR hn
        have hS := add_onCurve hQ hR
        rw [h] at hS ⊢
        refine (add_line (l := -l) (neg_onCurve hQ) hS ?_ ?_).trans ?_
        · clear hn h hS
          rintro ⟨hx, hy⟩
          simp only [Line, Point.OnCurve] at *
          have i2 := mul_inv 2 (by decide)
          have i3 := mul_inv 3 (by decide)
          generalize FieldOps.inv (2 : F) = c at i2
          generalize FieldOps.inv (3 : F) = d at i3
          have h0 : 2 * y₁ = 0 := by grind
          have h0 : y₁ = 0 := by grind
          subst h0
          have h1 : 3 * (x₁ * x₁) = 0 := by grind
          have h1 : x₁ * x₁ = 0 := by grind
          rw [h1, Lean.Grind.Semiring.zero_mul, Lean.Grind.Semiring.zero_mul] at hQ
          exact absurd (hQ : (0 : F) = 0 + 3) (by decide)
        · simp only [Line, Point.OnCurve, third] at *; clear h; grind
        · simp only [third, Line, Point.affine.injEq] at *; grind

theorem add_eq_infinity {Q R : Point} (hQ : Q.OnCurve) (hR : R.OnCurve)
    (h : add Q R = .infinity) : R = neg Q := by
  rw [← neg_add_cancel hQ hR, h, add_infinity]

theorem add_assoc {Q R S : Point} (hQ : Q.OnCurve) (hR : R.OnCurve) (hS : S.OnCurve) :
    add (add Q R) S = add Q (add R S) := by
  by_cases h₁ : add Q R = .infinity
  · obtain rfl := add_eq_infinity hQ hR h₁
    have := neg_add_cancel hR hS
    rw [neg_neg] at this
    rw [h₁, this, infinity_add]
  by_cases h₂ : add R S = .infinity
  · obtain rfl := add_eq_infinity hR hS h₂
    rw [h₂, add_infinity, add_comm (add_onCurve hQ hR) hS, add_comm hQ hR, neg_add_cancel hR hQ]
  by_cases h₃ : add (add Q R) S = .infinity
  · obtain rfl := add_eq_infinity (add_onCurve hQ hR) hS h₃
    rw [h₃, add_comm hQ hR, neg_add hR hQ]
    have := neg_add_cancel (neg_onCurve hR) (neg_onCurve hQ)
    rw [neg_neg] at this
    rw [this, add_neg]
  by_cases h₄ : add Q (add R S) = .infinity
  · have h := congrArg neg (add_eq_infinity hQ (add_onCurve hR hS) h₄)
    rw [neg_neg] at h
    subst h
    rw [neg_add hR hS, add_comm (neg_onCurve hR) (neg_onCurve hS),
      add_comm (add_onCurve (neg_onCurve hS) (neg_onCurve hR)) hR,
      add_comm (neg_onCurve hS) (neg_onCurve hR)]
    have := neg_add_cancel (neg_onCurve hR) (neg_onCurve hS)
    rw [neg_neg] at this
    rw [this, add_comm (neg_onCurve hS) hS, add_neg, add_comm (add_onCurve (neg_onCurve hR)
      (neg_onCurve hS)) (add_onCurve hR hS), ← neg_add hR hS, add_neg]
  cases Q with
  | infinity => rw [infinity_add, infinity_add]
  | affine x₁ y₁ =>
  cases R with
  | infinity => rw [add_infinity, infinity_add]
  | affine x₂ y₂ =>
  cases S with
  | infinity => rw [add_infinity, add_infinity]
  | affine x₃ y₃ =>
    obtain ⟨l, hl, e₁⟩ := exists_line hQ hR (h₁ <| add_vertical ·)
    obtain ⟨m, hm, e₂⟩ := exists_line hR hS (h₂ <| add_vertical ·)
    have hT := add_onCurve hQ hR
    have hU := add_onCurve hR hS
    by_cases hlm : l = m
    · by_cases hx : x₁ = x₃
      · obtain rfl : y₁ = y₃ := by simp only [Line] at *; grind
        subst hx
        rw [add_comm hT hS, add_comm hR hS]
      · refine absurd ?_ h₃
        have := hl.key hm
        rw [e₁]; refine add_vertical ?_
        simp only [Line] at *; grind
    · have hk : (x₁ - x₃) * (l - m)⁻¹ * (l - m) = x₁ - x₃ := by grind
      rw [e₁] at hT h₃ ⊢
      rw [e₂] at hU h₄ ⊢
      refine (add_line hT hS (h₃ <| add_vertical ·) (hl.left hm hk hlm)).trans
        (.trans ?_ (add_line hQ hU (h₄ <| add_vertical ·) (hl.right hm hk hlm)).symm)
      generalize (x₁ - x₃) * (l - m)⁻¹ = k at hk
      simp only [third, Line, Point.affine.injEq] at *; constructor <;> grind

theorem times_onCurve {Q : Point} (h : Q.OnCurve) : ∀ k, (times k Q).OnCurve
  | 0 => trivial
  | k + 1 => add_onCurve (times_onCurve h k) h

theorem times_add {Q : Point} (h : Q.OnCurve) (m : Nat) :
    ∀ n, times (m + n) Q = add (times m Q) (times n Q)
  | 0 => (add_infinity _).symm
  | n + 1 => by
    rw [← Nat.add_assoc, times, times_add h m n, times,
      add_assoc (times_onCurve h m) (times_onCurve h n) h]

theorem times_double {Q : Point} (h : Q.OnCurve) : ∀ k, times k (add Q Q) = times (2 * k) Q
  | 0 => rfl
  | k + 1 => by
    rw [times, times_double h k, show 2 * (k + 1) = 2 * k + 2 from rfl, times_add h (2 * k) 2]
    simp only [times, infinity_add]

end GroupLaws

/-! ## The implementation computes the reference -/

/-- The implementation's points as reference points. -/
def ofImpl : Pt F → Point
  | .inf => .infinity
  | .aff x y => .affine x y

theorem quotient_eq (a : F) {b : F} (hb : b ≠ 0) : quotient a b = a * FieldOps.inv b := by
  have := quotient_mul a hb
  have := mul_inv b hb
  grind

theorem impl_double {Q : Pt F} (h : (ofImpl Q).OnCurve) :
    ofImpl (Bn254.curve.double Q) = add (ofImpl Q) (ofImpl Q) := by
  cases Q with
  | inf => rfl
  | aff x y =>
    simp only [Curve.double, ofImpl]
    have hb : (y == FieldOps.zero) = decide (y = 0) := rfl
    rw [hb]
    by_cases h0 : y = 0
    · subst h0; exact (add_vertical ⟨rfl, by grind⟩).symm
    · have i2 := mul_inv 2 (by decide)
      generalize FieldOps.inv (2 : F) = c at i2
      have h2 : 2 * y ≠ 0 := fun e => h0 <| by
        rw [show y = c * (2 * y) by grind, e]; grind
      have hn : ¬(x = x ∧ y = -y) := by grind
      rw [decide_eq_false h0]
      have e : quotient (3 * x * x) (2 * y) = (3 * x * x + 0) * FieldOps.inv (2 * y) := by
        rw [quotient_eq _ h2, Lean.Grind.Semiring.add_zero]
      refine .trans ?_ (if_neg hn).symm
      simp only [if_true, e]
      rfl

theorem impl_add {Q R : Pt F} (hQ : (ofImpl Q).OnCurve) (hR : (ofImpl R).OnCurve) :
    ofImpl (Bn254.curve.add Q R) = add (ofImpl Q) (ofImpl R) := by
  cases Q with
  | inf => exact (infinity_add _).symm
  | aff x₁ y₁ =>
  cases R with
  | inf => rfl
  | aff x₂ y₂ =>
    have hx : (x₁ == x₂) = decide (x₁ = x₂) := rfl
    have hy : (y₁ == y₂) = decide (y₁ = y₂) := rfl
    simp only [Curve.add, hx, hy, decide_eq_true_eq]
    split
    · next e =>
      subst e
      split
      · next e => subst e; exact impl_double hQ
      · simp only [ofImpl, Point.OnCurve] at *
        have := mul_inv (y₁ - y₂) (by grind)
        exact (add_vertical ⟨rfl, by grind⟩).symm
    · next e =>
      have hn : ¬(x₁ = x₂ ∧ y₁ = -y₂) := fun h => e h.1
      simp only [ofImpl, add, if_neg hn, if_neg e, quotient_eq (y₂ - y₁) (b := x₂ - x₁) (by grind)]

theorem impl_mul_go : ∀ (n k : Nat) (Q R : Pt F), k < 2 ^ n → (ofImpl Q).OnCurve →
    (ofImpl R).OnCurve →
    ofImpl (Curve.mul.go Bn254.curve n k Q R) = add (ofImpl R) (times k (ofImpl Q))
  | 0, k, Q, R, h, _, _ => by
    rw [show k = 0 by simpa using h]; exact (add_infinity _).symm
  | n + 1, k, Q, R, h, hQ, hR => by
    rw [Curve.mul.go]
    split
    · next e => subst e; exact (add_infinity _).symm
    · have hd := impl_double hQ
      have hD : (ofImpl (Bn254.curve.double Q)).OnCurve := hd ▸ add_onCurve hQ hQ
      have hk : k / 2 < 2 ^ n := by rw [Nat.pow_succ] at h; omega
      split
      · have ha := impl_add hR hQ
        rw [impl_mul_go n _ _ _ hk hD (ha ▸ add_onCurve hR hQ), ha, hd, times_double hQ,
          add_assoc hR hQ (times_onCurve hQ _), add_comm hQ (times_onCurve hQ _)]
        exact congrArg (add _ <| times · _) (by omega : 2 * (k / 2) + 1 = k)
      · rw [impl_mul_go n _ _ _ hk hD hR, hd, times_double hQ, show 2 * (k / 2) = k by omega]

theorem impl_mul (k : Nat) {Q : Pt F} (hQ : (ofImpl Q).OnCurve) :
    ofImpl (Bn254.curve.mul k Q) = times k (ofImpl Q) := by
  rw [Curve.mul, impl_mul_go _ _ _ .inf (lt_two_pow_bitLength k) hQ (by trivial)]
  exact infinity_add _

/-! ## Bytes -/

theorem readPad_eq (d : Bytes) (s len : Nat) :
    readPad d s len = (List.range len).map fun j => byteAt d (s + j) := by
  refine List.ext_getElem (by simp [readPad_length]) fun j h₁ h₂ => ?_
  simp only [List.length_map, List.length_range] at h₂
  simp only [readPad, List.getElem_append, List.getElem_map, List.getElem_range,
    List.getElem_take, List.getElem_drop, List.getElem_replicate, byteAt,
    List.getD_eq_getElem?_getD]
  split
  · next h => rw [List.getElem?_eq_getElem]; rfl
  · next h =>
    simp only [List.length_map, List.length_take, List.length_drop] at h
    rw [List.getElem?_eq_none (by omega)]; rfl

theorem readNat_eq (d : Bytes) (s : Nat) : readNat d s 32 = wordAt d s := by
  rw [readNat, readPad_eq]; simp only [ofBE, Hashes.ofBytes, List.foldl_map]; rfl

theorem readPad_fst (d : Bytes) (s : Nat) :
    ofBE ((readPad d s 64).take 32) = wordAt d s := by
  rw [← readNat_eq, readNat, readPad_eq, readPad_eq, ← List.map_take, List.take_range]; rfl

theorem readPad_snd (d : Bytes) (s : Nat) :
    ofBE (((readPad d s 64).drop 32).take 32) = wordAt d (s + 32) := by
  rw [← readNat_eq, readNat, readPad_eq, readPad_eq]
  exact congrArg ofBE (List.ext_getElem (by simp) (by simp [Nat.add_assoc]))

theorem impl_onCurve (Q : Pt F) : Bn254.curve.onCurve Q = true ↔ (ofImpl Q).OnCurve := by
  cases Q with
  | inf => exact iff_of_true rfl trivial
  | aff x y =>
    show decide (y * y = x * x * x + 0 * x + 3) = true ↔ y * y = x * x * x + 3
    rw [decide_eq_true_eq, Lean.Grind.Semiring.zero_mul, Lean.Grind.Semiring.add_zero]

theorem impl_decode (d : Bytes) (s : Nat) :
    (Bn254.decodeG1 (readPad d s 64)).map (ofImpl ·.1) = pointAt d s := by
  simp only [Bn254.decodeG1, readPad_fst, readPad_snd, Bn254.coord, pointAt]
  by_cases hx : wordAt d s < P
  · rw [dif_pos (show wordAt d s < Bn254.p from hx)]
    by_cases hy : wordAt d (s + 32) < P
    · rw [dif_pos (show wordAt d (s + 32) < Bn254.p from hy), dif_pos ⟨hx, hy⟩]
      simp only [Option.bind_eq_bind, Option.bind_some, Fin.ext_iff (b := (0 : F)), Fin.val_zero]
      by_cases h0 : wordAt d s = 0 ∧ wordAt d (s + 32) = 0
      · simp only [if_pos h0]; rfl
      · simp only [if_neg h0]
        by_cases hc : Point.OnCurve (.affine ⟨_, hx⟩ ⟨_, hy⟩)
        · rw [dif_pos ((impl_onCurve (.aff _ _)).2 hc)]; exact (if_pos hc).symm
        · rw [dif_neg (mt (impl_onCurve (.aff _ _)).1 hc)]; exact (if_neg hc).symm
    · rw [dif_neg (show ¬wordAt d (s + 32) < Bn254.p from hy),
        dif_neg (show ¬(wordAt d s < P ∧ wordAt d (s + 32) < P) from fun h => hy h.2)]; rfl
  · rw [dif_neg (show ¬wordAt d s < Bn254.p from hx),
      dif_neg (show ¬(wordAt d s < P ∧ wordAt d (s + 32) < P) from fun h => hx h.1)]; rfl

theorem word_eq (n : Nat) : word n = encodeWord n := by
  refine List.ext_getElem (by simp [word, toBE_length, encodeWord]) fun j h₁ h₂ => ?_
  simp only [encodeWord, List.length_map, List.length_range] at h₂
  simp only [word, toBE, Hashes.beBytes, encodeWord, List.getElem_map, List.getElem_reverse,
    List.getElem_range, List.length_range, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact UInt8.toNat.inj (by simp [Nat.toUInt8])

theorem impl_encode (Q : Pt F) : Bn254.encodeG1 Q = encode (ofImpl Q) := by
  cases Q <;> simp only [Bn254.encodeG1, encode, ofImpl, word_eq]

/-- **`ECADD` meets the reference on every input.** -/
theorem add_eq_ecadd (d : Bytes) : Bn254.add d = ecadd d := by
  rw [Bn254.add, ecadd, ← impl_decode, ← impl_decode]
  cases Bn254.decodeG1 (readPad d 0 64) with
  | none => rfl
  | some Q =>
  cases Bn254.decodeG1 (readPad d 64 64) with
  | none => rfl
  | some R =>
    exact congrArg some ((impl_encode _).trans
      (congrArg encode (impl_add ((impl_onCurve _).1 Q.2) ((impl_onCurve _).1 R.2))))

/-- **`ECMUL` meets the reference on every input.** -/
theorem mul_eq_ecmul (d : Bytes) : Bn254.mul d = ecmul d := by
  rw [Bn254.mul, ecmul, ← impl_decode, readNat_eq]
  cases Bn254.decodeG1 (readPad d 0 64) with
  | none => rfl
  | some Q =>
    exact congrArg some ((impl_encode _).trans
      (congrArg encode (impl_mul _ ((impl_onCurve _).1 Q.2))))

/-! ## Laws a caller relies on -/

theorem pointAt_onCurve {d : Bytes} {i : Nat} {Q : Point} (h : pointAt d i = some Q) :
    Q.OnCurve := by
  unfold pointAt at h
  split at h
  · dsimp only at h
    split at h
    · cases h; trivial
    · split at h
      · next hc => cases h; exact hc
      · cases h
  · cases h

theorem wordAt_encodeWord (a b : Bytes) {n : Nat} (hn : n < 2 ^ 256) :
    wordAt (a ++ (encodeWord n ++ b)) a.length = n := by
  have h : ∀ k ≤ 32, (List.range k).foldl
      (fun m j => 256 * m + byteAt (a ++ (encodeWord n ++ b)) (a.length + j)) 0 =
        n / 256 ^ (32 - k) := by
    intro k hk
    induction k with
    | zero => exact (Nat.div_eq_of_lt (by simpa using hn)).symm
    | succ k ih =>
      have hb : byteAt (a ++ (encodeWord n ++ b)) (a.length + k) = n / 256 ^ (31 - k) % 256 := by
        rw [byteAt, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          List.getElem?_append_left (by simp [encodeWord]; omega)]
        simp [encodeWord, show k < 32 by omega]
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil, hb,
        show 32 - k = (31 - k) + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
        show 32 - (k + 1) = 31 - k by omega]
      omega
  simpa using h 32 (Nat.le_refl _)

/-- Encoding a point and reading it back gives the point. -/
theorem pointAt_encode (a b : Bytes) {Q : Point} (h : Q.OnCurve) :
    pointAt (a ++ (encode Q ++ b)) a.length = some Q := by
  have hw (m n : Nat) (hm : m < P) (hn : n < P) :
      wordAt (a ++ (encodeWord m ++ encodeWord n ++ b)) a.length = m ∧
      wordAt (a ++ (encodeWord m ++ encodeWord n ++ b)) (a.length + 32) = n := by
    have hP : P < 2 ^ 256 := by decide
    rw [List.append_assoc]
    refine ⟨wordAt_encodeWord a _ (by omega), ?_⟩
    have := wordAt_encodeWord (a ++ encodeWord m) b (n := n) (by omega)
    rwa [List.append_assoc, List.length_append, show (encodeWord m).length = 32 by
      simp [encodeWord]] at this
  cases Q with
  | infinity =>
    obtain ⟨h₁, h₂⟩ := hw 0 0 (by decide) (by decide)
    simp only [pointAt, encode, h₁, h₂]; rfl
  | affine x y =>
    obtain ⟨h₁, h₂⟩ := hw x.val y.val x.isLt y.isLt
    simp only [pointAt, encode, h₁, h₂, x.isLt, y.isLt, and_self, dite_true]
    rw [if_neg]; exact if_pos h
    rintro ⟨h₀, h₁⟩
    obtain rfl : x = 0 := h₀
    obtain rfl : y = 0 := h₁
    exact absurd (show (0 : F) * 0 = 0 * 0 * 0 + 3 from h) (by decide)

theorem encode_length (Q : Point) : (encode Q).length = 64 := by
  cases Q <;> simp [encode, encodeWord]

/-- On two encoded curve points `ECADD` returns their sum. -/
theorem add_encode {Q R : Point} (hQ : Q.OnCurve) (hR : R.OnCurve) :
    Bn254.add (encode Q ++ encode R) = some (encode (add Q R)) := by
  have h₂ := pointAt_encode (encode Q) [] hR
  rw [List.append_nil, encode_length] at h₂
  rw [add_eq_ecadd, ecadd, show pointAt (encode Q ++ encode R) 0 = some Q from
    pointAt_encode [] _ hQ, h₂]
  rfl

/-- On an encoded curve point and a scalar `ECMUL` returns the repeated sum. -/
theorem mul_encode {Q : Point} (hQ : Q.OnCurve) {k : Nat} (hk : k < 2 ^ 256) :
    Bn254.mul (encode Q ++ encodeWord k) = some (encode (times k Q)) := by
  have h₂ := wordAt_encodeWord (encode Q) [] hk
  rw [List.append_nil, encode_length] at h₂
  rw [mul_eq_ecmul, ecmul, show pointAt (encode Q ++ encodeWord k) 0 = some Q from
    pointAt_encode [] _ hQ, h₂]
  rfl

/-- A successful `ECADD` returns an encoded curve point. -/
theorem add_result {d out : Bytes} (h : Bn254.add d = some out) :
    ∃ Q : Point, Q.OnCurve ∧ out = encode Q := by
  rw [add_eq_ecadd, ecadd] at h
  obtain ⟨Q, hQ, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨R, hR, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨_, add_onCurve (pointAt_onCurve hQ) (pointAt_onCurve hR), (Option.some.inj h).symm⟩

/-- A successful `ECMUL` returns an encoded curve point. -/
theorem mul_result {d out : Bytes} (h : Bn254.mul d = some out) :
    ∃ Q : Point, Q.OnCurve ∧ out = encode Q := by
  rw [mul_eq_ecmul, ecmul] at h
  obtain ⟨Q, hQ, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨_, times_onCurve (pointAt_onCurve hQ) _, (Option.some.inj h).symm⟩

theorem add_identity {Q : Point} (h : Q.OnCurve) :
    Bn254.add (encode Q ++ encode .infinity) = some (encode Q) ∧
    Bn254.add (encode .infinity ++ encode Q) = some (encode Q) := by
  have h₀ : Point.infinity.OnCurve := trivial
  rw [add_encode h h₀, add_encode h₀ h, add_infinity, infinity_add]; exact ⟨rfl, rfl⟩

theorem add_inverse {Q : Point} (h : Q.OnCurve) :
    Bn254.add (encode Q ++ encode (neg Q)) = some (encode .infinity) := by
  rw [add_encode h (neg_onCurve h), add_neg]

theorem add_commutes {Q R : Point} (hQ : Q.OnCurve) (hR : R.OnCurve) :
    Bn254.add (encode Q ++ encode R) = Bn254.add (encode R ++ encode Q) := by
  rw [add_encode hQ hR, add_encode hR hQ, add_comm hQ hR]

/-- `ECMUL` by zero is infinity. -/
theorem mul_zero {Q : Point} (h : Q.OnCurve) :
    Bn254.mul (encode Q ++ encodeWord 0) = some (encode .infinity) := mul_encode h (by decide)

/-- `ECMUL` by `k + 1` is `ECMUL` by `k` followed by one `ECADD`. -/
theorem mul_succ {Q : Point} (h : Q.OnCurve) {k : Nat} (hk : k + 1 < 2 ^ 256) :
    Bn254.mul (encode Q ++ encodeWord (k + 1)) =
      (Bn254.mul (encode Q ++ encodeWord k)).bind fun r => Bn254.add (r ++ encode Q) := by
  rw [mul_encode h hk, mul_encode h (by omega), Option.bind_some, add_encode (times_onCurve h k) h]
  rfl

/-- What makes 64 bytes no point: a coordinate not below `P`, or a pair off the curve. -/
def Rejected (d : Bytes) (i : Nat) : Prop :=
  P ≤ wordAt d i ∨ P ≤ wordAt d (i + 32) ∨ ¬(wordAt d i = 0 ∧ wordAt d (i + 32) = 0) ∧
    wordAt d (i + 32) ^ 2 % P ≠ (wordAt d i ^ 3 + 3) % P

theorem decode_eq_none (d : Bytes) (i : Nat) :
    Bn254.decodeG1 (readPad d i 64) = none ↔ Rejected d i := by
  rw [Bn254.decodeG1_eq_none_iff]
  simp only [readPad_fst, readPad_snd, Rejected, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rfl

theorem add_rejects (d : Bytes) : Bn254.add d = none ↔ Rejected d 0 ∨ Rejected d 64 := by
  rw [Bn254.add_eq_none_iff, decode_eq_none, decode_eq_none]

theorem mul_rejects (d : Bytes) : Bn254.mul d = none ↔ Rejected d 0 := by
  rw [Bn254.mul_eq_none_iff, decode_eq_none]

/-! ## Boundary controls -/

theorem readPad_congr {d e : Bytes} {s len n : Nat} (h : ∀ i < n, byteAt d i = byteAt e i)
    (hn : s + len ≤ n) : readPad d s len = readPad e s len := by
  rw [readPad_eq, readPad_eq]
  exact List.map_congr_left fun j hj => h _ (by have := List.mem_range.1 hj; omega)

theorem byteAt_take (d : Bytes) (n i : Nat) (h : i < n) : byteAt (d.take n) i = byteAt d i := by
  simp [byteAt, h]

theorem byteAt_zeros (d : Bytes) (n i : Nat) :
    byteAt (d ++ List.replicate n 0) i = byteAt d i := by
  simp only [byteAt, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
  split
  · rfl
  · next h => rw [List.getElem?_eq_none (by omega)]; split <;> rfl

/-- Overlong input: `ECADD` reads 128 bytes and `ECMUL` 96. -/
theorem overlong (d : Bytes) :
    Bn254.add (d.take 128) = Bn254.add d ∧ Bn254.mul (d.take 96) = Bn254.mul d := by
  simp only [Bn254.add, Bn254.mul, readNat,
    readPad_congr (byteAt_take d 128) (show 0 + 64 ≤ 128 by decide),
    readPad_congr (byteAt_take d 128) (show 64 + 64 ≤ 128 by decide),
    readPad_congr (byteAt_take d 96) (show 0 + 64 ≤ 96 by decide),
    readPad_congr (byteAt_take d 96) (show 64 + 32 ≤ 96 by decide), and_self]

/-- Short input reads as if padded with zeros. -/
theorem short (d : Bytes) (n : Nat) :
    Bn254.add (d ++ List.replicate n 0) = Bn254.add d ∧
    Bn254.mul (d ++ List.replicate n 0) = Bn254.mul d := by
  have h (s len : Nat) := readPad_congr (n := s + len) (s := s) (len := len)
    (fun i _ => byteAt_zeros d n i) (Nat.le_refl _)
  simp only [Bn254.add, Bn254.mul, readNat, h, and_self]

example : Bn254.add [] = some (List.replicate 64 0) := by decide +kernel
example : Bn254.mul [] = some (List.replicate 64 0) := by decide +kernel

/-- The point `(1, 2)` used by the controls. -/
def G : Point := .affine 1 2

example : Bn254.add (encode G) = some (encode G) := by decide +kernel
-- Cut inside `y = 2`, the pair reads as `(1, 0)`, which is off the curve.
example : Bn254.add ((encode G).take 63) = none := by decide +kernel
example : Bn254.mul (encode G) = some (encode .infinity) := by decide +kernel
example : Bn254.mul (encode G ++ encodeWord 1 ++ [255]) = some (encode G) := by decide +kernel
example : Bn254.add (encode G ++ encode .infinity ++ [255]) = some (encode G) := by decide +kernel
-- `P` is no coordinate, though it is zero modulo `P`; `P - 1` is one, on and off the curve.
example : Bn254.add (encodeWord P ++ encodeWord 0) = none := by decide +kernel
example : Bn254.mul (encodeWord 1 ++ encodeWord (P + 2)) = none := by decide +kernel
example : (Bn254.add (encodeWord (P - 1) ++ encodeWord
    17918450306617730576773466553562392805212959031101866706334976164702657599807)).isSome := by decide +kernel
example : Bn254.mul (encodeWord (P - 1) ++ encodeWord 2) = none := by decide +kernel

/-- The gas is constant (EIP-1108's prices) whatever the input's length. -/
example (d : Bytes) : Osaka.gas .bnAdd d = 150 ∧ Osaka.gas .bnMul d = 6000 := ⟨rfl, rfl⟩

open Solidity.Semantics.Nondeterminism (ForkSpec) in
example :
    ForkSpec.osaka.precompileOutcome? Osaka.fixed 6 [] 149 = some (.revert []) ∧
    ForkSpec.osaka.precompileOutcome? Osaka.fixed 6 [] 150 =
      some (.success (List.replicate 64 0)) := by decide +kernel

open Solidity.Semantics.Nondeterminism (ForkSpec) in
example :
    ForkSpec.osaka.precompileOutcome? Osaka.fixed 7 [] 5999 = some (.revert []) ∧
    ForkSpec.osaka.precompileOutcome? Osaka.fixed 7 [] 6000 =
      some (.success (List.replicate 64 0)) := by decide +kernel

/-! Vectors computed for this file in Python, by `py_ecc` 8 and by a separate affine
implementation with `pow(b, -1, p)`, which agree: `7G`, `11G`, `18G` and `35G`. -/

def G7 : Bytes :=
    encodeWord 10415861484417082502655338383609494480414113902179649885744799961447382638712 ++
    encodeWord 10196215078179488638353184030336251401353352596818396260819493263908881608606
def G11 : Bytes :=
    encodeWord 19033251874843656108471242320417533909414939332036131356573128480367742634479 ++
    encodeWord 20792135454608030201903199625673964159744755218442260092768620403349374102584
def G18 : Bytes :=
    encodeWord 20687098839691105097230132006705975099432129393118730698937199498853576759031 ++
    encodeWord 2784555085364475896955849729890301289648525422842103121195101376751786827234
def G35 : Bytes :=
    encodeWord 19603121658858655875247255127227546065511167701958109023745805570144594432590 ++
    encodeWord 18396643206309242224060210403331962159520263222429416365150105776739848612253

example : Bn254.add (G7 ++ G11) = some G18 := by decide +kernel
example : Bn254.mul (encode G ++ encodeWord 18) = some G18 := by decide +kernel
-- A scalar above the group order is accepted; compiled, as the kernel needs 11 s for it.
#guard Bn254.mul (G7 ++ encodeWord (Bn254.r + 5)) == some G35
/-- info: 'Solidity.Bn254Spec.add_eq_ecadd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_eq_ecadd
/-- info: 'Solidity.Bn254Spec.mul_eq_ecmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mul_eq_ecmul
/-- info: 'Solidity.Bn254Spec.mul_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mul_succ
/-- info: 'Solidity.Bn254Spec.add_rejects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms add_rejects

end Solidity.Bn254Spec
