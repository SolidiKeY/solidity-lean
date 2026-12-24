import Solidity.Precompiles.Osaka
import Solidity.Frontend.Static.Closure

/-!
# `ECADD` computes EIP-196's reference

The reference follows EIP-196: points of `y² = x³ + 3` over `F_p`, addition by the
chord-and-tangent rule, big-endian words, input read as if followed by zeros. It uses nothing
of `Solidity/Precompiles/`. `add_eq_ecadd` holds for every input, without a premise; it
rests on the primality of `P`, certified here. `add_rejects` and `mul_rejects` say which
inputs fail; `overlong` and `short` treat input of the wrong length. The group laws and the
correctness of `ECMUL`'s successful results are not here.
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

theorem quotient_mul (a : F) {b : F} (hb : b ≠ 0) : quotient a b * b = a :=
  Classical.epsilon_spec (p := fun c => c * b = a) ⟨a * FieldOps.inv b, by
    have := mul_inv b hb; grind⟩

theorem add_vertical {x₁ y₁ x₂ y₂ : F} (h : x₁ = x₂ ∧ y₁ = -y₂) :
    add (.affine x₁ y₁) (.affine x₂ y₂) = .infinity := if_pos h

theorem infinity_add (Q : Point) : add .infinity Q = Q := by cases Q <;> rfl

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

/-- The generator `(1, 2)`. -/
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

/-! Vectors computed for this file in Python, by `py_ecc` 8 and by a separate affine
implementation with `pow(b, -1, p)`, which agree: `7G`, `11G` and `18G`. -/

def G7 : Bytes :=
    encodeWord 10415861484417082502655338383609494480414113902179649885744799961447382638712 ++
    encodeWord 10196215078179488638353184030336251401353352596818396260819493263908881608606
def G11 : Bytes :=
    encodeWord 19033251874843656108471242320417533909414939332036131356573128480367742634479 ++
    encodeWord 20792135454608030201903199625673964159744755218442260092768620403349374102584
def G18 : Bytes :=
    encodeWord 20687098839691105097230132006705975099432129393118730698937199498853576759031 ++
    encodeWord 2784555085364475896955849729890301289648525422842103121195101376751786827234
example : Bn254.add (G7 ++ G11) = some G18 := by decide +kernel
example : Bn254.mul (encode G ++ encodeWord 18) = some G18 := by decide +kernel
/-- info: 'Solidity.Bn254Spec.add_eq_ecadd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_eq_ecadd
/-- info: 'Solidity.Bn254Spec.add_rejects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms add_rejects

end Solidity.Bn254Spec
