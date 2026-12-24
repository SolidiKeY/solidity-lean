import Solidity.Precompiles.Bls12381

/-! # `BLS12_G1ADD` against EIP-2537

`Ref` is a reference for the G1 addition precompile written from EIP-2537, sharing no definition
with `Solidity/Precompiles/`. `g1Add_eq_ref` shows the implementation equal to it on every input.
This needs the implementation's inversion `a ^ (p - 2)` to be a field inverse, so `p` is proved
prime. The laws hold for any curve with `a = 0` over a field that `Agrees` with a reference
field; `toFq_agrees` is the instance for G1.

Not covered here: G2, associativity, multi-scalar multiplication, subgroup checks, pairing and the
field-to-curve maps. -/

namespace Solidity.PrecompileSpec.Bls12381

open Solidity.Precompiles FieldOps Solidity.Precompiles.Bls12381
open Solidity.Roadmap.Evm (Bytes)

/-! ## The modulus is prime -/
def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ m, m ∣ n → m = 1 ∨ m = n

theorem IsPrime.coprime {n a : Nat} (hn : IsPrime n) (ha : ¬ n ∣ a) : Nat.Coprime n a :=
  (hn.2 _ (Nat.gcd_dvd_left n a)).resolve_right fun h => ha (h ▸ Nat.gcd_dvd_right n a)

theorem exists_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ l, IsPrime l ∧ l ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m ∣ n ∧ m ≠ 1 ∧ m ≠ n
    · obtain ⟨m, hd, h1, h2⟩ := h; have hm := Nat.le_of_dvd (by omega) hd
      have h0 : m ≠ 0 := by rintro rfl; have := Nat.eq_zero_of_zero_dvd hd; omega
      obtain ⟨l, hl, hlm⟩ := ih m (by omega) (by omega)
      exact ⟨l, hl, Nat.dvd_trans hlm hd⟩
    · exact ⟨n, ⟨hn, fun m hm => by grind⟩, Nat.dvd_refl n⟩

theorem IsPrime.cancel {l a x y : Nat} (hl : IsPrime l) (ha : ¬ l ∣ a) (hx : x < l) (hy : y < l)
    (h : a * x % l = a * y % l) : x = y := by
  have key : ∀ x y, x < l → y < l → a * x % l = a * y % l → x ≤ y := by
    intro x y hx hy h
    have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)
    rw [← Nat.mul_sub] at hd
    have := Nat.eq_zero_of_dvd_of_lt ((hl.coprime ha).dvd_of_dvd_mul_left hd) (by omega); omega
  exact Nat.le_antisymm (key x y hx hy h) (key y x hy hx h.symm)

theorem perm_append_of_subset {M : List Nat} : ∀ {L : List Nat}, M.Nodup → M ⊆ L →
    ∃ R, L.Perm (M ++ R) := by
  induction M with
  | nil => exact fun _ _ => ⟨_, .refl _⟩
  | cons a M ih =>
    intro L hM hs
    rw [List.nodup_cons] at hM
    obtain ⟨R, hR⟩ := ih (L := L.erase a) hM.2 fun x hx =>
      (List.mem_erase_of_ne (by rintro rfl; exact hM.1 hx)).2 (hs (.tail _ hx))
    exact ⟨R, (List.perm_cons_erase (hs (.head _))).trans (hR.cons a)⟩

def prod (L : List Nat) : Nat := L.foldr (· * ·) 1

theorem prod_map_mod (a l : Nat) (L : List Nat) :
    prod (L.map (a * · % l)) % l = a ^ L.length * prod L % l := by
  induction L with
  | nil => simp [prod]
  | cons b L ih =>
    simp only [prod, List.map_cons, List.foldr_cons, List.length_cons] at *
    rw [Nat.mul_mod, ih, ← Nat.mul_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ]
    congr 1; grind

theorem IsPrime.not_dvd_prod {l : Nat} (hl : IsPrime l) : ∀ L : List Nat,
    (∀ x ∈ L, ¬ l ∣ x) → ¬ l ∣ prod L
  | [], _ => by have := hl.1; simp [prod]; omega
  | b :: L, h => fun hd => hl.not_dvd_prod L (fun x hx => h x (.tail _ hx))
      ((hl.coprime (h b (.head _))).dvd_of_dvd_mul_left hd)

/-- Fermat's little theorem. -/
theorem IsPrime.fermat {l a : Nat} (hl : IsPrime l) (ha : ¬ l ∣ a) : a ^ (l - 1) % l = 1 := by
  have h2 := hl.1
  let L := List.range' 1 (l - 1)
  have hL : ∀ x ∈ L, 0 < x ∧ x < l := fun x hx => by have := List.mem_range'_1.1 hx; omega
  have hnd : ∀ x ∈ L, ¬ l ∣ x := fun x hx hd => by
    have := Nat.le_of_dvd (hL x hx).1 hd; have := (hL x hx).2; omega
  have hn : (L.map (a * · % l)).Nodup := by
    refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ (List.nodup_range' (s := 1) (n := l - 1)))
    exact fun hx hy hne h => hne (hl.cancel ha (hL _ hx).2 (hL _ hy).2 h)
  have hs : L.map (a * · % l) ⊆ L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have h1 := Nat.mod_lt (a * x) (show 0 < l by omega)
    have h0 : a * x % l ≠ 0 := fun h =>
      hnd x hx ((hl.coprime ha).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h))
    exact List.mem_range'_1.2 (by omega)
  obtain ⟨R, hR⟩ := perm_append_of_subset hn hs
  obtain rfl : R = [] := List.length_eq_zero_iff.1 (by
    have := hR.length_eq; simp only [List.length_append, List.length_map] at this; omega)
  have hp := (List.append_nil _ ▸ hR).foldr_eq' (fun x _ y _ z => Nat.mul_left_comm y x z) 1
  have : prod L % l = a ^ (l - 1) * prod L % l := by
    rw [← List.length_range' (s := 1) (n := l - 1) (step := 1), ← prod_map_mod]
    exact congrArg (· % l) hp
  exact (hl.cancel (hl.not_dvd_prod L hnd) (Nat.mod_lt _ (by omega)) (by omega) (by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one, Nat.mul_comm, ← this]))

theorem powMod_go (m : Nat) : ∀ k b e r, e < 2 ^ k → r % m = r →
    powMod.go m k b e r = r * b ^ e % m
  | 0, b, e, r, he, hr => by
    obtain rfl : e = 0 := by omega
    simp [powMod.go, hr]
  | k + 1, b, e, r, he, hr => by
    unfold powMod.go; split
    · simp [*]
    · have hsq : (b * b) ^ (e / 2) * b ^ (e % 2) = b ^ e := by
        rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
      rw [powMod_go m k _ _ _ (by omega) (by split <;> simp [hr]), Nat.mul_mod, ← Nat.pow_mod,
        ← Nat.mul_mod, ← hsq]
      split
      · next h => rw [h, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; grind
      · next h => rw [show e % 2 = 0 by omega, Nat.pow_zero, Nat.mul_one]

theorem powMod_eq (b e m : Nat) : powMod b e m = b ^ e % m := by
  have he : e < 2 ^ bitLength e := by
    unfold bitLength; split
    · omega
    · exact Nat.lt_log2_self
  rw [powMod, powMod_go _ _ _ _ _ he (Nat.mod_mod _ _), Nat.mul_mod,
    ← Nat.pow_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul]

theorem pow_gcd_mod {l b : Nat} (hl : 2 ≤ l) (x y : Nat) (hx : b ^ x % l = 1)
    (hy : b ^ y % l = 1) : b ^ Nat.gcd x y % l = 1 := by
  induction x, y using Nat.gcd.induction with
  | H0 y => rwa [Nat.gcd_zero_left]
  | H1 x y h0 ih =>
    rw [Nat.gcd_rec]; refine ih ?_ hx
    rw [← Nat.div_add_mod y x, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, hx, Nat.one_pow,
      Nat.mod_eq_of_lt hl, Nat.one_mul, Nat.mod_mod] at hy
    exact hy

/-- Pocklington: with `q` prime, `n - 1 = q * m` and witness `a`, every prime divisor of `n` is
`1` modulo `q`. -/
theorem pocklington {n q m a : Nat} (hq : IsPrime q) (hm : n - 1 = q * m)
    (h1 : powMod a (n - 1) n = 1) (h2 : Nat.gcd (powMod a m n - 1) n = 1) {l : Nat}
    (hl : IsPrime l) (hln : l ∣ n) : q ∣ l - 1 := by
  refine Classical.byContradiction fun hd => ?_
  have h2l := hl.1
  rw [powMod_eq] at h1 h2
  have hb : (a ^ m) ^ q % l = 1 := by
    rw [← Nat.pow_mul, Nat.mul_comm, ← hm, ← Nat.mod_mod_of_dvd _ hln, h1, Nat.mod_eq_of_lt h2l]
  have hnd : ¬ l ∣ a ^ m := fun h => by
    rw [Nat.pow_mod, Nat.mod_eq_zero_of_dvd h, Nat.zero_pow (by have := hq.1; omega)] at hb; simp at hb
  have h := pow_gcd_mod h2l _ _ hb (hl.fermat hnd)
  rw [show Nat.gcd q (l - 1) = 1 from hq.coprime hd, Nat.pow_one] at h
  rw [← Nat.mod_mod_of_dvd _ hln, ← Nat.mod_eq_of_lt h2l] at h
  have := h2 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)) hln
  exact absurd (Nat.le_of_dvd Nat.one_pos this) (by omega)

/-- A primality certificate: a prime `q` dividing `n - 1` with witness `2`, `B * q` beyond the square
root of `n`, and no divisor `k * q + 1` with `0 < k < B`. -/
theorem isPrime_of_factor {n q : Nat} (B : Nat) (hq : IsPrime q)
    (h : 2 ≤ n ∧ n < (B * q) ^ 2 ∧ n - 1 = q * ((n - 1) / q) ∧ powMod 2 (n - 1) n = 1 ∧
      Nat.gcd (powMod 2 ((n - 1) / q) n - 1) n = 1 ∧ ∀ k < B, k = 0 ∨ n % (k * q + 1) ≠ 0) :
    IsPrime n := by
  obtain ⟨hn, hB, hm, h1, h2, hno⟩ := h
  have big : ∀ m, m ∣ n → 2 ≤ m → B * q < m := fun m hmn hm2 => by
    obtain ⟨l, hl, hlm⟩ := exists_prime_dvd m hm2
    have hln := Nat.dvd_trans hlm hmn
    obtain ⟨k, hk⟩ := pocklington hq hm h1 h2 hl hln
    have := hl.1; have := Nat.le_of_dvd (by omega) hlm
    have hkl : l = k * q + 1 := by rw [Nat.mul_comm]; omega
    rcases Nat.lt_or_ge k B with hkB | hkB
    · exact absurd (Nat.mod_eq_zero_of_dvd (hkl ▸ hln))
        ((hno k hkB).resolve_left (by rintro rfl; omega))
    · have := Nat.mul_le_mul_right q hkB; omega
  refine ⟨hn, fun m hmn => Classical.byContradiction fun h => ?_⟩
  obtain ⟨c, hc⟩ := id hmn
  have : m ≠ 0 ∧ c ≠ 0 ∧ c ≠ 1 := ⟨by rintro rfl; omega, by rintro rfl; omega, by rintro rfl; omega⟩
  have := Nat.mul_lt_mul'' (big m hmn (by omega)) (big c ⟨m, by rw [hc, Nat.mul_comm]⟩ (by omega))
  rw [Nat.pow_two] at hB; omega

/-- The base field modulus is prime. -/
theorem isPrime_p : IsPrime Bls12381.p := by
  have h : ∀ m < 1328, m ∣ 1327 → m = 1 ∨ m = 1327 := by decide +kernel
  have h0 : IsPrime 1327 :=
    ⟨by decide, fun m hm => h m (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hm)) hm⟩
  have h1 : IsPrime 421987 := isPrime_of_factor 1 h0 (by decide +kernel)
  have h2 : IsPrime 13090036741 := isPrime_of_factor 1 h1 (by decide +kernel)
  have h3 : IsPrime 3819663927398918131021 := isPrime_of_factor 5 h2 (by decide +kernel)
  have h4 : IsPrime 1125266252156850182658904441386709967 := isPrime_of_factor 1 h3 (by decide +kernel)
  have h5 : IsPrime 15778400344354997994418419698270088123916926905054652752758194827714659 :=
    isPrime_of_factor 1 h4 (by decide +kernel)
  exact isPrime_of_factor 1 h5 (by decide +kernel)

/-! ## The reference -/
namespace Ref

/-- The base field modulus of EIP-2537. -/
def q : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
instance : NeZero q := ⟨by decide⟩
section
variable {K : Type} [OfNat K 0] [Add K] [Sub K] [Mul K] [DecidableEq K]

/-- The quotient `a / b`: an element `c` with `c * b = a`. -/
noncomputable def div (a b : K) : K := @Classical.epsilon K ⟨0⟩ fun c => c * b = a

/-- Points of `y ^ 2 = x ^ 3 + b`; `none` is the point at infinity. -/
abbrev Point (K : Type) := Option (K × K)
def On (b : K) : Point K → Prop
  | none => True
  | some (x, y) => y * y = x * x * x + b

/-- Chord-and-tangent addition. -/
noncomputable def add : Point K → Point K → Point K
  | none, Q => Q
  | P, none => P
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ = x₂ ∧ y₁ + y₂ = 0 then none else
      let s := if x₁ = x₂ then div (x₁ * x₁ + x₁ * x₁ + x₁ * x₁) (y₁ + y₁) else div (y₂ - y₁) (x₂ - x₁)
      let x₃ := s * s - x₁ - x₂
      some (x₃, s * (x₁ - x₃) - y₁)

/-- Two coordinates; `(0, 0)` encodes infinity, any other pair must be on the curve. -/
def point (b x y : K) : Option (Point K) :=
  if x = 0 ∧ y = 0 then some none else if y * y = x * x * x + b then some (some (x, y)) else none
end
/-- The big-endian value of a byte string. -/
def num (e : Bytes) : Nat := e.foldl (fun n b => 256 * n + b.toNat) 0

/-- The big-endian encoding on `k` bytes. -/
def enc : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => enc k (n / 256) ++ [UInt8.ofNat n]

/-- A field element: a big-endian integer below the modulus. -/
def fp (e : Bytes) : Option (Fin q) := if h : num e < q then some ⟨num e, h⟩ else none
def g1 (e : Bytes) : Option (Point (Fin q)) := do point 4 (← fp (e.take 64)) (← fp (e.drop 64))
def encG1 : Point (Fin q) → Bytes
  | none => List.replicate 128 0
  | some (x, y) => enc 64 x.val ++ enc 64 y.val
/-- `BLS12_G1ADD`: two 128-byte points. -/
noncomputable def g1Add (d : Bytes) : Option Bytes :=
  if d.length = 256 then do some (encG1 (add (← g1 (d.take 128)) (← g1 (d.drop 128)))) else none
end Ref
open Ref Lean.Grind

/-! ## The base field -/
theorem fq_inv {a : Fin q} (ha : a ≠ 0) : a * (show Fin q from inv (α := Fp) a) = 1 := by
  have h0 : ¬ p ∣ a.val := fun h => ha (Fin.ext (Nat.eq_zero_of_dvd_of_lt h a.isLt))
  apply Fin.ext
  show a.val * (powMod a.val (p - 2) p % p) % p = 1 % p
  rw [powMod_eq, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm, ← Nat.pow_succ,
    show (p - 2).succ = p - 1 by decide +kernel, isPrime_p.fermat h0]
  decide +kernel

/-- A commutative ring whose nonzero elements have inverses, as the field `grind` reasons in. -/
@[reducible] noncomputable def fieldOf {K : Type} [CommRing K] [DecidableEq K] (h01 : (0 : K) ≠ 1)
    (h : ∀ a : K, a ≠ 0 → ∃ c, a * c = 1) : Field K :=
  let i (a : K) : K := if ha : a = 0 then 0 else (h a ha).choose
  have hi {a : K} (ha : a ≠ 0) : a * i a = 1 := by simpa only [i, dif_neg ha] using (h a ha).choose_spec
  have hu {a b : K} (e : a * b = 1) : b = i a := by have := hi (a := a) (by grind); grind
  have hii (a : K) : a = i (i a) := if ha : a = 0 then by simp [i, ha] else
    hu (by have := hi ha; grind)
  { inv := i, div := fun a b => a * i b
    zpow := ⟨fun a => fun | .ofNat n => a ^ n | .negSucc n => i (a ^ (n + 1))⟩
    div_eq_mul_inv := fun _ _ => rfl, zero_ne_one := h01, inv_zero := by simp [i]
    mul_inv_cancel := hi, zpow_zero := Semiring.pow_zero, zpow_succ := Semiring.pow_succ
    zpow_neg := fun a => fun
      | .ofNat 0 => by show a ^ (0 : Nat) = i (a ^ (0 : Nat)); rw [Semiring.pow_zero]; exact hu (by grind)
      | .ofNat (_ + 1) => rfl
      | .negSucc _ => hii _ }

noncomputable instance fieldFq : Field (Fin q) := fieldOf (by decide +kernel) fun _ h => ⟨_, fq_inv h⟩

/-- How an implementation field sits in a reference field. -/
structure Agrees {α K : Type} [FieldOps α] [Field K] (φ : α → K) : Prop where
  inj : ∀ {a b}, φ a = φ b → a = b
  beq : ∀ a b : α, (a == b) = true ↔ φ a = φ b
  add : ∀ a b, φ (a + b) = φ a + φ b
  sub : ∀ a b, φ (a - b) = φ a - φ b
  mul : ∀ a b, φ (a * b) = φ a * φ b
  neg : ∀ a, φ (-a) = -φ a
  zero : φ zero = 0
  two : φ (ofNat 2) = 2
  three : φ (ofNat 3) = 3
  two_ne : (2 : K) ≠ 0
  inv : ∀ b, φ b ≠ 0 → φ b * φ (inv b) = 1

def toFq (x : Fp) : Fin q := x
theorem toFq_agrees : Agrees toFq :=
  ⟨id, fun _ _ => beq_iff_eq, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl,
    rfl, by decide +kernel, fun _ => fq_inv⟩

/-! ## Curve points -/
def toRef {α K : Type} (φ : α → K) : Pt α → Point K
  | .inf => none
  | .aff x y => some (φ x, φ y)

section
variable {K : Type} [Field K]
theorem div_eq (a : K) {b : K} (hb : b ≠ 0) : Ref.div a b = a / b := by
  have h : Ref.div a b * b = a := @Classical.epsilon_spec K (fun c => c * b = a) ⟨a / b, by grind⟩
  grind

variable [DecidableEq K]
theorem Ref.add_on {b : K} (h2 : (2 : K) ≠ 0) {P Q : Point K} (hP : On b P) (hQ : On b Q) :
    On b (Ref.add P Q) := by
  match P, Q with
  | none, none | none, some _ => exact hQ
  | some _, none => exact hP
  | some (x, y), some (z, w) =>
    by_cases h : x = z ∧ y + w = 0
    · simp only [Ref.add, if_pos h, On]
    by_cases hx : x = z
    · simp only [Ref.add, if_neg h, if_pos hx, On] at *
      rw [div_eq _ (by grind)]; grind
    · simp only [Ref.add, if_neg h, if_neg hx, On] at *
      rw [div_eq _ (by grind)]; obtain ⟨s, hs⟩ : ∃ s, (w - y) / (z - x) = s := ⟨_, rfl⟩
      have : s * (z - x) = w - y := by clear hP hQ h; grind
      rw [hs]; clear hs; grind

theorem Ref.add_comm {b : K} {P Q : Point K} (hP : On b P) (hQ : On b Q) :
    Ref.add P Q = Ref.add Q P := by
  match P, Q with
  | none, none | none, some _ | some _, none => rfl
  | some (x, y), some (z, w) =>
    simp only [Ref.add, On] at *
    by_cases hx : x = z
    · grind
    · rw [div_eq _ (b := z - x) (by grind), div_eq _ (b := x - z) (by grind)]; grind

variable {α : Type} [FieldOps α] {φ : α → K} (hφ : Agrees φ) {C : Curve α} (ha : φ C.a = 0)
include hφ ha

omit [DecidableEq K] in
theorem onCurve_iff (P : Pt α) : C.onCurve P = true ↔ On (φ C.b) (toRef φ P) := by
  cases P with
  | inf => simp [Curve.onCurve, On, toRef]
  | aff x y => simp only [Curve.onCurve, hφ.beq, hφ.add, hφ.mul, ha, On, toRef]; grind

/-- On curve points the implementation's addition is the reference's. -/
theorem add_eq_ref {P Q : Pt α} (hP : C.onCurve P = true) (hQ : C.onCurve Q = true) :
    toRef φ (C.add P Q) = Ref.add (toRef φ P) (toRef φ Q) := by
  have h2 := hφ.two_ne
  rw [onCurve_iff hφ ha] at hP hQ
  match P, Q with
  | .inf, .inf | .inf, .aff _ _ | .aff _ _, .inf => rfl
  | .aff x y, .aff z w =>
    simp only [toRef, Ref.add, On, Curve.add, Curve.double, hφ.beq, hφ.zero] at *
    by_cases hx : φ x = φ z
    · by_cases hy : φ y = φ w
      · by_cases h0 : φ y = 0
        · have : φ z = φ z ∧ φ w + φ w = 0 := by grind
          simp only [hx, hy, this, if_true] at *; simp [h0]
        · have i := hφ.inv (ofNat 2 * y) (by rw [hφ.mul, hφ.two]; grind); rw [hφ.mul, hφ.two] at i
          rw [div_eq _ (b := φ y + φ y) (by grind)]
          have e : (φ x * φ x + φ x * φ x + φ x * φ x) / (φ y + φ y) =
              (3 * φ x * φ x + 0) * φ (inv (ofNat 2 * y)) := by grind
          have : ¬(φ x = φ z ∧ φ y + φ w = 0) := by grind
          rw [e, if_neg this]; rw [hy] at h0
          simp only [hx, hy, h0, if_true, if_false, hφ.sub, hφ.mul, hφ.add, hφ.three, ha]
      · have : φ y + φ w = 0 := by grind
        simp [hx, hy, this]
    · have i := hφ.inv (z - x) (by rw [hφ.sub]; grind); rw [hφ.sub] at i
      rw [div_eq _ (b := φ z - φ x) (by grind)]
      simp only [hx, if_false, false_and, hφ.sub, hφ.mul]; grind
end

/-! ## Byte codec -/
theorem ofBE_num (e : Bytes) : ofBE (e.map UInt8.toNat) = num e := List.foldl_map ..

theorem toBE_enc (k n : Nat) : toBE k n = Ref.enc k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Ref.enc, ← ih]
    simp only [toBE, Hashes.beBytes, List.range_succ_eq_map, List.reverse_cons, List.map_append,
      List.map_reverse, List.map_map, List.map_cons, List.map_nil]
    congr 1
    · congr 1; apply List.map_congr_left; intro i _
      simp only [Function.comp, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      rw [show 2 ^ (8 * i.succ) = 256 * 2 ^ (8 * i) by rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]]
    · simp only [Nat.mul_zero, Nat.shiftRight_zero]
      exact congrArg (fun b => [b]) (UInt8.toNat_inj.1 (by simp [Nat.toUInt8]))

theorem decodeFp_eq_ref (e : Bytes) : (decodeFp (e.map UInt8.toNat)).map toFq = fp e := by
  simp only [decodeFp, ofBE_num, fp, show q = p from rfl]; split <;> rfl

theorem point_eq_ref {α K : Type} [FieldOps α] [Field K] [DecidableEq K] {φ : α → K}
    (hφ : Agrees φ) {C : Curve α} (ha : φ C.a = 0) (x y : α) (R : Pt α)
    (h0 : φ x = 0 ∧ φ y = 0 → R = .inf) (h1 : ¬(φ x = 0 ∧ φ y = 0) → R = .aff x y) :
    ((if h : C.onCurve R = true then some ⟨R, h⟩ else none :
      Option { P : Pt α // C.onCurve P = true }).map fun P => toRef φ P.1) =
      point (φ C.b) (φ x) (φ y) := by
  unfold point
  by_cases h : φ x = 0 ∧ φ y = 0
  · obtain rfl := h0 h; rw [if_pos h]; rfl
  · obtain rfl := h1 h
    simp only [if_neg h, onCurve_iff hφ ha, On, toRef]
    split <;> rfl

theorem decodeG1_eq_ref {e : Bytes} (he : e.length = 128) :
    (decodeG1 (e.map UInt8.toNat)).map (toRef toFq ·.1) = g1 e := by
  rw [decodeG1, g1, ← decodeFp_eq_ref, ← decodeFp_eq_ref, List.map_take, List.map_drop,
    List.take_of_length_le (l := List.drop _ _) (by simp [he])]
  cases decodeFp ((e.map UInt8.toNat).take 64) <;>
    cases decodeFp ((e.map UInt8.toNat).drop 64) <;> try rfl
  next x y =>
    exact point_eq_ref toFq_agrees (C := curve1) rfl x y _ (fun h => if_pos (by simp_all [toFq]))
      (fun h => if_neg fun h' => h ⟨Fin.ext h'.1, Fin.ext h'.2⟩)

theorem encodeG1_eq_ref (P : Pt Fp) : encodeG1 P = encG1 (toRef toFq P) := by
  cases P with
  | inf => decide +kernel
  | aff x y => simp only [encodeG1, encodeFp, toBE_enc]; rfl

/-! ## Correctness -/
/-- `BLS12_G1ADD` is the reference on every input. -/
theorem g1Add_eq_ref (d : Bytes) : Bls12381.g1Add d = Ref.g1Add d := by
  unfold Bls12381.g1Add Ref.g1Add
  by_cases h : d.length = 256
  · rw [if_pos h, ← decodeG1_eq_ref (by simp [h]), ← decodeG1_eq_ref (by simp [h])]
    simp only [h, List.map_take, List.map_drop]
    cases decodeG1 ((d.map UInt8.toNat).take 128) <;>
      cases decodeG1 ((d.map UInt8.toNat).drop 128) <;> try rfl
    next P Q =>
      exact congrArg some ((encodeG1_eq_ref _).trans
        (congrArg encG1 (add_eq_ref toFq_agrees (C := curve1) rfl P.2 Q.2)))
  · rw [if_neg h, if_pos h]; rfl

/-! ## Laws -/
section
variable {α K : Type} [FieldOps α] [Field K] [DecidableEq K] {φ : α → K} (hφ : Agrees φ)
  {C : Curve α} (ha : φ C.a = 0) {P Q : Pt α}

omit [DecidableEq K] in
theorem Agrees.toRef_inj (hφ : Agrees φ) (h : toRef φ P = toRef φ Q) : P = Q := by
  cases P <;> cases Q <;> simp_all [toRef]
  exact ⟨hφ.inj h.1, hφ.inj h.2⟩

include hφ ha

/-- Curve points are closed under addition. -/
theorem add_onCurve (hP : C.onCurve P = true) (hQ : C.onCurve Q = true) :
    C.onCurve (C.add P Q) = true := by
  rw [onCurve_iff hφ ha, add_eq_ref hφ ha hP hQ]
  exact Ref.add_on hφ.two_ne ((onCurve_iff hφ ha P).1 hP) ((onCurve_iff hφ ha Q).1 hQ)

/-- Addition is commutative on curve points. -/
theorem add_comm (hP : C.onCurve P = true) (hQ : C.onCurve Q = true) : C.add P Q = C.add Q P :=
  hφ.toRef_inj <| by
    rw [add_eq_ref hφ ha hP hQ, add_eq_ref hφ ha hQ hP]
    exact Ref.add_comm ((onCurve_iff hφ ha P).1 hP) ((onCurve_iff hφ ha Q).1 hQ)

/-- The negative of a curve point is on the curve and is its inverse. -/
theorem add_neg (hP : C.onCurve P = true) :
    C.onCurve (Curve.neg P) = true ∧ C.add P (Curve.neg P) = .inf := by
  have hn : C.onCurve (Curve.neg P) = true := by
    rw [onCurve_iff hφ ha] at *; cases P <;> simp only [Curve.neg, toRef, On, hφ.neg] at *; grind
  refine ⟨hn, hφ.toRef_inj ?_⟩
  rw [add_eq_ref hφ ha hP hn]
  cases P <;> simp only [Curve.neg, toRef, Ref.add, hφ.neg]; rw [if_pos (by grind)]
end

theorem add_inf {α : Type} [FieldOps α] (C : Curve α) (P : Pt α) :
    C.add P .inf = P ∧ C.add .inf P = P := by cases P <;> exact ⟨rfl, rfl⟩

/-- `BLS12_G1ADD` does not depend on the order of its points, failure included. -/
theorem g1Add_comm {a b : Bytes} (ha : a.length = 128) (hb : b.length = 128) :
    Bls12381.g1Add (a ++ b) = Bls12381.g1Add (b ++ a) := by
  simp only [Bls12381.g1Add, List.length_append, ha, hb, List.map_append]
  rw [List.take_left' (by simp [ha]), List.drop_left' (by simp [ha]), List.take_left' (by simp [hb]),
    List.drop_left' (by simp [hb])]
  cases decodeG1 (a.map UInt8.toNat) <;> cases decodeG1 (b.map UInt8.toNat) <;> try rfl
  next P Q => exact congrArg (some ∘ encodeG1) (add_comm toFq_agrees rfl P.2 Q.2)

/-! ## Boundary controls -/
example (P Q : G1) : curve1.onCurve (curve1.add P.1 Q.1) = true := add_onCurve toFq_agrees rfl P.2 Q.2
example (P : G1) : curve1.add P.1 (Curve.neg P.1) = .inf := (add_neg toFq_agrees rfl P.2).2
example (d : Bytes) (h : d.length ≠ 256) : Bls12381.g1Add d = none := (g1Add_eq_none_iff d).2 (.inl h)
/-- Empty, one byte short, one byte long: failure. -/
example : ∀ n ∈ [0, 255, 257], Bls12381.g1Add (List.replicate n 0) = none := by decide +kernel
/-- Infinity plus infinity. -/
example : Bls12381.g1Add (List.replicate 256 0) = some (List.replicate 128 0) := by decide +kernel
/-- The coordinate `q` is not reduced to `0`, and `(1, 1)` is off the curve: failure. -/
example : Bls12381.g1Add (enc 64 q ++ List.replicate 192 0) = none ∧
    Bls12381.g1Add (enc 64 1 ++ enc 64 1 ++ List.replicate 128 0) = none := by decide +kernel
/-- Doubling `(0, 2)`; the result was computed independently with PARI's `elladd`. The point has
order three, so G1 addition performs no subgroup check. -/
example : Bls12381.g1Add (enc 64 0 ++ enc 64 2 ++ enc 64 0 ++ enc 64 2) =
    some (enc 64 0 ++ enc 64 (q - 2)) ∧ curve1.mul 3 (.aff 0 2) = .inf := by decide +kernel
example (d : Bytes) : g1AddGas d = 375 := rfl

/-- info: 'Solidity.PrecompileSpec.Bls12381.g1Add_eq_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms g1Add_eq_ref

end Solidity.PrecompileSpec.Bls12381
