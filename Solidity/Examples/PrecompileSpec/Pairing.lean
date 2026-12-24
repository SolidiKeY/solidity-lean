import Solidity.Precompiles.Osaka

/-!
# The alt_bn128 pairing check against EIP-197

`EIP197.pairing` is written from the text of EIP-197: membership by the curve equation and the order,
and the answer by the sum of products of discrete logarithms.  It shares no definition with
`Precompiles/`.  Proved: the implementation fails exactly when the standard does (`pairing_none_iff`,
every input), and returns the same bytes when every pair has the point at infinity on some side
(`pairing_eq`).  Excluded there: accepted inputs with two finite points in one pair, where equality is
the bilinearity and non-degeneracy of the pairing.  Also proved: `e(P, Q) * e(-P, Q) = 1`
(`check_inverse`, `pairing_inverse`), and an identity pair can be dropped anywhere (`check_identity`).

The standard calls the order test on `G₁` redundant; the implementation makes it, and so does
`EIP197.element`.  `EIP197.mulAdd` is the binary method; that it is repeated addition is not proved.
-/

namespace Solidity.PrecompileSpecPairing
namespace EIP197

/-- The field size and the group order. -/
def p : Nat := 21888242871839275222246405745257275088696311157297823662689037894645226208583
def q : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

instance : NeZero p := ⟨by decide⟩

/-- `F_p² = F_p[i] / (i² + 1)`; `⟨a, b⟩` is `a * i + b`. -/
@[ext] structure F2 where
  a : Fin p
  b : Fin p
  deriving DecidableEq
instance : Zero F2 := ⟨⟨0, 0⟩⟩
instance : Add F2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub F2 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul F2 := ⟨fun x y => ⟨x.b * y.a + x.a * y.b, x.b * y.b - x.a * y.a⟩⟩

/-- `1/x = x^(p-2)`, and `1/(a i + b) = (b - a i)/(b² + a²)`. -/
def inv (x : Fin p) : Fin p := Fin.ofNat p (x.val ^ (p - 2))
def inv2 (x : F2) : F2 := let n := inv (x.b * x.b + x.a * x.a); ⟨-(x.a * n), x.b * n⟩

/-- A group of the standard: the curve `Y² = X³ + b` over a field, and a generator. -/
structure Group (F : Type) where
  inv : F → F
  b : F
  gen : F × F
def G1 : Group (Fin p) := ⟨inv, 3, (1, 2)⟩
def G2 : Group F2 := ⟨inv2, ⟨0, 3⟩ * inv2 ⟨1, 9⟩,
  (⟨11559732032986387107991004021392285783925812861821192530917403151452391805634,
    10857046999023057135944570762232829481370756359578518086990519993285655852781⟩,
   ⟨4082367875863433681332203403145435568316851327593401208105741076214120093531,
    8495653923123431417604973247489272438418190587263600148770280649306958101930⟩)⟩

section
variable {F : Type} [Zero F] [Add F] [Sub F] [Mul F] [DecidableEq F] (G : Group F)

/-- The chord and tangent law; `none` is the point at infinity. -/
def add : Option (F × F) → Option (F × F) → Option (F × F)
  | none, B => B
  | A, none => A
  | some (x₁, y₁), some (x₂, y₂) =>
    let through (s : F) := let x₃ := s * s - x₁ - x₂; some (x₃, s * (x₁ - x₃) - y₁)
    if x₁ ≠ x₂ then through ((y₂ - y₁) * G.inv (x₂ - x₁))
    else if y₁ = y₂ ∧ y₁ ≠ 0 then through ((x₁ * x₁ + x₁ * x₁ + x₁ * x₁) * G.inv (y₁ + y₁))
    else none

/-- `C + n * A`, by the binary digits of `n`. -/
def mulAdd (n : Nat) (A C : Option (F × F)) : Option (F × F) :=
  if n = 0 then C else mulAdd (n / 2) (add G A A) (if n % 2 = 1 then add G C A else C)
decreasing_by omega

/-- `(0, 0)` encodes infinity; any other pair must lie on the curve; the order must divide `q`. -/
def element (x y : F) : Option (Option (F × F)) :=
  if x = 0 ∧ y = 0 then some none
  else if y * y = x * x * x + G.b ∧ mulAdd G q (some (x, y)) none = none then some (some (x, y))
  else none

/-- "The smallest non-negative integer `n` such that `n * P = x`." -/
noncomputable def log (x : Option (F × F)) : Nat :=
  Classical.epsilon fun n => mulAdd G n (some G.gen) none = x ∧
    ∀ m < n, mulAdd G m (some G.gen) none ≠ x
end

/-- The `i`-th 32-byte big-endian number, which must be below `p`. -/
def number (d : List UInt8) (i : Nat) : Option (Fin p) :=
  let n := ((d.drop (32 * i)).take 32).foldl (fun n b => 256 * n + b.toNat) 0
  if h : n < p then some ⟨n, h⟩ else none

/-- The `i`-th pair: six numbers `x, y, (x', x''), (y', y'')`. -/
def pair (d : List UInt8) (i : Nat) : Option (Option (Fin p × Fin p) × Option (F2 × F2)) := do
  let A ← element G1 (← number d (6 * i)) (← number d (6 * i + 1))
  let B ← element G2 ⟨← number d (6 * i + 2), ← number d (6 * i + 3)⟩
    ⟨← number d (6 * i + 4), ← number d (6 * i + 5)⟩
  return (A, B)

def input (d : List UInt8) : Option (List (Option (Fin p × Fin p) × Option (F2 × F2))) :=
  if d.length % 192 = 0 then (List.range (d.length / 192)).mapM (pair d) else none

/-- The precompile of EIP-197; `none` is failure. -/
noncomputable def pairing (d : List UInt8) : Option (List UInt8) :=
  (input d).map fun l =>
    let sum := (l.map fun (A, B) => log G1 A * log G2 B).sum
    List.replicate 31 0 ++ [if sum % q = 0 then 1 else 0]

end EIP197

section Agreement
open Precompiles
open EIP197 (F2 Group G1 G2)

theorem lt_bitLength (n : Nat) : n < 2 ^ bitLength n := by
  unfold bitLength; split; · omega
  exact Nat.lt_log2_self

/-- A field of the implementation read as one of the reference. -/
structure Reads {α F : Type} [FieldOps α] [Zero F] [Add F] [Sub F] [Mul F]
    (C : Curve α) (G : Group F) (e : α → F) : Prop where
  iff : ∀ a b : α, (a == b) = true ↔ e a = e b
  sub : ∀ a b, e (a - b) = e a - e b
  mul : ∀ a b, e (a * b) = e a * e b
  inv : ∀ a, e (FieldOps.inv a) = G.inv (e a)
  zero : e FieldOps.zero = 0
  two : ∀ a, e (FieldOps.ofNat 2) * a = a + a
  tan : ∀ a, e (FieldOps.ofNat 3 * a * a + C.a) = e a * e a + e a * e a + e a * e a
  rhs : ∀ a, e (a * a * a + C.a * a + C.b) = e a * e a * e a + G.b

def point {α F : Type} (e : α → F) : Pt α → Option (F × F)
  | .inf => none
  | .aff x y => some (e x, e y)

section
variable {α F : Type} [FieldOps α] [Zero F] [Add F] [Sub F] [Mul F] [DecidableEq F]
  {C : Curve α} {G : Group F} {e : α → F} (H : Reads C G e)
include H

theorem Reads.double : ∀ A : Pt α, point e (C.double A) = EIP197.add G (point e A) (point e A)
  | .inf => rfl
  | .aff x y => by
    simp only [Curve.double, H.iff, H.zero, point, EIP197.add, ne_eq, not_true, if_false, true_and]
    by_cases h : e y = 0
    · simp only [h, if_true, not_true_eq_false, if_false]
    · simp only [h, if_false, not_false_eq_true, if_true, H.sub, H.mul, H.inv, H.two, H.tan]

theorem Reads.add : ∀ A B : Pt α, point e (C.add A B) = EIP197.add G (point e A) (point e B)
  | .inf, .inf | .inf, .aff _ _ | .aff _ _, .inf => rfl
  | .aff x₁ y₁, .aff x₂ y₂ => by
    simp only [Curve.add, H.iff]
    by_cases hx : e x₁ = e x₂
    · by_cases hy : e y₁ = e y₂
      · rw [if_pos hx, if_pos hy, H.double, point, point, hx, hy]
      · simp only [hx, hy, if_true, if_false, point, EIP197.add, ne_eq, not_true_eq_false, false_and]
    · simp only [hx, if_false, point, EIP197.add, ne_eq, not_false_eq_true, if_true, H.sub, H.mul,
        H.inv]

theorem Reads.mulAdd (k : Nat) (A : Pt α) :
    point e (C.mul k A) = EIP197.mulAdd G k (point e A) none := by
  have go (n : Nat) : ∀ k A B, k < 2 ^ n →
      point e (Curve.mul.go C n k A B) = EIP197.mulAdd G k (point e A) (point e B) := by
    induction n with
    | zero => intro k A B h; obtain rfl : k = 0 := by omega
              rw [EIP197.mulAdd, if_pos rfl]; rfl
    | succ n ih =>
      intro k A B h
      rw [Curve.mul.go, EIP197.mulAdd]
      split; · rfl
      rw [ih _ _ _ (by omega), H.double]; split <;> simp only [H.add]
  exact go _ k A .inf (lt_bitLength k)

omit H in
theorem mulAdd_none (G : Group F) (n : Nat) : EIP197.mulAdd G n none none = none := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [EIP197.mulAdd]
    have : (if n % 2 = 1 then EIP197.add G none none else none) = none := by split <;> rfl
    split; · rfl
    rw [this]; exact ih _ (by omega)

open Classical in
theorem Reads.element (x y : α) (z : Prop) [Decidable z] (hz : z ↔ e x = 0 ∧ e y = 0) :
    let A : Pt α := if z then .inf else .aff x y
    EIP197.element G (e x) (e y) =
      if C.onCurve A = true ∧ C.mul EIP197.q A = .inf then some (point e A) else none := by
  intro A
  have none_iff (B : Pt α) : B = .inf ↔ point e B = none := by cases B <;> simp [point]
  rw [EIP197.element]
  by_cases h : z
  · have : A = .inf := if_pos h
    have inf : C.mul EIP197.q .inf = .inf := (none_iff _).2 (by rw [H.mulAdd]; exact mulAdd_none G _)
    rw [if_pos (hz.1 h), this, if_pos ⟨rfl, inf⟩]; rfl
  · have : A = .aff x y := if_neg h
    rw [if_neg (fun c => h (hz.2 c)), this]
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    rw [none_iff, H.mulAdd, Curve.onCurve, H.iff, H.mul, H.rhs, point]
end

def e1 (x : Bn254.Fp) : Fin EIP197.p := ⟨x.val, x.isLt⟩
def e2 (x : Fp2 Bn254.p) : F2 := ⟨e1 x.im, e1 x.re⟩

theorem powMod_eq (b e m : Nat) : powMod b e m = b ^ e % m := by
  have go (n : Nat) : ∀ b e r, e < 2 ^ n → powMod.go m n b e (r % m) = r * b ^ e % m := by
    induction n with
    | zero => intro b e r h; obtain rfl : e = 0 := by omega
              rw [Nat.pow_zero, Nat.mul_one]; rfl
    | succ n ih =>
      intro b e r h
      rw [powMod.go]
      split; · subst e; rw [Nat.pow_zero, Nat.mul_one]
      · have half : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
          rw [← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
        split
        · rw [Nat.mod_mul_mod, ih _ _ _ (by omega), Nat.mul_mod, half, ← Nat.mul_mod, Nat.mul_assoc,
            ← Nat.pow_add_one', show 2 * (e / 2) + 1 = e by omega]
        · rw [ih _ _ _ (by omega), Nat.mul_mod, half, ← Nat.mul_mod, show 2 * (e / 2) = e by omega]
  rw [powMod, go _ _ _ _ (lt_bitLength e), Nat.one_mul, ← Nat.pow_mod]

theorem e1_inv (x : Bn254.Fp) : e1 (FieldOps.inv x) = EIP197.inv (e1 x) :=
  Fin.ext ((congrArg (· % EIP197.p) (powMod_eq x.val (Bn254.p - 2) Bn254.p)).trans (Nat.mod_mod _ _))

theorem fin_num {n : Nat} [NeZero n] (a b : Fin n) :
    (FieldOps.ofNat 2 : Fin n) * a = a + a ∧
    (FieldOps.ofNat 3 : Fin n) * a * a + 0 = a * a + a * a + a * a ∧
    a * a * a + 0 * a + b = a * a * a + b := by
  show (2 : Fin n) * a = _ ∧ (3 : Fin n) * a * a + 0 = _ ∧ _
  grind

theorem fp2_num {n : Nat} [NeZero n] (a b : Fp2 n) :
    (FieldOps.ofNat 2 : Fp2 n) * a = a + a ∧
    (FieldOps.ofNat 3 : Fp2 n) * a * a + FieldOps.zero = a * a + a * a + a * a ∧
    a * a * a + FieldOps.zero * a + b = a * a * a + b := by
  obtain ⟨x, y⟩ := a; obtain ⟨z, w⟩ := b
  have ha (a b c d : Fin n) : Fp2.mk a b + ⟨c, d⟩ = ⟨a + c, b + d⟩ := rfl
  have hm (a b c d : Fin n) : Fp2.mk a b * ⟨c, d⟩ = ⟨a * c - b * d, a * d + b * c⟩ := rfl
  show Fp2.mk 2 0 * _ = _ ∧ Fp2.mk 3 0 * _ * _ + Fp2.mk 0 0 = _ ∧ _ + Fp2.mk 0 0 * _ + _ = _
  simp only [ha, hm, Fp2.mk.injEq]
  grind

theorem reads1 : Reads Bn254.curve G1 e1 where
  iff _ _ := beq_iff_eq.trans ⟨congrArg _, fun h => Fin.ext (Fin.ext_iff.1 h)⟩
  sub _ _ := rfl
  mul _ _ := rfl
  inv := e1_inv
  zero := rfl
  two a := congrArg e1 (fin_num (n := Bn254.p) a 0).1
  tan a := congrArg e1 (fin_num a 0).2.1
  rhs a := congrArg e1 (fin_num a 3).2.2

theorem e2_inv (x : Fp2 Bn254.p) : e2 (FieldOps.inv x) = EIP197.inv2 (e2 x) := by
  have h := e1_inv (x.re * x.re + x.im * x.im)
  show F2.mk (-(e1 x.im * e1 (FieldOps.inv _))) (e1 x.re * e1 (FieldOps.inv _)) = _
  rw [h]; rfl

theorem e2_hom (a b : Fp2 Bn254.p) : e2 (a + b) = e2 a + e2 b ∧ e2 (a * b) = e2 a * e2 b := ⟨rfl, rfl⟩
theorem e2_twist : e2 Bn254.twist.b = G2.b := by
  have h : e2 (FieldOps.ofNat 3) = ⟨0, 3⟩ ∧ e2 Bn254.ξ = ⟨1, 9⟩ := by decide +kernel
  rw [Bn254.twist, e2_hom _ _ |>.2, e2_inv, h.1, h.2, G2]

theorem reads2 : Reads Bn254.twist G2 e2 where
  iff := fun ⟨_, _⟩ ⟨_, _⟩ => beq_iff_eq.trans (by simp [e2, e1, Fin.ext_iff, and_comm])
  sub _ _ := rfl
  mul _ _ := rfl
  inv := e2_inv
  zero := rfl
  two a := congrArg e2 (fp2_num (n := Bn254.p) ⟨e1 a.b, e1 a.a⟩ FieldOps.zero).1
  tan a := congrArg e2 (fp2_num a FieldOps.zero).2.1
  rhs a := by
    refine (congrArg e2 (fp2_num a Bn254.twist.b).2.2).trans ?_
    rw [(e2_hom _ _).1, e2_twist, (e2_hom _ _).2, (e2_hom _ _).2]

theorem number_eq (d : List UInt8) (i : Nat) (b : List Nat)
    (h : b = ((d.drop (32 * i)).take 32).map UInt8.toNat) :
    EIP197.number d i = (Bn254.coord (ofBE b)).map e1 := by
  have : ofBE b = ((d.drop (32 * i)).take 32).foldl (fun n b => 256 * n + b.toNat) 0 := by
    rw [h, ofBE, Hashes.ofBytes, List.foldl_map]
  simp only [EIP197.number, Bn254.coord, this]
  split
  · next hp => rw [dif_pos (show _ < Bn254.p from hp)]; rfl
  · next hp => rw [dif_neg (show ¬ _ < Bn254.p from hp)]; rfl

def points (P : Bn254.G1 × Bn254.G2) : Option (Fin EIP197.p × Fin EIP197.p) × Option (F2 × F2) :=
  (point e1 P.1.1, point e2 P.2.1)

theorem pair_eq (d : List UInt8) (i : Nat) :
    EIP197.pair d i =
      (Bn254.decodePair (((d.map UInt8.toNat).drop (192 * i)).take 192)).map points := by
  simp only [EIP197.pair, Bn254.decodePair, Bn254.decodeG1, Bn254.decodeG2]
  rw [number_eq d (6 * i) _ rfl, number_eq d (6 * i + 1) _ rfl, number_eq d (6 * i + 2) _ rfl,
    number_eq d (6 * i + 3) _ rfl, number_eq d (6 * i + 4) _ rfl, number_eq d (6 * i + 5) _ rfl]
  simp only [← List.map_drop, ← List.map_take, List.drop_take, List.take_take, List.drop_drop]
  simp only [show 32 * (6 * i) = 192 * i by omega, show 32 * (6 * i + 1) = 192 * i + 32 by omega,
    show 32 * (6 * i + 2) = 192 * i + 64 by omega, show 32 * (6 * i + 3) = 192 * i + 96 by omega,
    show 32 * (6 * i + 4) = 192 * i + 128 by omega, show 32 * (6 * i + 5) = 192 * i + 160 by omega]
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.reduceSub, Nat.min_def, Nat.reduceLeDiff, if_true,
    if_false, Nat.add_zero]
  generalize Bn254.coord _ = c0; generalize Bn254.coord _ = c1; generalize Bn254.coord _ = c2
  generalize Bn254.coord _ = c3; generalize Bn254.coord _ = c4; generalize Bn254.coord _ = c5
  rcases c0 with _ | x; · rfl
  rcases c1 with _ | y; · rfl
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
  have h1 := reads1.element x y (x.val = 0 ∧ y.val = 0)
    ⟨fun h => ⟨Fin.ext h.1, Fin.ext h.2⟩, fun h => ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩⟩
  simp only [show EIP197.q = Bn254.r from rfl] at h1; rw [h1]; clear h1
  generalize (if x.val = 0 ∧ y.val = 0 then Pt.inf else Pt.aff x y) = A
  by_cases hA : Bn254.curve.onCurve A = true ∧ Bn254.curve.mul Bn254.r A = .inf
  · rw [if_pos hA, dif_pos hA.1]
    simp only [Option.bind_some, hA.2, ne_eq, not_true_eq_false, if_false, Option.pure_def]
    rcases c2 with _ | a; · rfl
    rcases c3 with _ | b; · rfl
    rcases c4 with _ | c; · rfl
    rcases c5 with _ | d; · rfl
    simp only [Option.map_some, Option.bind_some]
    have h2 := reads2.element ⟨b, a⟩ ⟨d, c⟩ (a.val = 0 ∧ b.val = 0 ∧ c.val = 0 ∧ d.val = 0)
      ⟨fun h => ⟨F2.ext (Fin.ext h.1) (Fin.ext h.2.1), F2.ext (Fin.ext h.2.2.1) (Fin.ext h.2.2.2)⟩,
        fun h => ⟨congrArg (·.a.val) h.1, congrArg (·.b.val) h.1, congrArg (·.a.val) h.2,
          congrArg (·.b.val) h.2⟩⟩
    simp only [e2, show EIP197.q = Bn254.r from rfl] at h2; rw [h2]; clear h2
    generalize (if a.val = 0 ∧ b.val = 0 ∧ c.val = 0 ∧ d.val = 0 then Pt.inf
      else Pt.aff (⟨b, a⟩ : Fp2 Bn254.p) ⟨d, c⟩) = B
    by_cases hB : Bn254.twist.onCurve B = true ∧ Bn254.twist.mul Bn254.r B = .inf
    · rw [if_pos hB, dif_pos hB]; rfl
    · rw [if_neg hB, dif_neg hB]; rfl
  · rw [if_neg hA]
    by_cases hc : Bn254.curve.onCurve A = true
    · rw [dif_pos hc]
      simp only [Option.bind_some, if_pos (show Bn254.curve.mul Bn254.r A ≠ .inf from (hA ⟨hc, ·⟩))]
      rfl
    · rw [dif_neg hc]; rfl

theorem chunks_eq {α : Type} (n : Nat) (hn : 0 < n) (k : Nat) (l : List α) (h : l.length = n * k) :
    chunks n l = (List.range k).map fun i => (l.drop (n * i)).take n := by
  have go (f : Nat) : ∀ k (l : List α), l.length = n * k → l.length ≤ f →
      chunks.go n f l = (List.range k).map fun i => (l.drop (n * i)).take n := by
    induction f with
    | zero =>
      intro k l h hf
      rcases Nat.mul_eq_zero.1 (h.symm.trans (Nat.le_zero.1 hf)) with e | e; · omega
      rw [e]; rfl
    | succ f ih =>
      intro k l h hf
      rw [chunks.go]
      cases k with
      | zero => rw [List.eq_nil_of_length_eq_zero h]; rfl
      | succ k =>
        rw [Nat.mul_succ] at h
        have : l.isEmpty = false := by cases l <;> simp_all; omega
        have hl : (l.drop n).length = n * k := by rw [List.length_drop]; omega
        rw [this, List.range_succ_eq_map, ih k _ hl (by omega), List.map_cons, List.map_map]
        simp only [List.drop_drop, Function.comp_def, Nat.succ_eq_add_one, Nat.mul_succ, Nat.add_comm]
        rfl
  exact go _ k l h (Nat.le_refl _)

theorem mapM_map {α β γ : Type} (f : α → Option β) (g : β → γ) (l : List α) :
    l.mapM (fun a => (f a).map g) = (l.mapM f).map (List.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons, ih]; cases f a <;> cases l.mapM f <;> rfl

/-- The pairs of points the implementation reads, or `none` when it rejects the input. -/
def decode (d : List UInt8) : Option (List (Bn254.G1 × Bn254.G2)) :=
  if d.length % 192 = 0 then (chunks 192 (d.map UInt8.toNat)).mapM Bn254.decodePair else none

/-- Both decoders accept the same inputs and read the same points. -/
theorem input_eq (d : List UInt8) : EIP197.input d = (decode d).map (List.map points) := by
  rw [EIP197.input, decode]
  split
  · rw [chunks_eq 192 (by decide) (d.length / 192) _ (by rw [List.length_map]; omega), List.mapM_map,
      ← mapM_map]
    exact congrArg (List.mapM · _) (funext fun i => pair_eq d i)
  · rfl

def plain (l : List (Bn254.G1 × Bn254.G2)) : List (Pt Bn254.Fp × Pt (Fp2 Bn254.p)) :=
  l.map fun pq => (pq.1.1, pq.2.1)

theorem pairing_decode (d : List UInt8) : Bn254.pairing d =
    (decode d).map fun l => word (if Bn254.pairingCurve.check (plain l) then 1 else 0) := by
  rw [Bn254.pairing, decode]
  by_cases h : d.length % 192 = 0
  · rw [if_neg (not_not_intro h), if_pos h]; generalize List.mapM Bn254.decodePair _ = o; cases o <;> rfl
  · rw [if_pos h, if_neg h]; rfl

/-- Pairs with the identity on one side contribute nothing: a list of them passes the check. -/
theorem check_identities (l : List (Pt Bn254.Fp × Pt (Fp2 Bn254.p)))
    (h : ∀ pq ∈ l, pq.1 = .inf ∨ pq.2 = .inf) : Bn254.pairingCurve.check l = true := by
  let mul : Fp12 Bn254.p → Fp12 Bn254.p → Fp12 Bn254.p := Fp12.mul 18 (Bn254.p - 82)
  have one : mul Fp12.one Fp12.one = Fp12.one := by decide +kernel
  have go (n : Nat) : ∀ e, Fp12.pow.go 18 (Bn254.p - 82) n Fp12.one e Fp12.one =
      (Fp12.one : Fp12 Bn254.p) := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro e; rw [Fp12.pow.go, show Fp12.mul 18 _ _ _ = _ from one, ite_self, ih, ite_self]
  have fold : l.foldl (fun acc pq => mul acc (Bn254.pairingCurve.miller pq.2 pq.1)) Fp12.one =
      Fp12.one := by
    induction l with
    | nil => rfl
    | cons pq l ih =>
      have : Bn254.pairingCurve.miller pq.2 pq.1 = Fp12.one := by
        obtain ⟨A, B⟩ := pq
        rcases h _ (List.mem_cons_self ..) with rfl | rfl; · rfl
        cases A <;> rfl
      rw [List.foldl_cons, this, one, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
  exact beq_iff_eq.2 ((congrArg Bn254.pairingCurve.finalExp fold).trans (go _ _))

theorem log_none {F : Type} [Zero F] [Add F] [Sub F] [Mul F] [DecidableEq F]
    (G : EIP197.Group F) : EIP197.log G none = 0 := by
  have h0 : EIP197.mulAdd G 0 (some G.gen) none = none := by rw [EIP197.mulAdd]; rfl
  have := Classical.epsilon_spec (p := fun n => EIP197.mulAdd G n (some G.gen) none = none ∧
    ∀ m < n, EIP197.mulAdd G m (some G.gen) none ≠ none) ⟨0, h0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact Nat.eq_zero_of_not_pos fun h => this.2 0 h h0

/-- On every input, the implementation fails exactly when the standard does. -/
theorem pairing_none_iff (d : List UInt8) : Bn254.pairing d = none ↔ EIP197.pairing d = none := by
  rw [pairing_decode, EIP197.pairing, input_eq]
  simp only [Option.map_eq_none_iff]

/-- Pairs with the identity on one side contribute nothing, at the precompile. -/
theorem pairing_identities (d : List UInt8) (l : List (Bn254.G1 × Bn254.G2)) (hd : decode d = some l)
    (h : ∀ pq ∈ l, pq.1.1 = .inf ∨ pq.2.1 = .inf) : Bn254.pairing d = some (word 1) := by
  rw [pairing_decode, hd, Option.map_some, check_identities _ fun pq hpq => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hpq; exact h x hx]
  rfl

/-- The implementation is the standard's precompile on every input that is rejected, or in which every
pair has the identity on at least one side. -/
theorem pairing_eq (d : List UInt8)
    (h : ∀ l, EIP197.input d = some l → ∀ AB ∈ l, AB.1 = none ∨ AB.2 = none) :
    Bn254.pairing d = EIP197.pairing d := by
  cases hd : decode d with
  | none => rw [pairing_decode, EIP197.pairing, input_eq, hd]; rfl
  | some l =>
    have h := h _ (by rw [input_eq, hd]; rfl)
    have inf {α F : Type} (e : α → F) (A : Pt α) : point e A = none → A = .inf := by
      cases A <;> simp [point]
    rw [pairing_identities d l hd fun pq hpq => (h _ (List.mem_map_of_mem hpq)).imp (inf _ _) (inf _ _),
      EIP197.pairing, input_eq, hd]
    have hs : ((l.map points).map fun (A, B) => EIP197.log G1 A * EIP197.log G2 B).sum = 0 := by
      clear hd
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
        rcases h (points a) (List.mem_cons_self ..) with h | h <;>
          simp only [h, log_none, Nat.zero_mul, Nat.mul_zero]
    simp only [Option.map_some, hs]
    decide +kernel

/-- A length that is not a multiple of 192 fails, in both. -/
theorem pairing_length (d : List UInt8) (h : d.length % 192 ≠ 0) :
    Bn254.pairing d = none ∧ EIP197.pairing d = none := by
  rw [← pairing_none_iff, and_self]; exact (Bn254.pairing_eq_none_iff d).2 (.inl h)

def zeros (n : Nat) : List UInt8 := List.replicate n 0
def be (n : Nat) : List UInt8 := toBE 32 n

/-- Empty input succeeds with 1. -/
example : Bn254.pairing [] = some (word 1) ∧ EIP197.pairing [] = some (word 1) := by
  have h : Bn254.pairing [] = some (word 1) := pairing_identities [] [] rfl fun _ h => nomatch h
  exact ⟨h, (pairing_eq [] fun l hl AB hAB => by cases hl; cases hAB).symm.trans h⟩

/-- One pair of infinities: 192 zero bytes. -/
example : Bn254.pairing (zeros 192) = some (word 1) :=
  pairing_identities _ [(⟨.inf, rfl⟩, ⟨.inf, rfl, by decide +kernel⟩)] (by decide +kernel) (by simp)

/-- Short and overlong inputs. -/
example : Bn254.pairing (zeros 191) = none ∧ Bn254.pairing (zeros 193) = none :=
  ⟨(pairing_length _ (by decide +kernel)).1, (pairing_length _ (by decide +kernel)).1⟩

/-- The coordinate `p` is not read as `0`, and `(1, 3)` is not on the curve. -/
example : Bn254.pairing (be Bn254.p ++ zeros 160) = none ∧
    Bn254.pairing (be 1 ++ be 3 ++ zeros 128) = none := by decide +kernel

/-- A point of the twist outside `G₂`: `x = 1`, and `q` times it is finite.  Computed in the VM
with Python's `py_ecc`.  The `#guard` is compiled evaluation, not a kernel proof. -/
def strayY : Fp2 Bn254.p :=
  ⟨18278151005453108793778860132295291098363647455926340152056652516292830556603,
    5912654199736721486680175016176231956195085055698687135131307249486702594212⟩
example : Bn254.twist.onCurve (.aff ⟨1, 0⟩ strayY) = true := by decide +kernel
#guard Bn254.pairing (zeros 64 ++ be 0 ++ be 1 ++ be strayY.im.val ++ be strayY.re.val) == none

/-- Gas is EIP-1108's `45000 + 34000 k` (EIP-197 itself charged `100000 + 80000 k`), with `k` rounded
down, and above the call stipend. -/
example : Osaka.gas .bnPairing [] = 45000 ∧ Osaka.gas .bnPairing (zeros 191) = 45000 ∧
    Osaka.gas .bnPairing (zeros 192) = 79000 ∧ Osaka.gas .bnPairing (zeros 384) = 113000 ∧
    Osaka.stipendFits .bnPairing = false := by decide +kernel
end Agreement

section InverseLaw
open Lean.Grind Lean.Grind.Semiring Precompiles

section Arith

attribute [local instance] Semiring.natCast

def Pr (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

theorem Pr.coprime {n k : Nat} (h : Pr n) (hk : ¬ n ∣ k) : Nat.Coprime n k := by
  rcases h.2 _ (Nat.gcd_dvd_left n k) with e | e
  · exact e
  · exact absurd (e ▸ Nat.gcd_dvd_right n k) hk

theorem exists_pr (n : Nat) (h : 2 ≤ n) : ∃ d, Pr d ∧ d ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Pr n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · simp only [Pr, h, true_and, Classical.not_forall] at hp
      obtain ⟨d, hd, hn⟩ := hp
      have := Nat.le_of_dvd (by omega) hd
      have : d ≠ 0 := fun e => by subst e; have := Nat.eq_zero_of_zero_dvd hd; omega
      obtain ⟨e, he, hed⟩ := ih d (by omega) (by omega)
      exact ⟨e, he, Nat.dvd_trans hed hd⟩

theorem pr_of (n : Nat) (h : 2 ≤ n) (H : ∀ d, Pr d → d ∣ n → n < d * d) : Pr n := by
  refine ⟨h, fun d ⟨e, he⟩ => Classical.byContradiction fun hn => ?_⟩
  have h1 : 2 ≤ d := by rcases d with _ | _ | d <;> simp_all <;> omega
  have h2 : 2 ≤ e := by rcases e with _ | _ | e <;> simp_all <;> omega
  obtain ⟨x, hx, hxd⟩ := exists_pr d h1
  obtain ⟨y, hy, hye⟩ := exists_pr e h2
  have a := H x hx (he ▸ Nat.dvd_trans hxd ⟨e, rfl⟩)
  have b := H y hy (he ▸ Nat.dvd_trans hye ⟨d, Nat.mul_comm d e⟩)
  have hx' := Nat.le_of_dvd (by omega) hxd
  have hy' := Nat.le_of_dvd (by omega) hye
  rcases Nat.le_total d e with h | h
  · have := Nat.mul_le_mul hx' hx'; have := Nat.mul_le_mul_left d h; omega
  · have := Nat.mul_le_mul hy' hy'; have := Nat.mul_le_mul_right e h; omega

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_mul (n k : Nat) : (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero => have := ih 0; simp only [choose] at *; omega
    | succ k => have := ih k; have := ih (k + 1); simp only [choose] at *; grind

variable {R : Type} [CommRing R]

def sum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sum f n + f n

theorem choose_self (n : Nat) : choose n n = 1 ∧ ∀ k, n < k → choose n k = 0 := by
  induction n with
  | zero => exact ⟨rfl, fun k h => by cases k <;> simp_all [choose]⟩
  | succ n ih =>
    refine ⟨by simp [choose, ih.1, ih.2 (n + 1) (by omega)], fun k h => ?_⟩
    cases k with
    | zero => omega
    | succ k => simp [choose, ih.2 k (by omega), ih.2 (k + 1) (by omega)]

/-- `(1 + b)^n` is enough, homogenised by hand: `Σ C(n,k) a^(n-k) b^k`. -/
theorem binomial (a b : R) (n : Nat) :
    (a + b) ^ n = sum (fun k => (choose n k : R) * (a ^ (n - k) * b ^ k)) (n + 1) := by
  have key : ∀ n m, m ≤ n + 1 →
      sum (fun k => (choose (n + 1) k : R) * (a ^ (n + 1 - k) * b ^ k)) (m + 1) =
        sum (fun k => (choose n k : R) * (a ^ (n - k) * b ^ k)) m * (a + b) +
          (choose n m : R) * (a ^ (n + 1 - m) * b ^ m) := by
    intro n m
    induction m with
    | zero => intro _; simp only [sum, choose]; grind
    | succ m ih =>
      intro h
      rw [sum, ih (by omega), sum]
      have e : n + 1 - m = (n - m) + 1 := by omega
      simp only [choose, Semiring.natCast_add, e, Nat.add_sub_add_right, pow_succ]
      grind
  induction n with
  | zero => simp only [sum, choose, pow_zero]; grind
  | succ n ih =>
    rw [key n (n + 1) (by omega), pow_succ, ih, (choose_self n).2 (n + 1) (by omega)]
    grind

/-- Freshman's dream. -/
theorem add_pow_pr {d : Nat} (hd : Pr d) (h0 : (d : R) = 0) (a b : R) :
    (a + b) ^ d = a ^ d + b ^ d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := hd.1; omega⟩
  have mid : ∀ m, m ≤ n → sum (fun k => (choose (n + 1) k : R) * (a ^ (n + 1 - k) * b ^ k)) (m + 1)
      = a ^ (n + 1) := by
    intro m
    induction m with
    | zero => intro _; simp only [sum, choose, pow_zero, Nat.sub_zero]; grind
    | succ m ih =>
      intro h
      rw [sum, ih (by omega)]
      have : (n + 1) ∣ choose (n + 1) (m + 1) :=
        (hd.coprime (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).dvd_of_dvd_mul_left
          ⟨_, choose_mul n m⟩
      obtain ⟨c, hc⟩ := this
      rw [hc, Semiring.natCast_mul, h0]; grind
  rw [binomial, sum, mid n (Nat.le_refl _), (choose_self _).1, Nat.sub_self, pow_zero]
  grind

theorem natCast_pow_pr {d : Nat} (hd : Pr d) (h0 : (d : R) = 0) (m : Nat) :
    ((m : Nat) : R) ^ d = m := by
  induction m with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := hd.1; omega⟩
    rw [pow_succ]; grind
  | succ m ih =>
    have one : ∀ n : Nat, (1 : R) ^ n = 1 := fun n => by
      induction n with
      | zero => exact pow_zero 1
      | succ n ih => rw [pow_succ, ih, mul_one]
    rw [natCast_succ, add_pow_pr hd h0, ih, one]

theorem one_pow (n : Nat) : (1 : R) ^ n = 1 := by
  induction n with
  | zero => exact pow_zero 1
  | succ n ih => rw [pow_succ, ih, mul_one]

theorem pow_mul (a : R) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow_succ]

theorem mul_pow (a b : R) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ]; grind

theorem pow_gcd {x : R} (m n : Nat) (hm : x ^ m = 1) (hn : x ^ n = 1) : x ^ Nat.gcd m n = 1 := by
  induction m, n using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n h ih =>
    rw [Nat.gcd_rec]
    refine ih ?_ hm
    rw [← Nat.div_add_mod n m, pow_add, pow_mul, hm, one_pow] at hn
    rwa [one_mul] at hn

/-- Square and multiply, for evaluation. -/
def sq : Nat → R → Nat → R → R
  | 0, _, _, r => r
  | f + 1, x, n, r => sq f (x * x) (n / 2) (if n % 2 = 1 then r * x else r)

theorem sq_eq (f : Nat) (x : R) (n : Nat) (r : R) (h : n < 2 ^ f) : sq f x n r = r * x ^ n := by
  induction f generalizing x n r with
  | zero => obtain rfl : n = 0 := by omega
            rw [pow_zero, mul_one]; rfl
  | succ f ih =>
    rw [sq, ih _ _ _ (by omega), ← pow_two, ← pow_mul]
    split
    · rw [show x ^ n = x ^ (2 * (n / 2) + 1) by congr 1; omega, pow_succ]; grind
    · rw [show x ^ n = x ^ (2 * (n / 2)) by congr 1; omega]

theorem two_pow_val {n : Nat} [NeZero n] (k : Nat) : ((2 : Fin n) ^ k).val = 2 ^ k % n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Fin.val_mul, ih, Nat.pow_succ]; exact (Nat.mul_mod _ _ _).symm

theorem two_pow_eq_one {n : Nat} [NeZero n] (k : Nat) :
    (2 : Fin n) ^ k = 1 ↔ 2 ^ k % n = 1 % n := by
  rw [← two_pow_val, Fin.ext_iff]; rfl

/-- Pocklington's step, with witness 2. -/
theorem dvd_pred {n q d : Nat} [NeZero n] (hq : Pr q) (hd : Pr d) (hdn : d ∣ n)
    (h : (q * ((n - 1) / q) = n - 1 ∧ 1 < n ∧ n < 2 ^ 300) ∧
      sq 300 (2 : Fin n) (n - 1) 1 = 1 ∧
      Nat.gcd ((sq 300 (2 : Fin n) ((n - 1) / q) 1).val + (n - 1)) n = 1) : q ∣ d - 1 := by
  obtain ⟨⟨e, n1, hn⟩, h1, h2⟩ := h
  have : NeZero d := ⟨by have := hd.1; omega⟩
  have down : ∀ k, 2 ^ k % d = (2 ^ k % n) % d := fun k => (Nat.mod_mod_of_dvd _ hdn).symm
  rw [sq_eq _ _ _ _ (by omega), one_mul, two_pow_eq_one] at h1
  rw [sq_eq _ _ _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)), one_mul,
    two_pow_val] at h2
  have u : (2 : Fin d) ^ (n - 1) = 1 := by
    rw [two_pow_eq_one, down, h1, Nat.mod_mod_of_dvd _ hdn]
  have f : (2 : Fin d) ^ (d - 1) = 1 := by
    have t : (2 : Fin d) ^ d = 2 := natCast_pow_pr hd (Fin.ext (by show d % d = 0 % d; simp)) 2
    have a1 : (2 : Fin d) ^ (d - 1) * 2 = 2 := by
      rw [← pow_succ, show d - 1 + 1 = d by have := hd.1; omega, t]
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ] at u
    rw [← mul_one ((2 : Fin d) ^ (d - 1)), ← u, CommSemiring.mul_comm (_ ^ (n - 2)), ← mul_assoc, a1]
  apply Classical.byContradiction
  intro hc
  have x1 : (2 : Fin d) ^ ((n - 1) / q) = 1 := by
    have := pow_gcd (x := (2 : Fin d) ^ ((n - 1) / q)) q (d - 1)
      (by rw [← pow_mul, Nat.mul_comm, e, u])
      (by rw [← pow_mul, Nat.mul_comm, pow_mul, f, one_pow])
    rwa [hq.coprime hc, pow_one] at this
  rw [two_pow_eq_one, down] at x1
  have : d ∣ 2 ^ ((n - 1) / q) % n + (n - 1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, x1, ← Nat.add_mod, show 1 + (n - 1) = n by omega]
    exact Nat.mod_eq_zero_of_dvd hdn
  have := Nat.dvd_gcd this hdn
  rw [h2] at this
  have := Nat.le_of_dvd (by decide) this
  have := hd.1; omega

/-- Pocklington's criterion. -/
theorem pr_step {n q : Nat} [NeZero n] (hq : Pr q) (hs : n < (q + 1) * (q + 1))
    (h : (q * ((n - 1) / q) = n - 1 ∧ 1 < n ∧ n < 2 ^ 300) ∧
      sq 300 (2 : Fin n) (n - 1) 1 = 1 ∧
      Nat.gcd ((sq 300 (2 : Fin n) ((n - 1) / q) 1).val + (n - 1)) n = 1) : Pr n := by
  refine pr_of n h.1.2.1 fun d hd hdn => Nat.lt_of_lt_of_le hs ?_
  have := Nat.le_of_dvd (by have := hd.1; omega) (dvd_pred hq hd hdn h)
  exact Nat.mul_le_mul (by have := hd.1; omega) (by have := hd.1; omega)

theorem pr_small (n B : Nat) (h : 2 ≤ n ∧ n < B * B ∧ ∀ d < B, 2 ≤ d → n % d ≠ 0) : Pr n :=
  pr_of n h.1 fun d hd hdn => Nat.lt_of_lt_of_le h.2.1 <| by
    have : ¬ d < B := fun hb => h.2.2 d hb hd.1 (Nat.mod_eq_zero_of_dvd hdn)
    exact Nat.mul_le_mul (by omega) (by omega)

theorem pr_step₂ {n q q' : Nat} [NeZero n] (hq : Pr q) (hq' : Pr q') (hc : ¬ q ∣ q')
    (hs : n < (q * q' + 1) * (q * q' + 1))
    (h : (q * ((n - 1) / q) = n - 1 ∧ 1 < n ∧ n < 2 ^ 300) ∧
      sq 300 (2 : Fin n) (n - 1) 1 = 1 ∧
      Nat.gcd ((sq 300 (2 : Fin n) ((n - 1) / q) 1).val + (n - 1)) n = 1)
    (h' : (q' * ((n - 1) / q') = n - 1 ∧ 1 < n ∧ n < 2 ^ 300) ∧
      sq 300 (2 : Fin n) (n - 1) 1 = 1 ∧
      Nat.gcd ((sq 300 (2 : Fin n) ((n - 1) / q') 1).val + (n - 1)) n = 1) : Pr n := by
  refine pr_of n h.1.2.1 fun d hd hdn => Nat.lt_of_lt_of_le hs ?_
  have := Nat.le_of_dvd (by have := hd.1; omega)
    ((hq.coprime hc).mul_dvd_of_dvd_of_dvd (dvd_pred hq hd hdn h) (dvd_pred hq' hd hdn h'))
  exact Nat.mul_le_mul (by have := hd.1; omega) (by have := hd.1; omega)

theorem pr_p : Pr Precompiles.Bn254.p := by
  have a : Pr 173171039 := @pr_step _ 13327 ⟨by decide⟩
    (pr_small _ 116 (by decide +kernel)) (by decide) (by decide +kernel)
  have b : Pr 1263766531 := @pr_step₂ _ 911 3557 ⟨by decide⟩ (pr_small _ 31 (by decide +kernel))
    (pr_small _ 60 (by decide +kernel)) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have c : Pr 35385462869 := @pr_step _ 1263766531 ⟨by decide⟩ b (by decide) (by decide +kernel)
  have d : Pr 2480874801745591 := @pr_step _ 35385462869 ⟨by decide⟩ c (by decide) (by decide +kernel)
  have e : Pr 13427688667394608761327070753331941386769 :=
    @pr_step₂ _ 2480874801745591 173171039 ⟨by decide⟩ d a (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  exact pr_step e (by decide) (by decide +kernel)
end Arith

section Tower
attribute [local instance] Semiring.natCast

/-- A commutative ring from its operations; numerals and powers are iterated. -/
@[reducible] def mkRing {α : Type} (zero one : α) (add mul : α → α → α) (neg : α → α)
    (add_zero : ∀ a, add a zero = a) (add_comm : ∀ a b, add a b = add b a)
    (add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (mul_one : ∀ a, mul a one = a)
    (mul_comm : ∀ a b, mul a b = mul b a)
    (left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (zero_mul : ∀ a, mul zero a = zero) (neg_add : ∀ a, add (neg a) a = zero) : CommRing α :=
  let nat (n : Nat) : α := n.casesOn zero fun n => n.rec one fun _ x => add x one
  let int : Int → α | .ofNat n => nat n | .negSucc n => neg (nat (n + 1))
  letI : Add α := ⟨add⟩
  letI : Mul α := ⟨mul⟩
  have neg_neg (a : α) : neg (neg a) = a := by
    rw [← add_zero (neg (neg a)), ← neg_add a, ← add_assoc, neg_add, add_comm, add_zero]
  have neg_zero : neg zero = zero := by rw [← add_zero (neg zero), neg_add]
  have neg_mul (a b : α) : mul (neg a) b = neg (mul a b) := by
    have : add (mul (neg a) b) (mul a b) = zero := by
      rw [mul_comm _ b, mul_comm a, ← left_distrib, neg_add, mul_comm, zero_mul]
    rw [← add_zero (mul _ _), ← neg_add (mul a b), add_comm (neg _), ← add_assoc, this,
      add_comm, add_zero]
  { add, mul, neg, sub := fun a b => add a (neg b), npow := ⟨fun a n => n.rec one fun _ x => mul x a⟩
    ofNat := fun n => ⟨nat n⟩, natCast := ⟨nat⟩, intCast := ⟨int⟩
    nsmul := ⟨fun n a => mul (nat n) a⟩, zsmul := ⟨fun n a => mul (int n) a⟩
    add_zero, add_comm, add_assoc, mul_assoc, mul_one, mul_comm, left_distrib, zero_mul
    one_mul := fun a => (mul_comm _ _).trans (mul_one a)
    mul_zero := fun a => (mul_comm _ _).trans (zero_mul a)
    right_distrib := fun a b c => by
      show mul (add a b) c = add (mul a c) (mul b c)
      rw [mul_comm, left_distrib, mul_comm c, mul_comm c]
    ofNat_succ := fun | 0 => ((add_comm _ _).trans (add_zero one)).symm | _ + 1 => rfl
    pow_zero := fun _ => rfl, pow_succ := fun _ _ => rfl
    neg_add_cancel := neg_add, sub_eq_add_neg := fun _ _ => rfl
    intCast_neg := fun
      | .ofNat 0 => neg_zero.symm
      | .ofNat (_ + 1) => rfl
      | .negSucc _ => (neg_neg _).symm
    neg_zsmul := fun i a => by
      show mul (int (-i)) a = neg (mul (int i) a)
      rw [← neg_mul]; congr 1
      match i with
      | .ofNat 0 => exact neg_zero.symm
      | .ofNat (_ + 1) => rfl
      | .negSucc _ => exact (neg_neg _).symm }

/-- `A[x] / (x² - s x + n)`. -/
@[ext] structure Quad {A : Type} (s n : A) where
  a : A
  b : A
  deriving DecidableEq

/-- `A[v] / (v³ - u)`. -/
@[ext] structure Cub {A : Type} (u : A) where
  a : A
  b : A
  c : A
  deriving DecidableEq

variable {A : Type} [CommRing A]

@[instance] def Quad.ring (s n : A) : CommRing (Quad s n) :=
  mkRing ⟨0, 0⟩ ⟨1, 0⟩ (fun x y => ⟨x.a + y.a, x.b + y.b⟩)
    (fun x y => ⟨x.a * y.a - n * (x.b * y.b), x.a * y.b + x.b * y.a + s * (x.b * y.b)⟩)
    (fun x => ⟨-x.a, -x.b⟩) (by intros; ext <;> grind) (by intros; ext <;> grind)
    (by intros; ext <;> grind) (by intros; ext <;> grind) (by intros; ext <;> grind)
    (by intros; ext <;> grind) (by intros; ext <;> grind) (by intros; ext <;> grind)
    (by intros; ext <;> grind)

@[instance] def Cub.ring (u : A) : CommRing (Cub u) :=
  mkRing ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ (fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩)
    (fun x y => ⟨x.a * y.a + u * (x.b * y.c + x.c * y.b), x.a * y.b + x.b * y.a + u * (x.c * y.c),
      x.a * y.c + x.b * y.b + x.c * y.a⟩)
    (fun x => ⟨-x.a, -x.b, -x.c⟩) (by intros; ext <;> grind) (by intros; ext <;> grind)
    (by intros; ext <;> grind) (by intros; ext <;> grind) (by intros; ext <;> grind)
    (by intros; ext <;> grind) (by intros; ext <;> grind) (by intros; ext <;> grind)
    (by intros; ext <;> grind)

theorem sub_zero' (a : A) : a - 0 = a := by grind

section
variable {s n : A} (x y : Quad s n) (m : Nat)
theorem Quad.add_def : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
theorem Quad.mul_def : x * y =
    ⟨x.a * y.a - n * (x.b * y.b), x.a * y.b + x.b * y.a + s * (x.b * y.b)⟩ := rfl
theorem Quad.neg_def : -x = ⟨-x.a, -x.b⟩ := rfl
theorem Quad.zero_def : (0 : Quad s n) = ⟨0, 0⟩ := rfl
theorem Quad.one_def : (1 : Quad s n) = ⟨1, 0⟩ := rfl
theorem Quad.nat_def : ((m : Nat) : Quad s n) = ⟨(m : A), 0⟩ := by
  induction m with
  | zero => rw [natCast_zero, natCast_zero]; rfl
  | succ m ih => rw [natCast_succ, natCast_succ, ih, add_def, one_def, add_zero]
theorem Quad.pow_def (a : A) : (⟨a, 0⟩ : Quad s n) ^ m = ⟨a ^ m, 0⟩ := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih => rw [pow_succ, pow_succ, ih, mul_def]; ext <;> simp only [zero_mul, mul_zero, add_zero, sub_zero']
end

section
variable {u : A} (x y : Cub u) (m : Nat)
theorem Cub.add_def : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl
theorem Cub.mul_def : x * y = ⟨x.a * y.a + u * (x.b * y.c + x.c * y.b),
    x.a * y.b + x.b * y.a + u * (x.c * y.c), x.a * y.c + x.b * y.b + x.c * y.a⟩ := rfl
theorem Cub.neg_def : -x = ⟨-x.a, -x.b, -x.c⟩ := rfl
theorem Cub.zero_def : (0 : Cub u) = ⟨0, 0, 0⟩ := rfl
theorem Cub.one_def : (1 : Cub u) = ⟨1, 0, 0⟩ := rfl
theorem Cub.nat_def : ((m : Nat) : Cub u) = ⟨(m : A), 0, 0⟩ := by
  induction m with
  | zero => rw [natCast_zero, natCast_zero]; rfl
  | succ m ih => rw [natCast_succ, natCast_succ, ih, add_def, one_def, add_zero]
theorem Cub.pow_def (a : A) : (⟨a, 0, 0⟩ : Cub u) ^ m = ⟨a ^ m, 0, 0⟩ := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih => rw [pow_succ, pow_succ, ih, mul_def]; ext <;> simp only [zero_mul, mul_zero, add_zero, sub_zero']
end

section
variable {C : Type} [CommRing C] {u : C}

/-- `C[w] / (w⁶ - u)` as `C[v]/(v³ - u)`, then `w² = v`. -/
abbrev Sext {C : Type} [CommRing C] (u : C) := Quad (0 : Cub u) (-⟨0, 1, 0⟩)

/-- The coefficients of `w⁰, …, w⁵`. -/
def six (c0 c1 c2 c3 c4 c5 : C) : Sext u := ⟨⟨c0, c2, c4⟩, ⟨c1, c3, c5⟩⟩

theorem six_mul (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : C) :
    (six a0 a1 a2 a3 a4 a5 * six b0 b1 b2 b3 b4 b5 : Sext u) =
      six (a0 * b0 + u * (a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1))
        (a0 * b1 + a1 * b0 + u * (a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2))
        (a0 * b2 + a1 * b1 + a2 * b0 + u * (a3 * b5 + a4 * b4 + a5 * b3))
        (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + u * (a4 * b5 + a5 * b4))
        (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + u * (a5 * b5))
        (a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0) := by
  simp only [six, Quad.mul_def, Cub.mul_def, Cub.add_def, Cub.neg_def, Cub.zero_def,
    Ring.sub_eq_add_neg]
  congr 2 <;> grind
end

end Tower

section Field
attribute [local instance] Semiring.natCast

section
variable {C : Type} [CommRing C] {u : C} {p : Nat}

theorem idem_pow {N : Nat} {f : C} (h0 : 0 < N) (h : f ^ N * f = f) (k : Nat) :
    (f ^ N) ^ (k + 1) = f ^ N := by
  induction k with
  | zero => rw [pow_one]
  | succ k ih =>
    rw [pow_succ, ih]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    calc f ^ (M + 1) * f ^ (M + 1) = f ^ M * (f ^ (M + 1) * f) := by rw [pow_succ]; grind
      _ = _ := by rw [h, pow_succ]

/-- `f · conj f` dies in the final exponentiation, up to sign. -/
theorem cancel {N E M Q : Nat} (hE : (Q + 1) * (2 * E) = N * M) {f g s : C} (hf : f ^ N = 1)
    (hs : s * s = 1) (hg : g = s * f ^ Q) : (f * g) ^ (2 * E) = 1 := by
  have : f * g = s * f ^ (Q + 1) := by rw [hg, pow_succ]; grind
  rw [this, mul_pow, ← pow_mul, hE, pow_mul f, hf, one_pow, pow_mul, pow_two, hs, one_pow, mul_one]

theorem zero_add' (a : C) : 0 + a = a := by grind

theorem six_add (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : C) :
    (six a0 a1 a2 a3 a4 a5 + six b0 b1 b2 b3 b4 b5 : Sext u) =
      six (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) := rfl

theorem six_pow (c : C) (n : Nat) : (six c 0 0 0 0 0 : Sext u) ^ n = six (c ^ n) 0 0 0 0 0 :=
  (Quad.pow_def n _).trans (congrArg (Quad.mk · _) (Cub.pow_def n c))

/-- What the evaluated constants of the field must satisfy; `z` is `w^(p² - 1)`. -/
structure Frob (u z : C) (p : Nat) : Prop where
  pr : Pr p
  zero : ((p : Nat) : Sext u) = 0
  base : ∀ c : C, c ^ (p * p) = c
  w : (six 0 1 0 0 0 0 : Sext u) ^ (p * p) = six 0 z 0 0 0 0
  z3 : z * z * z = -1
  fixed : ∀ c : C, c = z * c ∨ c = z * z * c ∨ c = -c ∨ c = -(z * c) ∨ c = -(z * z * c) → c = 0
  idem : ∀ c : C, c * c = c → c ^ p = c → c = 0 ∨ c = 1

variable {z : C} (H : Frob u z p)
include H

theorem Frob.pp (c0 c1 c2 c3 c4 c5 : C) : (six c0 c1 c2 c3 c4 c5 : Sext u) ^ (p * p) =
    six c0 (z * c1) (z * z * c2) (-c3) (-(z * c4)) (-(z * z * c5)) := by
  have add (a b : Sext u) : (a + b) ^ (p * p) = a ^ (p * p) + b ^ (p * p) := by
    simp only [pow_mul, add_pow_pr H.pr H.zero]
  have split : (six c0 c1 c2 c3 c4 c5 : Sext u) = six c0 0 0 0 0 0 + (six c1 0 0 0 0 0 +
      (six c2 0 0 0 0 0 + (six c3 0 0 0 0 0 + (six c4 0 0 0 0 0 + six c5 0 0 0 0 0 *
        six 0 1 0 0 0 0) * six 0 1 0 0 0 0) * six 0 1 0 0 0 0) * six 0 1 0 0 0 0) *
        six 0 1 0 0 0 0 := by
    simp only [six_mul, six_add, mul_zero, zero_mul, add_zero, zero_add', mul_one]
  have := H.z3
  rw [split]
  simp only [add, mul_pow, H.w, six_pow, H.base]
  simp only [six_mul, six_add, mul_zero, zero_mul, add_zero, zero_add']
  clear add split
  congr 1 <;> grind

theorem Frob.conj (c0 c1 c2 c3 c4 c5 : C) : (six c0 c1 c2 c3 c4 c5 : Sext u) ^ (p * p * (p * p) * (p * p)) =
    six c0 (-c1) c2 (-c3) c4 (-c5) := by
  have := H.z3
  simp only [pow_mul _ _ (p * p), H.pp]
  congr 1 <;> grind

/-- Every nonzero element is a unit of order dividing `p¹² - 1`. -/
theorem Frob.unit {N : Nat} (hN : N + 1 = p * p * (p * p) * (p * p) * (p * p * (p * p) * (p * p)))
    (f : Sext u) (hf : f ≠ 0) : f ^ N = 1 := by
  have back (x : Sext u) : x ^ N * x = x := by
    obtain ⟨⟨c0, c2, c4⟩, c1, c3, c5⟩ := x
    rw [← pow_succ, hN, pow_mul]
    show (six c0 c1 c2 c3 c4 c5 ^ _) ^ _ = six c0 c1 c2 c3 c4 c5
    rw [H.conj, H.conj]; congr 1 <;> grind
  have hp := H.pr.1
  have npos : 0 < N := by
    have : p ∣ N + 1 := by
      rw [hN]; simp only [Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
    have := Nat.le_of_dvd (by omega) this; omega
  have epow := idem_pow npos (back f)
  generalize he : f ^ N = e at epow
  obtain ⟨⟨c0, c2, c4⟩, c1, c3, c5⟩ := e
  have hq : (six c0 c1 c2 c3 c4 c5 : Sext u) ^ (p * p) = six c0 c1 c2 c3 c4 c5 := by
    have := epow (p * p - 1)
    rwa [show p * p - 1 + 1 = p * p by have := Nat.mul_le_mul hp hp; omega] at this
  rw [H.pp] at hq
  simp only [six, Quad.mk.injEq, Cub.mk.injEq, true_and] at hq
  have h1 : c1 = 0 := H.fixed _ (.inl hq.2.1.symm)
  have h2 : c2 = 0 := H.fixed _ (.inr (.inl hq.1.1.symm))
  have h3 : c3 = 0 := H.fixed _ (.inr (.inr (.inl hq.2.2.1.symm)))
  have h4 : c4 = 0 := H.fixed _ (.inr (.inr (.inr (.inl hq.1.2.symm))))
  have h5 : c5 = 0 := H.fixed _ (.inr (.inr (.inr (.inr hq.2.2.2.symm))))
  subst h1 h2 h3 h4 h5
  have sq1 := epow 1
  have sqp := epow (p - 1)
  rw [show p - 1 + 1 = p by omega] at sqp
  have i2 : c0 ^ 2 = c0 := by
    have := (six_pow (u := u) c0 2).symm.trans sq1
    simpa only [six, Quad.mk.injEq, Cub.mk.injEq, and_true] using this
  have ip : c0 ^ p = c0 := by
    have := (six_pow (u := u) c0 p).symm.trans sqp
    simpa only [six, Quad.mk.injEq, Cub.mk.injEq, and_true] using this
  rcases H.idem c0 (by rw [← pow_two, i2]) ip with rfl | rfl
  · have := back f
    rw [he] at this
    exact absurd (this.symm.trans (zero_mul f)) hf
  · rfl

end
end Field

section Concrete
attribute [local instance] Semiring.natCast

section
variable {A : Type} [CommRing A] {p : Nat}

/-- `F_p²` as `A[u] / (u² - 18u + 82)`, where `u = i + 9`; `u'` is the conjugate of `u`. -/
abbrev K (A : Type) [CommRing A] := Quad (18 : A) 82
def u : K A := ⟨0, 1⟩
def u' : K A := ⟨18, -1⟩
def Apart (z : A) : Prop :=
  1 - z ≠ 0 ∧ 1 - z * z ≠ 0 ∧ (2 : A) ≠ 0 ∧ 1 + z ≠ 0 ∧ 1 + z * z ≠ 0

theorem quad_pow_p (hp : Pr p) (h0 : ((p : Nat) : A) = 0) (hA : ∀ a : A, a ^ p = a)
    (hu : (u : K A) ^ p = u') (c : K A) :
    c ^ p = ⟨c.a + 18 * c.b, -c.b⟩ := by
  have e : c = ⟨c.a, 0⟩ + ⟨c.b, 0⟩ * u := by
    simp only [u, u', Quad.add_def, Quad.mul_def]; ext <;> simp only <;> grind
  have h0' : ((p : Nat) : K A) = 0 := by rw [Quad.nat_def, h0]; rfl
  rw [e, add_pow_pr hp h0', mul_pow, Quad.pow_def, Quad.pow_def, hA, hA, hu]
  simp only [u, u', Quad.add_def, Quad.mul_def]; ext <;> simp only <;> grind

theorem quad_pow_pp (h : ∀ c : K A, c ^ p = ⟨c.a + 18 * c.b, -c.b⟩)
    (c : K A) : c ^ (p * p) = c := by
  rw [pow_mul, h, h]; ext <;> simp only <;> grind

theorem two_mul_zero {b : A} (h : -b = b) : 2 * b = 0 := by
  rw [show 2 * b = b - -b by grind, h]; grind

theorem quad_idem (dom : ∀ a b : A, a * b = 0 → a ≠ 0 → b = 0) (two : (2 : A) ≠ 0)
    (h : ∀ c : K A, c ^ p = ⟨c.a + 18 * c.b, -c.b⟩) (c : K A)
    (h2 : c * c = c) (hp : c ^ p = c) : c = 0 ∨ c = 1 := by
  obtain ⟨a, b⟩ := c
  rw [h] at hp
  simp only [Quad.mul_def, Quad.mk.injEq, Quad.zero_def, Quad.one_def] at *
  have hb : b = 0 := dom 2 b (two_mul_zero hp.2) two
  subst hb
  by_cases ha : a = 0
  · exact .inl ⟨ha, rfl⟩
  · have := dom a (a - 1) (by grind) ha
    exact .inr ⟨by grind, rfl⟩

theorem quad_fixed (dom : ∀ a b : A, a * b = 0 → a ≠ 0 → b = 0) (z : A)
    (hz : Apart z)
    (c : K A) (h : c = ⟨z, 0⟩ * c ∨ c = ⟨z, 0⟩ * ⟨z, 0⟩ * c ∨ c = -c ∨
      c = -(⟨z, 0⟩ * c) ∨ c = -(⟨z, 0⟩ * ⟨z, 0⟩ * c)) : c = 0 := by
  obtain ⟨a, b⟩ := c
  simp only [Quad.mul_def, Quad.neg_def, Quad.mk.injEq, Quad.zero_def] at *
  obtain ⟨h1, h2, h3, h4, h5⟩ := hz
  rcases h with h | h | h | h | h
  · exact ⟨dom _ _ (by grind) h1, dom _ _ (by grind) h1⟩
  · exact ⟨dom _ _ (by grind) h2, dom _ _ (by grind) h2⟩
  · exact ⟨dom _ _ (two_mul_zero h.1.symm) h3, dom _ _ (two_mul_zero h.2.symm) h3⟩
  · exact ⟨dom _ _ (by grind) h4, dom _ _ (by grind) h4⟩
  · exact ⟨dom _ _ (by grind) h5, dom _ _ (by grind) h5⟩
end

abbrev P := Precompiles.Bn254.p
abbrev F := Fin P
/-- `F_p¹²` as `F_p²[w] / (w⁶ - u)`. -/
abbrev L := Sext (u : K F)

theorem P_cast : ((P : Nat) : F) = 0 := by decide +kernel

theorem fermat (a : F) : a ^ P = a := by
  have := natCast_pow_pr (R := F) pr_p P_cast a.val
  rwa [show ((a.val : Nat) : F) = a from Fin.ext (Nat.mod_eq_of_lt a.isLt)] at this

theorem dom (a b : F) (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  have h1 : P ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero (Fin.ext_iff.1 h)
  have h2 : ¬ P ∣ a.val := fun hd => ha (Fin.ext (Nat.eq_zero_of_dvd_of_lt hd a.isLt))
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt ((pr_p.coprime h2).dvd_of_dvd_mul_left h1) b.isLt)

theorem u_pow : (u : K F) ^ P = u' := by
  rw [← one_mul (u ^ P), ← sq_eq 256 u P 1 (by decide +kernel)]; decide +kernel

theorem K_pow_p (c : K F) : c ^ P = ⟨c.a + 18 * c.b, -c.b⟩ :=
  quad_pow_p pr_p P_cast fermat u_pow c

/-- `w^(p² - 1) = u^((p² - 1)/6)`. -/
def ζ : F := (sq 520 (u : K F) ((P * P - 1) / 6) 1).a

theorem w_pow : (six 0 1 0 0 0 0 : L) ^ (P * P) = six 0 ⟨ζ, 0⟩ 0 0 0 0 := by
  have h6 : (six 0 1 0 0 0 0 : L) ^ 6 = six u 0 0 0 0 0 := by decide +kernel
  have hz : (u : K F) ^ ((P * P - 1) / 6) = ⟨ζ, 0⟩ := by
    rw [← one_mul (u ^ _), ← sq_eq 520 u _ 1 (by decide +kernel)]; decide +kernel
  rw [show P * P = 6 * ((P * P - 1) / 6) + 1 by decide +kernel, pow_succ, pow_mul, h6, six_pow, hz]
  decide +kernel

theorem frob : Frob u ⟨ζ, 0⟩ P where
  pr := pr_p
  zero := by rw [Quad.nat_def, Cub.nat_def, Quad.nat_def, P_cast]; rfl
  base := quad_pow_pp K_pow_p
  w := w_pow
  z3 := by decide +kernel
  fixed := quad_fixed dom ζ (by unfold Apart; decide +kernel)
  idem := quad_idem dom (by decide +kernel) K_pow_p

end Concrete

theorem fold_red (p k₆ k₀ : Nat) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17
    r18 r19 r20 r21 r22 : Nat) :
    (List.range 11).foldl (fun (r : Array Nat) t =>
      let j := 22 - t
      let x := r.getD j 0 % p
      (r.modify (j - 6) (· + k₆ * x)).modify (j - 12) (· + k₀ * x))
      #[r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
        r20, r21, r22] =
    let x12 := (r12 + k₆ * (r18 % p)) % p; let x13 := (r13 + k₆ * (r19 % p)) % p
    let x14 := (r14 + k₆ * (r20 % p)) % p; let x15 := (r15 + k₆ * (r21 % p)) % p
    let x16 := (r16 + k₆ * (r22 % p)) % p
    #[r0 + k₀ * x12, r1 + k₀ * x13, r2 + k₀ * x14, r3 + k₀ * x15, r4 + k₀ * x16,
      r5 + k₀ * (r17 % p), r6 + k₀ * (r18 % p) + k₆ * x12, r7 + k₀ * (r19 % p) + k₆ * x13,
      r8 + k₀ * (r20 % p) + k₆ * x14, r9 + k₀ * (r21 % p) + k₆ * x15,
      r10 + k₀ * (r22 % p) + k₆ * x16, r11 + k₆ * (r17 % p), r12 + k₆ * (r18 % p),
      r13 + k₆ * (r19 % p), r14 + k₆ * (r20 % p), r15 + k₆ * (r21 % p), r16 + k₆ * (r22 % p),
      r17, r18, r19, r20, r21, r22] := by
  simp [show List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] by decide]
theorem raw_eq {p : Nat} (a b : Fp12 p) :
  ((List.range 23).toArray.map fun j =>
    (List.finRange 12).foldl (fun s (i : Fin 12) =>
      if h : i.val ≤ j ∧ j - i.val < 12 then s + a.c[i].val * b.c[j - i.val].val else s) 0) =
  #[0 + a.c[0].val * b.c[0].val,
    0 + a.c[0].val * b.c[1].val + a.c[1].val * b.c[0].val,
    0 + a.c[0].val * b.c[2].val + a.c[1].val * b.c[1].val + a.c[2].val * b.c[0].val,
    0 + a.c[0].val * b.c[3].val + a.c[1].val * b.c[2].val + a.c[2].val * b.c[1].val + a.c[3].val * b.c[0].val,
    0 + a.c[0].val * b.c[4].val + a.c[1].val * b.c[3].val + a.c[2].val * b.c[2].val + a.c[3].val * b.c[1].val + a.c[4].val * b.c[0].val,
    0 + a.c[0].val * b.c[5].val + a.c[1].val * b.c[4].val + a.c[2].val * b.c[3].val + a.c[3].val * b.c[2].val + a.c[4].val * b.c[1].val + a.c[5].val * b.c[0].val,
    0 + a.c[0].val * b.c[6].val + a.c[1].val * b.c[5].val + a.c[2].val * b.c[4].val + a.c[3].val * b.c[3].val + a.c[4].val * b.c[2].val + a.c[5].val * b.c[1].val + a.c[6].val * b.c[0].val,
    0 + a.c[0].val * b.c[7].val + a.c[1].val * b.c[6].val + a.c[2].val * b.c[5].val + a.c[3].val * b.c[4].val + a.c[4].val * b.c[3].val + a.c[5].val * b.c[2].val + a.c[6].val * b.c[1].val + a.c[7].val * b.c[0].val,
    0 + a.c[0].val * b.c[8].val + a.c[1].val * b.c[7].val + a.c[2].val * b.c[6].val + a.c[3].val * b.c[5].val + a.c[4].val * b.c[4].val + a.c[5].val * b.c[3].val + a.c[6].val * b.c[2].val + a.c[7].val * b.c[1].val + a.c[8].val * b.c[0].val,
    0 + a.c[0].val * b.c[9].val + a.c[1].val * b.c[8].val + a.c[2].val * b.c[7].val + a.c[3].val * b.c[6].val + a.c[4].val * b.c[5].val + a.c[5].val * b.c[4].val + a.c[6].val * b.c[3].val + a.c[7].val * b.c[2].val + a.c[8].val * b.c[1].val + a.c[9].val * b.c[0].val,
    0 + a.c[0].val * b.c[10].val + a.c[1].val * b.c[9].val + a.c[2].val * b.c[8].val + a.c[3].val * b.c[7].val + a.c[4].val * b.c[6].val + a.c[5].val * b.c[5].val + a.c[6].val * b.c[4].val + a.c[7].val * b.c[3].val + a.c[8].val * b.c[2].val + a.c[9].val * b.c[1].val + a.c[10].val * b.c[0].val,
    0 + a.c[0].val * b.c[11].val + a.c[1].val * b.c[10].val + a.c[2].val * b.c[9].val + a.c[3].val * b.c[8].val + a.c[4].val * b.c[7].val + a.c[5].val * b.c[6].val + a.c[6].val * b.c[5].val + a.c[7].val * b.c[4].val + a.c[8].val * b.c[3].val + a.c[9].val * b.c[2].val + a.c[10].val * b.c[1].val + a.c[11].val * b.c[0].val,
    0 + a.c[1].val * b.c[11].val + a.c[2].val * b.c[10].val + a.c[3].val * b.c[9].val + a.c[4].val * b.c[8].val + a.c[5].val * b.c[7].val + a.c[6].val * b.c[6].val + a.c[7].val * b.c[5].val + a.c[8].val * b.c[4].val + a.c[9].val * b.c[3].val + a.c[10].val * b.c[2].val + a.c[11].val * b.c[1].val,
    0 + a.c[2].val * b.c[11].val + a.c[3].val * b.c[10].val + a.c[4].val * b.c[9].val + a.c[5].val * b.c[8].val + a.c[6].val * b.c[7].val + a.c[7].val * b.c[6].val + a.c[8].val * b.c[5].val + a.c[9].val * b.c[4].val + a.c[10].val * b.c[3].val + a.c[11].val * b.c[2].val,
    0 + a.c[3].val * b.c[11].val + a.c[4].val * b.c[10].val + a.c[5].val * b.c[9].val + a.c[6].val * b.c[8].val + a.c[7].val * b.c[7].val + a.c[8].val * b.c[6].val + a.c[9].val * b.c[5].val + a.c[10].val * b.c[4].val + a.c[11].val * b.c[3].val,
    0 + a.c[4].val * b.c[11].val + a.c[5].val * b.c[10].val + a.c[6].val * b.c[9].val + a.c[7].val * b.c[8].val + a.c[8].val * b.c[7].val + a.c[9].val * b.c[6].val + a.c[10].val * b.c[5].val + a.c[11].val * b.c[4].val,
    0 + a.c[5].val * b.c[11].val + a.c[6].val * b.c[10].val + a.c[7].val * b.c[9].val + a.c[8].val * b.c[8].val + a.c[9].val * b.c[7].val + a.c[10].val * b.c[6].val + a.c[11].val * b.c[5].val,
    0 + a.c[6].val * b.c[11].val + a.c[7].val * b.c[10].val + a.c[8].val * b.c[9].val + a.c[9].val * b.c[8].val + a.c[10].val * b.c[7].val + a.c[11].val * b.c[6].val,
    0 + a.c[7].val * b.c[11].val + a.c[8].val * b.c[10].val + a.c[9].val * b.c[9].val + a.c[10].val * b.c[8].val + a.c[11].val * b.c[7].val,
    0 + a.c[8].val * b.c[11].val + a.c[9].val * b.c[10].val + a.c[10].val * b.c[9].val + a.c[11].val * b.c[8].val,
    0 + a.c[9].val * b.c[11].val + a.c[10].val * b.c[10].val + a.c[11].val * b.c[9].val,
    0 + a.c[10].val * b.c[11].val + a.c[11].val * b.c[10].val,
    0 + a.c[11].val * b.c[11].val] := by
  simp only [show (List.range 23).toArray = #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] by decide, List.map_toArray, List.map]
  rfl

section
variable {p : Nat} [NeZero p]
theorem of_add (a b : Nat) : Fin.ofNat p (a + b) = Fin.ofNat p a + Fin.ofNat p b :=
  Fin.ext (Nat.add_mod _ _ _)
theorem of_mul (a b : Nat) : Fin.ofNat p (a * b) = Fin.ofNat p a * Fin.ofNat p b :=
  Fin.ext (Nat.mul_mod _ _ _)
theorem of_mod (a : Nat) : Fin.ofNat p (a % p) = Fin.ofNat p a := Fin.ext (Nat.mod_mod _ _)
theorem of_val (a : Fin p) : Fin.ofNat p a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)

def coeffs {s n : Fin p} {u : Quad s n} (a : Fp12 p) : Sext u :=
  six ⟨a.c[0], a.c[6]⟩ ⟨a.c[1], a.c[7]⟩ ⟨a.c[2], a.c[8]⟩ ⟨a.c[3], a.c[9]⟩ ⟨a.c[4], a.c[10]⟩
    ⟨a.c[5], a.c[11]⟩

theorem coeffs_mul (k₆ k₀ : Nat) (a b : Fp12 p) :
    (coeffs (a.mul k₆ k₀ b) : Sext (⟨0, 1⟩ : Quad (Fin.ofNat p k₆) (-Fin.ofNat p k₀))) =
      coeffs a * coeffs b := by
  simp only [Fp12.mul, raw_eq, fold_red]
  simp only [coeffs, six_mul, Fp12.ofFn, Vector.getElem_ofFn]
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    of_add, of_mul, of_mod, of_val]
  generalize Fin.ofNat p k₆ = s; generalize Fin.ofNat p k₀ = n
  simp only [Quad.mul_def, Quad.add_def]
  rw [show Fin.ofNat p 0 = 0 from Fin.ext (Nat.zero_mod _)]
  congr 2 <;> grind -cutsat
end

section Bridge
abbrev E := Bn254.pairingCurve

/-- The implementation's `F_p¹²` read as the ring `L`. -/
def φ (a : Fp12 P) : L := coeffs a

theorem φ_mul (a b : Fp12 P) : φ (E.mul a b) = φ a * φ b := by
  have h := coeffs_mul (p := P) 18 (P - 82) a b
  have e : -Fin.ofNat P (P - 82) = (82 : F) := by decide +kernel
  rw [e] at h
  exact h

theorem φ_one : φ Fp12.one = 1 := by decide +kernel

theorem φ_inj {a b : Fp12 P} (h : φ a = φ b) : a = b := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  simp only [φ, coeffs, six, Quad.mk.injEq, Cub.mk.injEq] at h
  congr 1
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
    i = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [h]

theorem φ_pow (a : Fp12 P) (e : Nat) : φ (Fp12.pow E.k₆ E.k₀ a e) = φ a ^ e := by
  have go (n : Nat) : ∀ a e r, e < 2 ^ n → φ (Fp12.pow.go E.k₆ E.k₀ n a e r) = φ r * φ a ^ e := by
    induction n with
    | zero => intro a e r h; obtain rfl : e = 0 := by omega
              rw [pow_zero, mul_one]; rfl
    | succ n ih =>
      intro a e r h
      rw [Fp12.pow.go]
      split
      · subst e; rw [pow_zero, mul_one]
      · rw [ih _ _ _ (by omega), show Fp12.mul E.k₆ E.k₀ a a = E.mul a a from rfl, φ_mul, ← pow_two,
          ← pow_mul]
        split
        · rw [show Fp12.mul E.k₆ E.k₀ r a = E.mul r a from rfl, φ_mul, mul_assoc,
            CommSemiring.mul_comm (φ a), ← pow_succ, show 2 * (e / 2) + 1 = e by omega]
        · rw [show 2 * (e / 2) = e by omega]
  have hb : e < 2 ^ bitLength e := by
    unfold bitLength; split
    · omega
    · exact Nat.lt_log2_self
  exact (go _ a e _ hb).trans (by rw [φ_one, one_mul])

/-- The product of the Miller values of a list of pairs. -/
def prod : List (Pt F × Pt (Fp2 P)) → L
  | [] => 1
  | pq :: l => φ (E.miller pq.2 pq.1) * prod l

theorem prod_append (l m) : prod (l ++ m) = prod l * prod m := by
  induction l with
  | nil => exact (one_mul _).symm
  | cons a l ih => rw [List.cons_append, prod, prod, ih, mul_assoc]

def expo : Nat := (P ^ 12 - 1) / Bn254.r

theorem check_iff (l) : E.check l = true ↔ prod l ^ expo = 1 := by
  have fold (l) : ∀ a, φ (l.foldl (fun acc pq => E.mul acc (E.miller pq.2 pq.1)) a) = φ a * prod l := by
    induction l with
    | nil => intro a; exact (mul_one _).symm
    | cons b l ih => intro a; rw [List.foldl_cons, ih, φ_mul, prod, mul_assoc]
  have key : φ (E.finalExp (l.foldl (fun acc pq => E.mul acc (E.miller pq.2 pq.1)) Fp12.one)) =
      prod l ^ expo := by
    rw [PairingCurve.finalExp, φ_pow, fold, φ_one, one_mul]; rfl
  rw [PairingCurve.check, beq_iff_eq, ← key]
  exact ⟨fun h => by rw [h, φ_one], fun h => φ_inj (h.trans φ_one.symm)⟩

theorem φ_add (a b : Fp12 P) : φ (Fp12.add a b) = φ a + φ b := by
  simp only [φ, coeffs, Fp12.add, Fp12.ofFn, Vector.getElem_ofFn]; rfl

theorem φ_sub (a b : Fp12 P) : φ (Fp12.sub a b) = φ a - φ b := by
  rw [Ring.sub_eq_add_neg]
  simp only [φ, coeffs, Fp12.sub, Fp12.ofFn, Vector.getElem_ofFn, Ring.sub_eq_add_neg]; rfl

theorem neg_zero' {C : Type} [CommRing C] : -(0 : C) = 0 := by grind
theorem sub_self' {C : Type} [CommRing C] (a : C) : a - a = 0 := by grind
theorem eq_of_sub {C : Type} [CommRing C] {a b : C} (h : a - b = 0) : a = b := by grind
theorem eq_neg_of_add {C : Type} [CommRing C] {a b : C} (h : a + b = 0) : a = -b := by grind
theorem neg_neg' {C : Type} [CommRing C] (a : C) : - -a = a := by grind

theorem φ_lift (a b : F) : φ (Fp12.lift a b) = six ⟨a, b⟩ 0 0 0 0 0 := by
  simp only [φ, coeffs, Fp12.lift, Fp12.ofFn, Vector.getElem_ofFn]; rfl

theorem φ_const (a : F) : φ (Fp12.const a) = six ⟨a, 0⟩ 0 0 0 0 0 := by
  simp only [φ, coeffs, Fp12.const, Fp12.ofFn, Vector.getElem_ofFn]; rfl

theorem φ_t : φ E.t₁ = six 0 1 0 0 0 0 ∧ φ E.t₂ = six 0 0 1 0 0 0 ∧
    φ E.t₃ = six 0 0 0 1 0 0 := by decide +kernel

theorem six_sub {C : Type} [CommRing C] {u : C} (A B X c : C) :
    (six 0 A 0 0 0 0 + six 0 0 0 B 0 0 - six c 0 0 0 0 0 : Sext u) = six (-c) A 0 B 0 0 ∧
    (six c 0 0 0 0 0 - six 0 0 X 0 0 0 : Sext u) = six c 0 (-X) 0 0 0 := by
  rw [Ring.sub_eq_add_neg, Ring.sub_eq_add_neg]
  constructor <;>
    simp only [six, Quad.add_def, Quad.neg_def, Cub.add_def, Cub.neg_def, Quad.mk.injEq,
      Cub.mk.injEq] <;> grind

theorem six_neg {C : Type} [CommRing C] {u : C} (c A B X : C) :
    (six (-c) A 0 B 0 0 : Sext u) = -1 * six c (-A) (-0) (-B) 0 (-0) ∧
    (six c 0 X 0 0 0 : Sext u) = six c (-0) X (-0) 0 (-0) := by
  rw [← Ring.neg_eq_neg_one_mul]
  constructor <;>
    simp only [six, Quad.neg_def, Cub.neg_def, neg_zero', neg_neg']

theorem six_scale {C : Type} [CommRing C] {u : C} (c : C) :
    (six c 0 0 0 0 0 * six 0 1 0 0 0 0 : Sext u) = six 0 c 0 0 0 0 ∧
    (six c 0 0 0 0 0 * six 0 0 1 0 0 0 : Sext u) = six 0 0 c 0 0 0 ∧
    (six c 0 0 0 0 0 * six 0 0 0 1 0 0 : Sext u) = six 0 0 0 c 0 0 := by
  simp only [six_mul, mul_zero, zero_mul, add_zero, zero_add', mul_one, and_self]

/-- The implementation's `F_p²`, in the basis `1, u = i + 9`. -/
def ψ (a : Fp2 P) : K F := ⟨a.re - Fin.ofNat P E.ξ * a.im, a.im⟩

theorem φ_emb (a : Fp2 P) : φ (E.emb a) = six (ψ a) 0 0 0 0 0 := φ_lift _ _

/-- Where the second coordinate of the `G₁` point enters a line. -/
theorem line_shape (R₁ R₂ : Pt (Fp2 P)) (x : F) :
    (∃ A B : K F, ∀ y, φ (E.line R₁ R₂ x y) = six ⟨-y, 0⟩ A 0 B 0 0) ∨
    (∃ X : K F, ∀ y, φ (E.line R₁ R₂ x y) = six ⟨x, 0⟩ 0 X 0 0 0) ∨
    ∀ y, φ (E.line R₁ R₂ x y) = 1 := by
  match R₁, R₂ with
  | .inf, _ => exact .inr (.inr fun _ => φ_one)
  | .aff _ _, .inf => exact .inr (.inr fun _ => φ_one)
  | .aff x₁ y₁, .aff x₂ y₂ =>
    simp only [PairingCurve.line]
    split
    · rename_i l _
      refine .inl ⟨ψ (Fp2.scale x l), ψ (y₁ - l * x₁), fun y => ?_⟩
      rw [φ_sub, φ_add, φ_mul, φ_mul, φ_emb, φ_emb, φ_const, φ_t.1, φ_t.2.2, (six_scale _).1,
        (six_scale _).2.2, (six_sub _ _ 0 _).1]
      congr 1; exact Quad.ext rfl neg_zero'
    · refine .inr (.inl ⟨-ψ x₁, fun y => ?_⟩)
      rw [φ_sub, φ_mul, φ_emb, φ_const, φ_t.2.1, (six_scale _).2.1, (six_sub 0 0 _ _).2]

theorem r_dvd : (P * P * (P * P) * (P * P) + 1) * (2 * (expo / 2)) =
    (P ^ 12 - 1) * ((P * P * (P * P) * (P * P) + 1) / Bn254.r) ∧ 2 * (expo / 2) = expo ∧
    P ^ 12 - 1 + 1 = P * P * (P * P) * (P * P) * (P * P * (P * P) * (P * P)) := by decide +kernel

/-- `g` is, up to sign, the conjugate of the unit `f`. -/
def Conj (f g : L) : Prop :=
  f ^ (P ^ 12 - 1) = 1 ∧ ∃ s, s * s = 1 ∧ g = s * f ^ (P * P * (P * P) * (P * P))

theorem Conj.one : Conj 1 1 := ⟨one_pow _, 1, one_mul 1, by rw [one_pow, one_mul]⟩

theorem Conj.mul {f g f' g' : L} : Conj f g → Conj f' g' → Conj (f * f') (g * g')
  | ⟨h, s, hs, e⟩, ⟨h', s', hs', e'⟩ => ⟨by rw [mul_pow, h, h', one_mul], s * s', by
      rw [show s * s' * (s * s') = s * s * (s' * s') by grind, hs, hs', one_mul], by
      rw [mul_pow, e, e']; grind⟩

theorem Conj.cancel {f g : L} (h : Conj f g) : (f * g) ^ expo = 1 := by
  obtain ⟨h, s, hs, e⟩ := h
  rw [← r_dvd.2.1]
  exact PrecompileSpecPairing.cancel r_dvd.1 h hs e

theorem neg_form (y : F) (A B : K F) :
    (six ⟨- -y, 0⟩ A 0 B 0 0 : L) = -1 * six ⟨-y, 0⟩ (-A) (-0) (-B) 0 (-0) := by
  have h := (six_neg (u := (u : K F)) ⟨-y, 0⟩ A B 0).1
  have e : -(⟨-y, 0⟩ : K F) = ⟨- -y, 0⟩ := Quad.ext rfl neg_zero'
  rwa [e] at h

theorem conj_line (R₁ R₂ : Pt (Fp2 P)) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Conj (φ (E.line R₁ R₂ x y)) (φ (E.line R₁ R₂ x (-y))) := by
  rcases line_shape R₁ R₂ x with ⟨A, B, h⟩ | ⟨X, h⟩ | h
  · rw [h, h]
    refine ⟨frob.unit r_dvd.2.2 _ fun e => hy ?_, -1, by rw [Ring.neg_mul, one_mul, neg_neg'], ?_⟩
    · have : -y = 0 := congrArg (fun l : L => l.a.a.a) e
      rw [← neg_neg' y, this]; rfl
    · rw [frob.conj]
      exact neg_form y A B
  · rw [h, h]
    refine ⟨frob.unit r_dvd.2.2 _ fun e => hx (congrArg (fun l : L => l.a.a.a) e), 1, one_mul _, ?_⟩
    rw [frob.conj, one_mul]
    exact (six_neg _ 0 0 X).2
  · rw [h, h]; exact .one
end Bridge

section Laws
theorem pow_eq (n : Nat) (hn : n < 2 ^ 256) (a : F) : a ^ n = sq 256 a n 1 := by
  rw [sq_eq 256 a n 1 hn, one_mul]

/-- `F_p` has no cube root of `-3` and no square root of `3`: no point of the curve lies on an axis. -/
theorem off_axes {x y : F} (h : Bn254.curve.onCurve (.aff x y) = true) : x ≠ 0 ∧ y ≠ 0 := by
  have e : y * y = x * x * x + 3 := by
    have e : y * y = x * x * x + 0 * x + 3 := of_decide_eq_true h
    rwa [zero_mul, add_zero] at e
  have small (a : F) (ha : a ≠ 0) : a ^ (P - 1) = 1 := by
    have h : a ^ (P - 1) * a = a :=
      (pow_succ a (P - 1)).symm.trans ((congrArg (a ^ ·) (by decide +kernel)).trans (fermat a))
    have := dom a (a ^ (P - 1) - 1) (by
      rw [Ring.sub_eq_add_neg, left_distrib, CommSemiring.mul_comm a, h, Ring.mul_neg, mul_one,
        ← Ring.sub_eq_add_neg, sub_self']) ha
    exact eq_of_sub this
  constructor <;> intro h0 <;> subst h0
  · have hy : y ≠ 0 := by
      intro h; subst h; exact absurd e (by decide +kernel)
    have := small y hy
    rw [show P - 1 = 2 * ((P - 1) / 2) by decide +kernel, pow_mul, pow_two, e, pow_eq _ (by decide +kernel)] at this
    exact absurd this (by decide +kernel)
  · have hx : x ≠ 0 := by
      intro h; subst h; exact absurd e (by decide +kernel)
    have hx3 : x ^ 3 = -3 := by
      rw [pow_succ, pow_two]
      exact eq_neg_of_add (e.symm.trans (zero_mul _))
    have := small x hx
    rw [show P - 1 = 3 * ((P - 1) / 3) by decide +kernel, pow_mul, hx3, pow_eq _ (by decide +kernel)] at this
    exact absurd this (by decide +kernel)

theorem conj_miller (Q : Pt (Fp2 P)) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Conj (φ (E.miller Q (.aff x y))) (φ (E.miller Q (Curve.neg (.aff x y : Pt F)))) := by
  show Conj _ (φ (E.miller Q (.aff x (-y))))
  cases Q with
  | inf => exact φ_one ▸ .one
  | aff a b =>
    have mul {f f' g g' : Fp12 P} (h : Conj (φ f) (φ g)) (h' : Conj (φ f') (φ g')) :
        Conj (φ (E.mul f f')) (φ (E.mul g g')) := by rw [φ_mul, φ_mul]; exact h.mul h'
    have line R R' := conj_line R R' hx hy
    let step (y : F) (s : Fp12 P × Pt (Fp2 P)) (i : Nat) : Fp12 P × Pt (Fp2 P) :=
      let f := E.mul (E.mul s.1 s.1) (E.line s.2 s.2 x y)
      let R := E.g2.double s.2
      if E.loop / 2 ^ i % 2 = 1 then
        (E.mul f (E.line R (.aff a b) x y), E.g2.add R (.aff a b)) else (f, R)
    have fold (l : List Nat) : ∀ s s' : Fp12 P × Pt (Fp2 P), Conj (φ s.1) (φ s'.1) → s.2 = s'.2 →
        Conj (φ (l.foldl (step y) s).1) (φ (l.foldl (step (-y)) s').1) ∧
          (l.foldl (step y) s).2 = (l.foldl (step (-y)) s').2 := by
      induction l with
      | nil => exact fun _ _ h e => ⟨h, e⟩
      | cons i l ih =>
        intro s s' h e
        rw [List.foldl_cons, List.foldl_cons]
        refine ih _ _ ?_ ?_ <;> simp only [step, e] <;> split
        · exact mul (mul (mul h h) (line _ _)) (line _ _)
        · exact mul (mul h h) (line _ _)
        · rfl
        · rfl
    have := fold (List.range (bitLength E.loop - 1)).reverse (Fp12.one, .aff a b)
      (Fp12.one, .aff a b) (φ_one ▸ .one) rfl
    obtain ⟨h, e⟩ := this
    show Conj (φ (E.mul (E.mul _ (E.line _ _ x y)) (E.line _ _ x y)))
      (φ (E.mul (E.mul _ (E.line _ _ x (-y))) (E.line _ _ x (-y))))
    refine mul (mul h ?_) ?_ <;> rw [e] <;> exact line _ _
end Laws

theorem mul_one' (a : Fp12 Bn254.p) : E.mul a Fp12.one = a := by
  obtain ⟨a⟩ := a
  have hv (x : Bn254.Fp) : Fin.ofNat Bn254.p x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have h1 : (Fp12.one : Fp12 Bn254.p) = ⟨#v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by decide +kernel
  rw [h1]
  simp only [PairingCurve.mul, Fp12.mul, raw_eq, fold_red, Fp12.ofFn, Fp12.mk.injEq]
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
    i = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hv]

theorem finalExp_one : E.finalExp Fp12.one = Fp12.one := by
  have go (n : Nat) : ∀ e, Fp12.pow.go E.k₆ E.k₀ n Fp12.one e Fp12.one =
      (Fp12.one : Fp12 Bn254.p) := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro e
      have : Fp12.mul E.k₆ E.k₀ (Fp12.one : Fp12 Bn254.p) Fp12.one =
          Fp12.one := mul_one' _
      rw [Fp12.pow.go, this, ite_self, ih, ite_self]
  exact go _ _

/-- A pair with the identity contributes nothing. -/
theorem check_identity (xs ys : List (Pt Bn254.Fp × Pt (Fp2 Bn254.p))) (pq)
    (h : pq.1 = .inf ∨ pq.2 = .inf) :
    E.check (xs ++ pq :: ys) = E.check (xs ++ ys) := by
  have : E.miller pq.2 pq.1 = Fp12.one := by
    obtain ⟨A, B⟩ := pq
    rcases h with rfl | rfl
    · rfl
    · cases A <;> rfl
  rw [PairingCurve.check, PairingCurve.check, List.foldl_append, List.foldl_cons, this, mul_one',
    ← List.foldl_append]

theorem cancel_prod {R : Type} [CommRing R] (x y z : R) {f g : R} {n : Nat} (h : (f * g) ^ n = 1) :
    (x * (f * y) * (g * z)) ^ n = (x * y * z) ^ n := by
  rw [show x * (f * y) * (g * z) = f * g * (x * y * z) by grind, mul_pow, h, one_mul]

theorem miller_inverse (A : Pt F) (Q : Pt (Fp2 P)) (hA : Bn254.curve.onCurve A = true) :
    (φ (E.miller Q A) * φ (E.miller Q (Curve.neg A))) ^ expo = 1 := by
  cases A with
  | inf =>
    have h : φ (E.miller Q .inf) = 1 := φ_one
    have e : (1 * 1 : L) ^ expo = 1 := by rw [mul_one]; exact one_pow _
    rw [← e]; exact congrArg (· ^ expo) (congr (congrArg _ h) h)
  | aff x y =>
    exact Conj.cancel (conj_miller Q (off_axes hA).1 (off_axes hA).2)

/-- `e(P, Q) * e(-P, Q) = 1`: the two pairs cancel wherever they stand in the input. -/
theorem check_inverse (xs ys zs : List (Pt F × Pt (Fp2 P))) (A) (Q)
    (hA : Bn254.curve.onCurve A = true) :
    E.check (xs ++ (A, Q) :: ys ++ (Curve.neg A, Q) :: zs) = E.check (xs ++ ys ++ zs) := by
  have h := miller_inverse A Q hA
  rw [Bool.eq_iff_iff, check_iff, check_iff]
  rw [prod_append, prod_append, prod_append, prod_append, prod, prod, cancel_prod _ _ _ h]

/-- The same law at the precompile. -/
theorem pairing_inverse (d : List UInt8) (A A' : Bn254.G1) (Q : Bn254.G2)
    (hd : decode d = some [(A, Q), (A', Q)]) (hA : A'.1 = Curve.neg A.1) :
    Bn254.pairing d = some (word 1) := by
  have h := (check_inverse [] [] [] A.1 Q.1 A.2).trans (check_identities [] fun _ h => nomatch h)
  rw [← hA] at h
  rw [pairing_decode, hd, Option.map_some, show plain [(A, Q), (A', Q)] =
    [] ++ (A.1, Q.1) :: [] ++ (A'.1, Q.1) :: [] from rfl, h]; rfl
end InverseLaw

/-- info: 'Solidity.PrecompileSpecPairing.pairing_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pairing_none_iff
/-- info: 'Solidity.PrecompileSpecPairing.pairing_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pairing_eq

/-- info: 'Solidity.PrecompileSpecPairing.check_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_identity

/-- info: 'Solidity.PrecompileSpecPairing.check_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_inverse

/-- info: 'Solidity.PrecompileSpecPairing.pairing_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pairing_inverse

end Solidity.PrecompileSpecPairing
