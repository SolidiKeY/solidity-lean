import Solidity.Precompiles.Bn254

/-!
# The alt_bn128 pairing check against EIP-197

`EIP197.pairing` is written from the text of EIP-197: membership by the curve equation and the order,
and the answer by the sum of products of discrete logarithms.  It shares no definition with
`Precompiles/`.  Proved: the implementation fails exactly when the standard does (`pairing_none_iff`,
every input), and returns the same bytes when every pair has the point at infinity on some side
(`pairing_eq`).  Excluded there: accepted inputs with two finite points in one pair, where equality is
the bilinearity and non-degeneracy of the pairing.  A pair with the identity contributes nothing, also
next to finite pairs (`pairing_identity`).  Not here yet: `e(P, Q) * e(-P, Q) = 1`.

Assumed readings, not proved: the standard calls the order test on `G₁` redundant, but the
implementation makes it and so does `EIP197.element`; `EIP197.mulAdd` is the binary method, not repeated
addition; `EIP197.log` is arbitrary at a point that is no multiple of the generator, if one is accepted.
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
  unfold bitLength; split <;> first | omega | exact Nat.lt_log2_self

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
  rw [EIP197.mulAdd]; split; · rfl
  exact (congrArg _ (ite_self _)).trans (mulAdd_none G (n / 2))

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
  simp only [ha, hm, Fp2.mk.injEq]; grind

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
  simp only [number_eq d _ _ rfl]
  simp only [← List.map_drop, ← List.map_take, List.drop_take, List.take_take, List.drop_drop, if_true,
    Nat.mul_add, ← Nat.mul_assoc, Nat.reduceMul, Nat.reduceSub, Nat.min_def, Nat.reduceLeDiff]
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
    rcases c2 with _ | a <;> rcases c3 with _ | b <;> rcases c4 with _ | c <;> rcases c5 with _ | d
    all_goals try rfl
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

theorem chunks_eq {α : Type} (n : Nat) (hn : 0 < n) (f : Nat) : ∀ k (l : List α), l.length = n * k →
    l.length ≤ f → chunks.go n f l = (List.range k).map fun i => (l.drop (n * i)).take n := by
  induction f with
  | zero =>
    intro k l h hf
    obtain rfl : k = 0 := by have := Nat.mul_eq_zero.1 (h.symm.trans (by omega)); omega
    rfl
  | succ f ih =>
    intro k l h hf
    rw [chunks.go]
    cases k with
    | zero => rw [List.eq_nil_of_length_eq_zero h]; rfl
    | succ k =>
      rw [Nat.mul_succ] at h
      have : l.isEmpty = false := by cases l <;> simp_all; omega
      have hl : (l.drop n).length = n * k := by rw [List.length_drop]; omega
      rw [this, List.range_succ_eq_map, ih k _ hl (by omega)]
      simp [Function.comp_def, Nat.mul_succ, Nat.add_comm]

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
  · rw [chunks, chunks_eq 192 (by decide) _ (d.length / 192) _ (by rw [List.length_map]; omega)
      (Nat.le_refl _), List.mapM_map, ← mapM_map]
    exact congrArg (List.mapM · _) (funext fun i => pair_eq d i)
  · rfl

def plain (l : List (Bn254.G1 × Bn254.G2)) := l.map fun pq => (pq.1.1, pq.2.1)

theorem pairing_decode (d : List UInt8) : Bn254.pairing d =
    (decode d).map fun l => word (if Bn254.pairingCurve.check (plain l) then 1 else 0) := by
  rw [Bn254.pairing, decode]
  by_cases h : d.length % 192 = 0
  · rw [if_neg (not_not_intro h), if_pos h]; generalize List.mapM Bn254.decodePair _ = o; cases o <;> rfl
  · rw [if_pos h, if_neg h]; rfl

theorem Fp12.mul_one {p : Nat} [NeZero p] (k₆ k₀ : Nat) (h : (1 : Fin p).val = 1) (a : Fp12 p) :
    Fp12.mul k₆ k₀ a ⟨#v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ = a := by
  obtain ⟨a⟩ := a
  have hv (x : Fin p) : Fin.ofNat p x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  simp only [Fp12.mul, Fp12.ofFn, Fp12.mk.injEq, show (List.range 23).toArray =
      #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] by decide,
    show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] by decide,
    show List.finRange 12 = [0,1,2,3,4,5,6,7,8,9,10,11].pmap Fin.mk (by decide) by decide]
  simp [h, -Fin.mk_one, -Fin.zero_eta, -Fin.reduceFinMk]; ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => simp [hv]

theorem mul_one (a : Fp12 Bn254.p) : Bn254.pairingCurve.mul a Fp12.one = a := by
  rw [show (Fp12.one : Fp12 Bn254.p) = ⟨#v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ by decide +kernel]
  exact Fp12.mul_one 18 _ (by decide) a

/-- A pair with the identity contributes nothing, whatever stands next to it. -/
theorem check_identity (xs ys : List (Pt Bn254.Fp × Pt (Fp2 Bn254.p))) (pq)
    (h : pq.1 = .inf ∨ pq.2 = .inf) :
    Bn254.pairingCurve.check (xs ++ pq :: ys) = Bn254.pairingCurve.check (xs ++ ys) := by
  have : Bn254.pairingCurve.miller pq.2 pq.1 = Fp12.one := by
    obtain ⟨_ | _, _ | _⟩ := pq <;> first | (simp at h; done) | rfl
  simp only [PairingCurve.check, List.foldl_append, List.foldl_cons, this, mul_one]

theorem check_identities (l : List (Pt Bn254.Fp × Pt (Fp2 Bn254.p)))
    (h : ∀ pq ∈ l, pq.1 = .inf ∨ pq.2 = .inf) : Bn254.pairingCurve.check l = true := by
  induction l with
  | cons pq l ih =>
    rw [List.forall_mem_cons] at h; exact (check_identity [] l pq h.1).trans (ih h.2)
  | nil =>
    have go (n : Nat) : ∀ e, Fp12.pow.go 18 (Bn254.p - 82) n Fp12.one e Fp12.one =
        (Fp12.one : Fp12 Bn254.p) := by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro e; have : Fp12.mul 18 (Bn254.p - 82) _ _ = _ := mul_one Fp12.one
        rw [Fp12.pow.go, this, ite_self, ih, ite_self]
    exact beq_iff_eq.2 (go _ _)

theorem log_none {F : Type} [Zero F] [Add F] [Sub F] [Mul F] [DecidableEq F]
    (G : EIP197.Group F) : EIP197.log G none = 0 := by
  have h0 : EIP197.mulAdd G 0 (some G.gen) none = none := by rw [EIP197.mulAdd]; rfl
  have := Classical.epsilon_spec (p := fun n => EIP197.mulAdd G n (some G.gen) none = none ∧
    ∀ m < n, EIP197.mulAdd G m (some G.gen) none ≠ none) ⟨0, h0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact Nat.eq_zero_of_not_pos fun h => this.2 0 h h0

/-- On every input, the implementation fails exactly when `EIP197.pairing` does. -/
theorem pairing_none_iff (d : List UInt8) : Bn254.pairing d = none ↔ EIP197.pairing d = none := by
  simp only [pairing_decode, EIP197.pairing, input_eq, Option.map_eq_none_iff]

/-- Dropping an identity pair from the decoded input leaves the answer unchanged. -/
theorem pairing_identity (d d' : List UInt8) (xs ys) (pq : Bn254.G1 × Bn254.G2)
    (hd : decode d = some (xs ++ pq :: ys)) (hd' : decode d' = some (xs ++ ys))
    (h : pq.1.1 = .inf ∨ pq.2.1 = .inf) : Bn254.pairing d = Bn254.pairing d' := by
  have := check_identity (plain xs) (plain ys) (pq.1.1, pq.2.1) h
  simp only [pairing_decode, hd, hd', Option.map_some, plain, List.map_append, List.map_cons] at this ⊢
  rw [this]

/-- If every pair has the identity on some side, the precompile answers 1. -/
theorem pairing_identities (d : List UInt8) (l : List (Bn254.G1 × Bn254.G2)) (hd : decode d = some l)
    (h : ∀ pq ∈ l, pq.1.1 = .inf ∨ pq.2.1 = .inf) : Bn254.pairing d = some (word 1) := by
  rw [pairing_decode, hd, Option.map_some, check_identities _ fun pq hpq => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hpq; exact h x hx]; rfl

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
    have hs : (l.map points).map (fun (A, B) => EIP197.log G1 A * EIP197.log G2 B) =
        List.replicate (l.map points).length 0 := List.map_eq_replicate_iff.2 fun AB hAB => by
      rcases h AB hAB with h | h <;> simp only [h, log_none, Nat.zero_mul, Nat.mul_zero]
    simp only [Option.map_some, hs, List.sum_replicate_nat, Nat.mul_zero]; decide +kernel

/-- A length that is not a multiple of 192 fails, in both. -/
theorem pairing_length (d : List UInt8) (h : d.length % 192 ≠ 0) :
    Bn254.pairing d = none ∧ EIP197.pairing d = none := by
  rw [← pairing_none_iff, and_self]; exact (Bn254.pairing_eq_none_iff d).2 (.inl h)

def zeros (n : Nat) : List UInt8 := List.replicate n 0
def be (n : Nat) : List UInt8 := toBE 32 n
def enc : Pt (Fp2 Bn254.p) → List UInt8
  | .inf => zeros 128
  | .aff x y => be x.im ++ be x.re ++ be y.im ++ be y.re

/-- Empty input succeeds with 1. -/
example : Bn254.pairing [] = some (word 1) ∧ EIP197.pairing [] = some (word 1) := by
  have h : Bn254.pairing [] = some (word 1) := pairing_identities [] [] rfl fun _ h => nomatch h
  exact ⟨h, (pairing_eq [] fun l hl AB hAB => by cases hl; cases hAB).symm.trans h⟩

/-- Short and overlong inputs. -/
example : Bn254.pairing (zeros 191) = none ∧ Bn254.pairing (zeros 193) = none :=
  ⟨(pairing_length _ (by decide +kernel)).1, (pairing_length _ (by decide +kernel)).1⟩

/-- The coordinate `p` is not read as `0`, and `(1, 3)` is not on the curve. -/
example : Bn254.pairing (be Bn254.p ++ zeros 160) = none ∧
    Bn254.pairing (be 1 ++ be 3 ++ zeros 128) = none := by decide +kernel

/-- The generators are read alike.  Compiled evaluation (`#guard`, not a kernel proof): `q` times each is
infinity, and the two pairs `(P₁, 0), (0, P₂)` are accepted with answer 1. -/
example : point e1 (.aff 1 2) = some G1.gen ∧ point e2 Bn254.g2 = some G2.gen := by decide +kernel
#guard Bn254.curve.mul EIP197.q (.aff 1 2) == .inf && Bn254.twist.mul EIP197.q Bn254.g2 == .inf
#guard Bn254.pairing (be 1 ++ be 2 ++ zeros 192 ++ enc Bn254.g2) == some (word 1)

/-- A point of the twist outside `G₂`, computed in the VM with Python's `py_ecc`: `q` times it is finite. -/
def stray : Pt (Fp2 Bn254.p) :=
  .aff ⟨1, 0⟩ ⟨18278151005453108793778860132295291098363647455926340152056652516292830556603,
    5912654199736721486680175016176231956195085055698687135131307249486702594212⟩
example : Bn254.twist.onCurve stray = true := by decide +kernel
#guard Bn254.twist.mul EIP197.q stray != .inf && Bn254.pairing (zeros 64 ++ enc stray) == none

/-- Gas is EIP-1108's `45000 + 34000 k` (EIP-197 itself charged `100000 + 80000 k`), with `k` rounded
down, and above the call stipend. -/
example : Bn254.pairingGas [] = 45000 ∧ Bn254.pairingGas (zeros 191) = 45000 ∧
    Bn254.pairingGas (zeros 192) = 79000 ∧ Bn254.pairingGas (zeros 384) = 113000 ∧
    Roadmap.Evm.pinned.stipend < Bn254.pairingGas [] := by decide +kernel
end Agreement

/-- info: 'Solidity.PrecompileSpecPairing.pairing_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pairing_none_iff
/-- info: 'Solidity.PrecompileSpecPairing.pairing_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pairing_eq

end Solidity.PrecompileSpecPairing
