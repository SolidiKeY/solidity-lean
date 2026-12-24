import Solidity.Roadmap.Evm
import Solidity.Storage.HashedKeccak

/-!
# Keccak-256 against FIPS 202

`Ref` transcribes FIPS 202 on bits: the step mappings (3.2), the round constants' LFSR (3.2.5), the
state/string conversion (3.1), pad10*1 (5.1), the sponge (4) and the byte/bit conversion (B.1), at
rate 1088, capacity 512 and output 256.  Ethereum's hash is `KECCAK[512](M, 256)`: `M` itself is
padded, without SHA-3's suffix `01`.  `Ref` shares nothing with `Solidity/Keccak.lean`.

* `keccak256_spec`: `Keccak.keccak256` is `Ref.keccak256` on every byte string, of any length.
  `Keccak.keccak256` takes any `List Nat`; an entry of `256` or more is no byte and is excluded (it
  is not reduced modulo `256`: the `[512]` control).
* `theta_spec`, `rho_spec`, `pi_spec`, `chi_spec`, `iota_spec`: the five step mappings, of which
  `Keccak.round` is the composition (`round_steps`), and `round_spec`, `permute_spec`.
* `rnd_bijective`, `round_bijective`: the round is a bijection, of `Ref` and of the implementation.
* `absorb_block`, `padded_length`: the sponge absorbs whole blocks; `keccak256_length`: 32 bytes.

Already proved elsewhere and not repeated: at most 32 bytes, each below `256`
(`Storage.keccak256_bytes`), and the empty and `"abc"` hashes as `#guard`s (`Solidity/Keccak.lean`).
-/

namespace Solidity.KeccakSpec

/-! ## The reference -/

namespace Ref

/-- A state array `A[x, y, z]` (3.1). -/
abbrev State := Fin 5 → Fin 5 → Fin 64 → Bool

/-- θ (3.2.1). -/
def theta (A : State) : State :=
  let C (x : Fin 5) (z : Fin 64) := A x 0 z ^^ A x 1 z ^^ A x 2 z ^^ A x 3 z ^^ A x 4 z
  let D (x : Fin 5) (z : Fin 64) := C (x - 1) z ^^ C (x + 1) (z - 1)
  fun x y z => A x y z ^^ D x z

/-- The lane `(x, y)` that step `t` of ρ rotates (3.2.2, steps 2 and 3b). -/
def walk : Nat → Fin 5 × Fin 5
  | 0 => (1, 0)
  | t + 1 => let (x, y) := walk t; (y, 2 * x + 3 * y)

/-- ρ (3.2.2). -/
def rho (A : State) : State :=
  (List.range 24).foldl (fun A' t => fun x y z =>
    if (x, y) = walk t then A x y (z - Fin.ofNat 64 ((t + 1) * (t + 2) / 2)) else A' x y z) A

/-- π (3.2.3). -/
def pi (A : State) : State := fun x y z => A (x + 3 * y) x z

/-- χ (3.2.4). -/
def chi (A : State) : State := fun x y z =>
  A x y z ^^ ((A (x + 1) y z ^^ true) && A (x + 2) y z)

/-- One step of the round constants' shift register (algorithm 5, step 3). -/
def lfsrStep (R : List Bool) : List Bool :=
  let R := false :: R
  let r8 := R.getD 8 false
  (R.mapIdx fun i b => if i ∈ [0, 4, 5, 6] then b ^^ r8 else b).take 8

/-- `rc(t)` (algorithm 5); at `t mod 255 = 0` the register's first bit is the standard's `1`. -/
def rc (t : Nat) : Bool :=
  (Nat.repeat lfsrStep (t % 255) [true, false, false, false, false, false, false, false]).getD 0 false

/-- The round constant (algorithm 6, steps 2 and 3): bit `2^j - 1` is `rc(j + 7 ir)`. -/
def RC (ir : Nat) (z : Fin 64) : Bool :=
  (List.range 7).any fun j => z.val == 2 ^ j - 1 && rc (j + 7 * ir)

/-- ι (3.2.5). -/
def iota (ir : Nat) (A : State) : State := fun x y z =>
  if x = 0 ∧ y = 0 then A x y z ^^ RC ir z else A x y z

/-- The round function (3.3). -/
def rnd (ir : Nat) (A : State) : State := iota ir (chi (pi (rho (theta A))))

/-- A string as a state (3.1.2). -/
def ofString (S : List Bool) : State := fun x y z => S.getD (64 * (5 * y + x) + z) false

/-- A state as a string (3.1.3): the planes in order, each its lanes in order. -/
def toString (A : State) : List Bool :=
  (List.finRange 5).flatMap fun y => (List.finRange 5).flatMap fun x =>
    (List.finRange 64).map fun z => A x y z

/-- Keccak-f[1600] (3.3, 3.4): 24 rounds. -/
def keccakF (S : List Bool) : List Bool :=
  toString ((List.range 24).foldl (fun A ir => rnd ir A) (ofString S))

/-- pad10*1 (5.1) for a message of `m` bits at rate `x`. -/
def pad10star1 (x m : Nat) : List Bool :=
  let j := ((-(m : Int) - 2) % x).toNat
  [true] ++ List.replicate j false ++ [true]

/-- Absorb block `i` of `P` (algorithm 8, step 6). -/
def absorbBlock (P S : List Bool) (i : Nat) : List Bool :=
  let Pi := (P.drop (1088 * i)).take 1088
  keccakF (List.zipWith xor S (Pi ++ List.replicate 512 false))

/-- `SPONGE[Keccak-f[1600], pad10*1, 1088](N, 256)` (algorithm 8): one block of output is enough. -/
def sponge (N : List Bool) : List Bool :=
  let P := N ++ pad10star1 1088 N.length
  let S := (List.range (P.length / 1088)).foldl (absorbBlock P) (List.replicate 1600 false)
  (S.take 1088).take 256

/-- Bytes as bits, the least significant first (B.1). -/
def bitsOf (M : List UInt8) : List Bool :=
  M.flatMap fun b => (List.range 8).map fun i => b.toNat.testBit i

/-- Bits as bytes (B.1). -/
def bytesOf (S : List Bool) : List UInt8 :=
  (List.range (S.length / 8)).map fun i =>
    UInt8.ofNat (((List.range 8).map fun j => 2 ^ j * (S.getD (8 * i + j) false).toNat).sum)

/-- Keccak-256. -/
def keccak256 (M : List UInt8) : List UInt8 := bytesOf (sponge (bitsOf M))

end Ref

open Ref (State bitsOf)
open Solidity.Keccak (rotl rotations roundConsts mask64 laneOf)

/-! ## The step mappings

`Keccak.round` cut into its steps, each on the 25 lanes; `bits` reads lanes as a state array. -/

def thetaL (a : List Nat) : List Nat :=
  let c : List Nat := (List.range 5).map fun x => a.getD x 0 ^^^ a.getD (x + 5) 0 ^^^
    a.getD (x + 10) 0 ^^^ a.getD (x + 15) 0 ^^^ a.getD (x + 20) 0
  let d : List Nat := (List.range 5).map fun x =>
    c.getD ((x + 4) % 5) 0 ^^^ rotl (c.getD ((x + 1) % 5) 0) 1
  (List.range 25).map fun i => a.getD i 0 ^^^ d.getD (i % 5) 0

def rhoL (a : List Nat) : List Nat :=
  (List.range 25).map fun i => rotl (a.getD i 0) (rotations.getD i 0)

def piL (a : List Nat) : List Nat :=
  (List.range 25).map fun i => a.getD ((i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)) 0

def chiL (b : List Nat) : List Nat := (List.range 25).map fun i =>
  b.getD i 0 ^^^ ((mask64 - b.getD ((i % 5 + 1) % 5 + 5 * (i / 5)) 0) &&&
    b.getD ((i % 5 + 2) % 5 + 5 * (i / 5)) 0)

def iotaL (rc : Nat) (a : List Nat) : List Nat := a.set 0 (a.getD 0 0 ^^^ rc)

/-- The implementation's merged ρ and π. -/
def rhoPiL (a : List Nat) : List Nat :=
  (List.range 25).foldl (fun b i =>
    b.set (i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)) (rotl (a.getD i 0) (rotations.getD i 0)))
    (List.replicate 25 0)

theorem rhoPiL_eq (a : List Nat) : rhoPiL a = piL (rhoL a) := by
  simp [rhoPiL, piL, rhoL, List.range, List.range.loop, List.replicate]

theorem round_steps (a : List Nat) (rc : Nat) :
    Keccak.round a rc = iotaL rc (chiL (piL (rhoL (thetaL a)))) := by
  rw [← rhoPiL_eq]
  unfold Keccak.round iotaL chiL rhoPiL thetaL
  rfl

def bits (a : List Nat) : State := fun x y z => (a.getD (x + 5 * y) 0).testBit z

def WF (a : List Nat) : Prop := a.length = 25 ∧ ∀ i, a.getD i 0 < 2 ^ 64

theorem getD_mapRange {α : Type} (n i : Nat) (f : Nat → α) (d : α) (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD, h]

theorem wf_mapRange (f : Nat → Nat) (h : ∀ i < 25, f i < 2 ^ 64) :
    WF ((List.range 25).map f) := by
  refine ⟨by simp, fun i => ?_⟩
  by_cases hi : i < 25
  · rw [getD_mapRange _ _ _ _ hi]; exact h i hi
  · simp [List.getD, hi]

theorem testBit_rotl {w n : Nat} (hw : w < 2 ^ 64) (hn : n < 64) (z : Fin 64) :
    (rotl w n).testBit z = w.testBit (z - Fin.ofNat 64 n : Fin 64) := by
  have hz : (z - Fin.ofNat 64 n : Fin 64).val = (64 - n + z) % 64 := by
    simp [Fin.sub_def, Nat.mod_eq_of_lt hn]
  rw [hz]
  unfold rotl mask64
  split
  · subst n; congr 1; omega
  · rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight]
    have hz := z.isLt
    by_cases h : n ≤ z.val
    · rw [Nat.testBit_lt_two_pow (i := 64 - n + z)
        (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp only [ge_iff_le, h, decide_true, hz, Bool.true_and, Bool.and_true, Bool.or_false]
      congr 1; omega
    · simp only [ge_iff_le, h, decide_false, Bool.false_and, Bool.false_or]
      congr 1; omega

theorem rotl_lt {w n : Nat} (hw : w < 2 ^ 64) : rotl w n < 2 ^ 64 := by
  unfold rotl mask64
  split
  · exact hw
  · exact Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (by decide))
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) hw)

theorem parity_lt {a : List Nat} (h : WF a) (x : Nat) : a.getD x 0 ^^^ a.getD (x + 5) 0 ^^^
    a.getD (x + 10) 0 ^^^ a.getD (x + 15) 0 ^^^ a.getD (x + 20) 0 < 2 ^ 64 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow (h.2 x) (h.2 _)) (h.2 _)) (h.2 _)) (h.2 _)

theorem theta_wf {a : List Nat} (h : WF a) : WF (thetaL a) := by
  refine wf_mapRange _ fun i _ => Nat.xor_lt_two_pow (h.2 i) ?_
  rw [getD_mapRange _ _ _ _ (Nat.mod_lt _ (by decide)), getD_mapRange _ _ _ _ (Nat.mod_lt _ (by decide)),
    getD_mapRange _ _ _ _ (Nat.mod_lt _ (by decide))]
  exact Nat.xor_lt_two_pow (parity_lt h _) (rotl_lt (parity_lt h _))

theorem lane_lt (x y : Fin 5) : x.val + 5 * y.val < 25 := by omega
theorem lane_mod (x y : Fin 5) : (x.val + 5 * y.val) % 5 = x := by omega
theorem lane_div (x y : Fin 5) : (x.val + 5 * y.val) / 5 = y := by omega

theorem theta_spec {a : List Nat} (h : WF a) : bits (thetaL a) = Ref.theta (bits a) := by
  funext x y z
  have e1 : (x.val + 4) % 5 = (x - 1 : Fin 5).val := by revert x; decide
  have e2 : (x.val + 1) % 5 = (x + 1 : Fin 5).val := by revert x; decide
  simp only [bits, thetaL]
  rw [getD_mapRange _ _ _ _ (lane_lt x y), lane_mod, getD_mapRange _ _ _ _ x.isLt,
    getD_mapRange _ _ _ _ (Nat.mod_lt _ (by decide)), getD_mapRange _ _ _ _ (Nat.mod_lt _ (by decide)),
    Nat.testBit_xor, Nat.testBit_xor, testBit_rotl (parity_lt h _) (by decide), e1, e2]
  simp only [Nat.testBit_xor]
  rfl

theorem rotations_lt : ∀ i < 25, rotations.getD i 0 < 64 := by decide

theorem rho_closed (A : State) (x y : Fin 5) (z : Fin 64) :
    Ref.rho A x y z = A x y (z - Fin.ofNat 64 (rotations.getD (x + 5 * y) 0)) := by
  have h : ∀ x y : Fin 5, ∀ A : State, Ref.rho A x y =
      fun z => A x y (z - Fin.ofNat 64 (rotations.getD (x + 5 * y) 0)) := by
    intro x y A
    match x, y with
    | 0, 0 => 
      funext z
      have e : z - Fin.ofNat 64 0 = z := by revert z; decide
      show A 0 0 z = A 0 0 (z - Fin.ofNat 64 0)
      rw [e]
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => rfl
  rw [h]

theorem rho_spec {a : List Nat} (h : WF a) : bits (rhoL a) = Ref.rho (bits a) := by
  funext x y z
  rw [rho_closed]
  simp only [bits, rhoL]
  rw [getD_mapRange _ _ _ _ (lane_lt x y), testBit_rotl (h.2 _) (rotations_lt _ (lane_lt x y))]

theorem pi_spec (a : List Nat) : bits (piL a) = Ref.pi (bits a) := by
  funext x y z
  have e : (x.val + 3 * y.val) % 5 = (x + 3 * y : Fin 5).val := by revert x y; decide
  simp only [bits, piL, Ref.pi]
  rw [getD_mapRange _ _ _ _ (lane_lt x y), lane_mod, lane_div, e]

theorem chi_spec {a : List Nat} (h : WF a) : bits (chiL a) = Ref.chi (bits a) := by
  funext x y z
  have e1 : (x.val + 1) % 5 = (x + 1 : Fin 5).val := by revert x; decide
  have e2 : (x.val + 2) % 5 = (x + 2 : Fin 5).val := by revert x; decide
  simp only [bits, chiL, Ref.chi, mask64]
  rw [getD_mapRange _ _ _ _ (lane_lt x y), lane_mod, lane_div, e1, e2, Nat.testBit_xor,
    Nat.testBit_and, Nat.sub_sub, Nat.add_comm 1, Nat.testBit_two_pow_sub_succ (h.2 _)]
  simp

theorem iota_spec {a : List Nat} (h : WF a) {ir : Nat} (hr : ir < 24) :
    bits (iotaL (roundConsts.getD ir 0) a) = Ref.iota ir (bits a) := by
  have hrc : ∀ ir < 24, ∀ z : Fin 64, (roundConsts.getD ir 0).testBit z = Ref.RC ir z := by
    decide +kernel
  funext x y z
  simp only [bits, iotaL, Ref.iota]
  by_cases h0 : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp [List.getD, h.1, ← hrc ir hr z]
  · rw [if_neg h0]
    have : 0 ≠ x.val + 5 * y.val := by omega
    simp [List.getD, List.getElem?_set_ne this]

theorem rho_wf {a : List Nat} (h : WF a) : WF (rhoL a) := wf_mapRange _ fun i _ => rotl_lt (h.2 i)
theorem pi_wf {a : List Nat} (h : WF a) : WF (piL a) := wf_mapRange _ fun _ _ => h.2 _
theorem chi_wf {a : List Nat} (h : WF a) : WF (chiL a) :=
  wf_mapRange _ fun _ _ => Nat.xor_lt_two_pow (h.2 _) (Nat.and_lt_two_pow _ (h.2 _))
theorem iota_wf {a : List Nat} (h : WF a) {rc : Nat} (hr : rc < 2 ^ 64) : WF (iotaL rc a) := by
  refine ⟨by simp [iotaL, h.1], fun i => ?_⟩
  by_cases h0 : i = 0
  · subst i; simpa [iotaL, List.getD, h.1] using Nat.xor_lt_two_pow (h.2 0) hr
  · simpa [iotaL, List.getD, List.getElem?_set_ne (Ne.symm h0)] using h.2 i

theorem round_spec {a : List Nat} (h : WF a) {ir : Nat} (hr : ir < 24) :
    WF (Keccak.round a (roundConsts.getD ir 0)) ∧
      bits (Keccak.round a (roundConsts.getD ir 0)) = Ref.rnd ir (bits a) := by
  have hc := chi_wf (pi_wf (rho_wf (theta_wf h)))
  rw [round_steps]
  exact ⟨iota_wf hc ((by decide : ∀ ir < 24, roundConsts.getD ir 0 < 2 ^ 64) ir hr), by
    rw [iota_spec hc hr, chi_spec (pi_wf (rho_wf (theta_wf h))), pi_spec, rho_spec (theta_wf h),
      theta_spec h, Ref.rnd]⟩

theorem permute_spec {a : List Nat} (h : WF a) : WF (Keccak.permute a) ∧
    bits (Keccak.permute a) = (List.range 24).foldl (fun A ir => Ref.rnd ir A) (bits a) := by
  have key : ∀ n ≤ 24, ∀ s, s = (List.range n).foldl
      (fun a ir => Keccak.round a (roundConsts.getD ir 0)) a →
      WF s ∧ bits s = (List.range n).foldl (fun A ir => Ref.rnd ir A) (bits a) := by
    intro n
    induction n with
    | zero => intro _ s hs; subst hs; exact ⟨h, rfl⟩
    | succ n ih =>
      intro hn s hs
      obtain ⟨w, b⟩ := ih (by omega) _ rfl
      rw [List.range_succ, List.foldl_append] at hs ⊢
      subst hs
      obtain ⟨w', b'⟩ := round_spec w (ir := n) (by omega)
      exact ⟨w', by rw [List.foldl_cons, List.foldl_nil, b', b]; rfl⟩
  exact key 24 (Nat.le_refl _) _ rfl

/-! ## bijection -/

/-- The parity of a column. -/
def parity (A : State) (x : Fin 5) (z : Fin 64) : Bool :=
  A x 0 z ^^ A x 1 z ^^ A x 2 z ^^ A x 3 z ^^ A x 4 z

/-- θ with its two column shifts as parameters: `theta = thetaBy 1 1`. -/
def thetaBy (a : Fin 5) (b : Fin 64) (A : State) : State := fun x y z =>
  A x y z ^^ (parity A (x - a) z ^^ parity A (x + a) (z - b))

theorem parity_thetaBy (a : Fin 5) (b : Fin 64) (A : State) (x : Fin 5) (z : Fin 64) :
    parity (thetaBy a b A) x z =
      (parity A x z ^^ (parity A (x - a) z ^^ parity A (x + a) (z - b))) := by
  have h : ∀ a b c d e s : Bool, ((a ^^ s) ^^ (b ^^ s) ^^ (c ^^ s) ^^ (d ^^ s) ^^ (e ^^ s)) =
      ((a ^^ b ^^ c ^^ d ^^ e) ^^ s) := by decide
  exact h ..

theorem thetaBy_twice (a : Fin 5) (b : Fin 64) (A : State) :
    thetaBy a b (thetaBy a b A) = thetaBy (a + a) (b + b) A := by
  funext x y z
  have e1 : x - a - a = x - (a + a) := by grind
  have e2 : x + a + a = x + (a + a) := by grind
  have e3 : x - a + a = x := by grind
  have e4 : x + a - a = x := by grind
  have e5 : z - b - b = z - (b + b) := by grind
  have h : ∀ p q r s t u : Bool, ((p ^^ (q ^^ r)) ^^ ((q ^^ (t ^^ s)) ^^ (r ^^ (s ^^ u)))) =
      (p ^^ (t ^^ u)) := by decide
  rw [thetaBy, parity_thetaBy, parity_thetaBy, e1, e2, e3, e4, e5]
  exact h ..

theorem thetaBy_thrice (A : State) : thetaBy 4 0 (thetaBy 4 0 (thetaBy 4 0 A)) = A := by
  rw [thetaBy_twice]
  funext x y z
  have h0 : z - 0 = z := by grind
  rw [thetaBy, parity_thetaBy, parity_thetaBy, thetaBy]
  match x with
  | 0 | 1 | 2 | 3 | 4 =>
    simp only [Fin.reduceAdd, Fin.reduceSub, h0]
    generalize A _ y z = p, parity A 0 z = q, parity A 1 z = r, parity A 2 z = s,
      parity A 3 z = t, parity A 4 z = u
    revert p q r s t u; decide

theorem theta_bijective : Function.Injective Ref.theta ∧ Function.Surjective Ref.theta := by
  have h1 (A) : Ref.theta (Ref.theta A) = thetaBy 2 2 A := thetaBy_twice 1 1 A
  have h2 := thetaBy_twice 2 2
  have h4 := thetaBy_twice 4 4
  have h8 := thetaBy_twice 3 8
  have h16 := thetaBy_twice 1 16
  have h32 := thetaBy_twice 2 32
  constructor
  · intro A B h
    have e : ∀ A, thetaBy 4 0 (thetaBy 4 0 (thetaBy 2 32 (thetaBy 1 16 (thetaBy 3 8 (thetaBy 4 4
        (thetaBy 2 2 (Ref.theta (Ref.theta A)))))))) = A := fun A => by
      rw [h1, h2]; erw [h4, h8, h16, h32, thetaBy_thrice]
    rw [← e A, ← e B, h]
  · intro B
    exact ⟨Ref.theta (thetaBy 2 2 (thetaBy 4 4 (thetaBy 3 8 (thetaBy 1 16 (thetaBy 2 32
      (thetaBy 4 0 (thetaBy 4 0 B))))))), by
      rw [h1, h2]; erw [h4, h8, h16, h32, thetaBy_thrice]⟩

theorem bijective_of_inverse {f : State → State} (g : State → State) (l : ∀ A, g (f A) = A)
    (r : ∀ A, f (g A) = A) : Function.Injective f ∧ Function.Surjective f :=
  ⟨fun A B h => by rw [← l A, ← l B, h], fun B => ⟨g B, r B⟩⟩

theorem rho_bijective : Function.Injective Ref.rho ∧ Function.Surjective Ref.rho := by
  refine bijective_of_inverse
    (fun A x y z => A x y (z + Fin.ofNat 64 (rotations.getD (x + 5 * y) 0))) ?_ ?_ <;>
  · intro A; funext x y z
    simp only [rho_closed]
    congr 1; grind

theorem pi_bijective : Function.Injective Ref.pi ∧ Function.Surjective Ref.pi := by
  refine bijective_of_inverse (fun A x y z => A y (2 * (x - y)) z) ?_ ?_ <;>
  · intro A; funext x y z
    simp only [Ref.pi]
    congr 1 <;> revert x y <;> decide

theorem chi_bijective : Function.Injective Ref.chi ∧ Function.Surjective Ref.chi := by
  refine bijective_of_inverse (fun A x y z => A x y z ^^ (!A (x + 1) y z &&
    (A (x + 2) y z ^^ (!A (x + 3) y z && A (x + 4) y z)))) ?_ ?_ <;>
  · intro A; funext x y z
    match x with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [Ref.chi, Fin.reduceAdd]
      generalize A 0 y z = a, A 1 y z = b, A 2 y z = c, A 3 y z = d, A 4 y z = e
      revert a b c d e
      decide

theorem iota_bijective (ir : Nat) :
    Function.Injective (Ref.iota ir) ∧ Function.Surjective (Ref.iota ir) := by
  refine bijective_of_inverse (Ref.iota ir) ?_ ?_ <;>
  · intro A; funext x y z
    simp only [Ref.iota]
    split <;> simp

theorem rnd_bijective (ir : Nat) :
    Function.Injective (Ref.rnd ir) ∧ Function.Surjective (Ref.rnd ir) := by
  constructor
  · intro A B h
    exact theta_bijective.1 (rho_bijective.1 (pi_bijective.1 (chi_bijective.1
      ((iota_bijective ir).1 h))))
  · intro E
    obtain ⟨D, rfl⟩ := (iota_bijective ir).2 E
    obtain ⟨C, rfl⟩ := chi_bijective.2 D
    obtain ⟨B, rfl⟩ := pi_bijective.2 C
    obtain ⟨A, rfl⟩ := rho_bijective.2 B
    obtain ⟨S, rfl⟩ := theta_bijective.2 A
    exact ⟨S, rfl⟩

/-! ## strings -/

theorem getD_flatMap {α β : Type} (f : α → List β) (c : Nat) (d : β) (hc : 0 < c) :
    ∀ (l : List α) (k : Nat) (_ : ∀ a ∈ l, (f a).length = c),
      (l.flatMap f).getD k d = (l[k / c]?.map fun a => (f a).getD (k % c) d).getD d
  | [], k, _ => by simp
  | a :: l, k, h => by
    have ha := h a (List.mem_cons_self ..)
    simp only [List.flatMap_cons, List.getD_eq_getElem?_getD]
    by_cases hk : k < c
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
      simp
    · have ih := getD_flatMap f c d hc l (k - c) fun b hb => h b (List.mem_cons_of_mem a hb)
      simp only [List.getD_eq_getElem?_getD] at ih
      have e1 : k / c = (k - c) / c + 1 := Nat.div_eq_sub_div hc (Nat.le_of_not_lt hk)
      have e2 : k % c = (k - c) % c := Nat.mod_eq_sub_mod (Nat.le_of_not_lt hk)
      rw [List.getElem?_append_right (by omega), ha, ih, e1, e2]
      simp

theorem toString_getD (A : State) (x y : Fin 5) (z : Fin 64) :
    (Ref.toString A).getD (64 * (5 * y + x) + z) false = A x y z := by
  have hy : (64 * (5 * y.val + x.val) + z.val) / 320 = y := by omega
  have hx : (64 * (5 * y.val + x.val) + z.val) % 320 / 64 = x := by omega
  have hz : (64 * (5 * y.val + x.val) + z.val) % 320 % 64 = z := by omega
  rw [Ref.toString, getD_flatMap _ 320 _ (by decide) _ _ (by simp; intros; rfl), hy]
  simp only [Fin.is_lt, List.getElem?_eq_getElem, List.length_finRange, List.getElem_finRange,
    Option.map_some, Option.getD_some]
  rw [getD_flatMap _ 64 _ (by decide) _ _ (by simp), hx, hz]
  simp

theorem toString_length (A : State) : (Ref.toString A).length = 1600 := by
  simp [Ref.toString]; rfl

theorem ofString_toString (A : State) : Ref.ofString (Ref.toString A) = A := by
  funext x y z; exact toString_getD A x y z

theorem bitsOf_getD (M : List UInt8) (k : Nat) :
    (bitsOf M).getD k false = (M.getD (k / 8) 0).toNat.testBit (k % 8) := by
  rw [bitsOf, getD_flatMap _ 8 _ (by decide) _ _ (by simp), List.getD_eq_getElem?_getD]
  cases M[k / 8]? with
  | none => simp
  | some b => simp [Nat.mod_lt]

theorem bitsOf_length (M : List UInt8) : (bitsOf M).length = 8 * M.length := by
  induction M with
  | nil => rfl
  | cons b M ih => simp only [bitsOf, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; omega

theorem bitsOf_append (M N : List UInt8) : bitsOf (M ++ N) = bitsOf M ++ bitsOf N :=
  List.flatMap_append

theorem laneOf_testBit : ∀ (M : List UInt8) (k : Nat),
    (laneOf (M.map UInt8.toNat)).testBit k = (bitsOf M).getD k false
  | [], k => by simp [laneOf, bitsOf]
  | b :: M, k => by
    have ih := laneOf_testBit M (k - 8)
    rw [bitsOf_getD] at ih ⊢
    have e : laneOf ((b :: M).map UInt8.toNat) = (laneOf (M.map UInt8.toNat) <<< 8) ||| b.toNat := rfl
    rw [e, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    by_cases hk : k < 8
    · simp [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.not_le.2 hk]
    · have hb : b.toNat.testBit k = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k)))
      have e1 : k / 8 = (k - 8) / 8 + 1 := by omega
      have e2 : k % 8 = (k - 8) % 8 := by omega
      simp [hb, e1, e2, Nat.not_lt.1 hk]

theorem bitsOf_drop (M : List UInt8) (n : Nat) : (bitsOf M).drop (8 * n) = bitsOf (M.drop n) := by
  by_cases h : n ≤ M.length
  · conv => lhs; rw [← List.take_append_drop n M, bitsOf_append]
    exact List.drop_left' (by rw [bitsOf_length, List.length_take, Nat.min_eq_left h])
  · rw [List.drop_eq_nil_of_le (by rw [bitsOf_length]; omega), List.drop_eq_nil_of_le (by omega)]; rfl

theorem bitsOf_take (M : List UInt8) (n : Nat) : (bitsOf M).take (8 * n) = bitsOf (M.take n) := by
  by_cases h : n ≤ M.length
  · conv => lhs; rw [← List.take_append_drop n M, bitsOf_append]
    exact List.take_left' (by rw [bitsOf_length, List.length_take, Nat.min_eq_left h])
  · rw [List.take_of_length_le (by rw [bitsOf_length]; omega), List.take_of_length_le (by omega)]

theorem laneOf_lt {M : List UInt8} (h : M.length ≤ 8) : laneOf (M.map UInt8.toNat) < 2 ^ 64 := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rw [laneOf_testBit, bitsOf_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

/-- The state the implementation hands to the permutation after XORing in one block. -/
def xorBlock (st blk : List Nat) : List Nat :=
  let lanes : List Nat := (List.range 17).map fun i => laneOf ((blk.drop (8 * i)).take 8)
  (List.range 25).map fun i => st.getD i 0 ^^^ lanes.getD i 0

theorem block_lane (B : List UInt8) (hB : B.length = 136) (i : Nat) :
    ((List.range 17).map fun i => laneOf (((B.map UInt8.toNat).drop (8 * i)).take 8)).getD i 0 =
      laneOf (((B.drop (8 * i)).take 8).map UInt8.toNat) := by
  by_cases h : i < 17
  · rw [getD_mapRange _ _ _ _ h, List.map_take, List.map_drop]
  · rw [List.drop_eq_nil_of_le (by omega)]; simp [List.getD, h, laneOf]

theorem xorBlock_spec {st : List Nat} (h : WF st) (B : List UInt8) (hB : B.length = 136) :
    WF (xorBlock st (B.map UInt8.toNat)) ∧
      bits (xorBlock st (B.map UInt8.toNat)) = Ref.ofString
        (List.zipWith xor (Ref.toString (bits st)) (bitsOf B ++ List.replicate 512 false)) := by
  simp only [xorBlock, block_lane B hB]
  refine ⟨wf_mapRange _ fun i _ => Nat.xor_lt_two_pow (h.2 i) (laneOf_lt (List.length_take_le ..)), ?_⟩
  funext x y z
  have hk : 64 * (5 * y.val + x.val) + z.val < 1600 := by omega
  have e : (List.zipWith xor (Ref.toString (bits st)) (bitsOf B ++ List.replicate 512 false)).getD
      (64 * (5 * y.val + x.val) + z.val) false =
      ((Ref.toString (bits st)).getD (64 * (5 * y.val + x.val) + z.val) false ^^
        (bitsOf B).getD (64 * (5 * y.val + x.val) + z.val) false) := by
    have l1 := toString_length (bits st)
    have l2 := bitsOf_length B
    generalize 64 * (5 * y.val + x.val) + z.val = k at hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
    rw [List.getElem?_eq_getElem (by omega : k < (Ref.toString (bits st)).length)]
    by_cases hb : k < (bitsOf B).length
    · rw [List.getElem?_append_left hb, List.getElem?_eq_getElem hb]; rfl
    · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (Nat.le_of_not_lt hb),
        List.getElem?_replicate, if_pos (by omega)]; rfl
  rw [Ref.ofString, e, toString_getD]
  simp only [bits]
  rw [getD_mapRange _ _ _ _ (lane_lt x y), Nat.testBit_xor, laneOf_testBit, bitsOf_getD, bitsOf_getD]
  have e1 : (64 * (5 * y.val + x.val) + z.val) / 8 = 8 * (x.val + 5 * y.val) + z.val / 8 := by omega
  have e2 : (64 * (5 * y.val + x.val) + z.val) % 8 = z.val % 8 := by omega
  have e3 : z.val / 8 < 8 := by omega
  rw [e1, e2]
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, e3]

/-- The implementation absorbs one whole block, then the rest. -/
theorem absorb_block (n : Nat) (st : List Nat) (M : List UInt8) (h : 0 < M.length) :
    Keccak.absorb (n + 1) st (M.map UInt8.toNat) = Keccak.absorb n
      (Keccak.permute (xorBlock st ((M.take 136).map UInt8.toNat))) ((M.drop 136).map UInt8.toNat) := by
  match M, h with
  | _ :: _, _ => rw [Keccak.absorb, List.map_take, List.map_drop]; rfl

theorem absorb_spec : ∀ (n : Nat) (st : List Nat) (M : List UInt8), WF st → M.length = 136 * n →
    WF (Keccak.absorb n st (M.map UInt8.toNat)) ∧
      Ref.toString (bits (Keccak.absorb n st (M.map UInt8.toNat))) =
        (List.range n).foldl (Ref.absorbBlock (bitsOf M)) (Ref.toString (bits st))
  | 0, st, M, h, _ => ⟨h, rfl⟩
  | n + 1, st, M, h, hM => by
    obtain ⟨w, b⟩ := xorBlock_spec h (M.take 136) (by rw [List.length_take]; omega)
    obtain ⟨w', b'⟩ := permute_spec w
    obtain ⟨w'', b''⟩ := absorb_spec n _ (M.drop 136) w' (by rw [List.length_drop]; omega)
    rw [absorb_block n st M (by omega)]
    refine ⟨w'', ?_⟩
    have e0 : Ref.absorbBlock (bitsOf M) (Ref.toString (bits st)) 0 =
        Ref.toString (bits (Keccak.permute (xorBlock st ((M.take 136).map UInt8.toNat)))) := by
      rw [b', b, Ref.absorbBlock, Ref.keccakF, ← bitsOf_take]; rfl
    have es : ∀ S i, Ref.absorbBlock (bitsOf M) S (i + 1) = Ref.absorbBlock (bitsOf (M.drop 136)) S i := by
      intro S i
      rw [Ref.absorbBlock, Ref.absorbBlock, ← bitsOf_drop, List.drop_drop]
      congr 6; omega
    rw [b'', List.range_succ_eq_map, List.foldl_cons, List.foldl_map, e0]
    simp only [es]

/-- pad10*1 in bytes, for a message of `L` bytes: `0x01`, zeros, `0x80`, or the single byte `0x81`. -/
def padBytes (L : Nat) : List UInt8 :=
  if 136 - L % 136 = 1 then [0x81] else [0x01] ++ List.replicate (136 - L % 136 - 2) 0 ++ [0x80]

theorem bitsOf_zeros : ∀ k, bitsOf (List.replicate k 0) = List.replicate (8 * k) false
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, show 8 * (k + 1) = 8 + 8 * k by omega, ← List.replicate_append_replicate,
      ← bitsOf_zeros k]; rfl

theorem pad_spec (L : Nat) : bitsOf (padBytes L) = Ref.pad10star1 1088 (8 * L) := by
  unfold padBytes Ref.pad10star1
  split
  · have e : ((-((8 * L : Nat) : Int) - 2) % (1088 : Nat)).toNat = 6 := by omega
    rw [e]; decide
  · have e : ((-((8 * L : Nat) : Int) - 2) % (1088 : Nat)).toNat = 7 + (8 * (136 - L % 136 - 2) + 7) := by
      omega
    have e1 : bitsOf [0x01] = [true] ++ List.replicate 7 false := by decide
    have e2 : bitsOf [0x80] = List.replicate 7 false ++ [true] := by decide
    simp only [e, bitsOf_append, bitsOf_zeros, e1, e2, List.append_assoc,
      ← List.replicate_append_replicate]

theorem padBytes_length (L : Nat) : (padBytes L).length = 136 - L % 136 := by
  unfold padBytes; split
  · simp [*]
  · simp; omega

theorem padded_length (M : List UInt8) :
    (M ++ padBytes M.length).length = 136 * (M.length / 136 + 1) := by
  rw [List.length_append, padBytes_length]; omega

def squeezeL (st : List Nat) : List Nat :=
  ((st.take 4).map fun w => (List.range 8).map fun j => (w >>> (8 * j)) % 256).flatten

theorem squeeze_eq {st : List Nat} (h : 4 ≤ st.length) :
    squeezeL st = (List.range 32).map fun i => (st.getD (i / 8) 0 >>> (8 * (i % 8))) % 256 := by
  match st, h with
  | a :: b :: c :: d :: r, _ => rfl

theorem byte_sum : ∀ n < 256, ((List.range 8).map fun j => 2 ^ j * (n.testBit j).toNat).sum = n := by
  decide +kernel

theorem squeeze_spec {st : List Nat} (h : WF st) :
    squeezeL st =
      (Ref.bytesOf (((Ref.toString (bits st)).take 1088).take 256)).map UInt8.toNat := by
  rw [squeeze_eq (by rw [h.1]; decide), Ref.bytesOf, List.take_take, List.map_map, List.length_take,
    toString_length]
  refine List.map_congr_left fun i hi => ?_
  have hi : i < 32 := List.mem_range.1 hi
  have hb : (st.getD (i / 8) 0 >>> (8 * (i % 8))) % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [Function.comp, ← byte_sum _ hb]
  have e : ((List.range 8).map fun j => 2 ^ j * ((((Ref.toString (bits st)).take (min 256 1088)).getD
      (8 * i + j) false).toNat)) = (List.range 8).map fun j =>
        2 ^ j * (((st.getD (i / 8) 0 >>> (8 * (i % 8))) % 256).testBit j).toNat := by
    refine List.map_congr_left fun j hj => ?_
    have hj : j < 8 := List.mem_range.1 hj
    have t := toString_getD (bits st) ⟨i / 8, by omega⟩ 0 ⟨8 * (i % 8) + j, by omega⟩
    have k : 64 * (5 * (0 : Fin 5).val + i / 8) + (8 * (i % 8) + j) = 8 * i + j := by
      simp; omega
    simp only [k] at t
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega),
      ← List.getD_eq_getElem?_getD, t, (by decide : 256 = 2 ^ 8), Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
    simp [bits, hj]
  rw [e, byte_sum _ hb, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb]

theorem zero_lane (i : Nat) : (List.replicate 25 0).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

theorem zero_wf : WF (List.replicate 25 0) := ⟨rfl, fun i => by rw [zero_lane]; decide⟩

theorem bits_injective {a b : List Nat} (ha : WF a) (hb : WF b) (h : bits a = bits b) : a = b := by
  refine List.ext_getElem (ha.1.trans hb.1.symm) fun i h1 h2 => ?_
  have hi : i < 25 := ha.1 ▸ h1
  have g : a.getD i 0 = b.getD i 0 := Nat.eq_of_testBit_eq fun z => by
    by_cases hz : z < 64
    · have := congrFun (congrFun (congrFun h ⟨i % 5, by omega⟩) ⟨i / 5, by omega⟩) ⟨z, hz⟩
      simpa only [bits, Nat.mod_add_div] using this
    · have hp : 2 ^ 64 ≤ 2 ^ z := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (ha.2 i) hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hb.2 i) hp)]
  simpa [List.getD, h1, h2] using g

theorem bits_surjective (A : State) : ∃ a, WF a ∧ bits a = A := by
  let w (i : Nat) : Nat := (BitVec.ofBoolListLE ((List.finRange 64).map
    (A (Fin.ofNat 5 i) (Fin.ofNat 5 (i / 5))))).toNat
  refine ⟨(List.range 25).map w, wf_mapRange _ fun i _ => ?_, ?_⟩
  · exact Nat.lt_of_lt_of_eq (BitVec.isLt _) (by simp)
  · funext x y z
    have e1 : Fin.ofNat 5 (x + 5 * y) = x := Fin.ext (lane_mod x y)
    have e2 : Fin.ofNat 5 ((x + 5 * y) / 5) = y := Fin.ext (by rw [lane_div]; exact Nat.mod_eq_of_lt y.2)
    simp only [bits]
    rw [getD_mapRange _ _ _ _ (lane_lt x y)]
    simp only [w, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE, e1, e2]
    simp

theorem round_bijective {ir : Nat} (hr : ir < 24) (b : List Nat) (hb : WF b) :
    ∃ a, (WF a ∧ Keccak.round a (roundConsts.getD ir 0) = b) ∧
      ∀ a', WF a' ∧ Keccak.round a' (roundConsts.getD ir 0) = b → a' = a := by
  obtain ⟨A, hA⟩ := (rnd_bijective ir).2 (bits b)
  obtain ⟨a, ha, rfl⟩ := bits_surjective A
  obtain ⟨w, e⟩ := round_spec ha hr
  refine ⟨a, ⟨ha, bits_injective w hb (e.trans hA)⟩, fun a' ⟨ha', e'⟩ => bits_injective ha' ha ?_⟩
  exact (rnd_bijective ir).1 (by rw [← (round_spec ha' hr).2, e', hA])

/-! ## The laws a caller uses -/

/-- The implementation is the squeeze of the absorbed padded message, a whole number of blocks. -/
theorem keccak256_blocks (M : List UInt8) :
    Keccak.keccak256 (M.map UInt8.toNat) = squeezeL (Keccak.absorb (M.length / 136 + 1)
      (List.replicate 25 0) ((M ++ padBytes M.length).map UInt8.toNat)) := by
  have hp : (if 136 - (M.map UInt8.toNat).length % 136 = 1 then [1 ||| 0x80] else
      [1] ++ List.replicate (136 - (M.map UInt8.toNat).length % 136 - 2) 0 ++ [0x80]) =
      (padBytes M.length).map UInt8.toNat := by
    rw [List.length_map, padBytes]; split <;> simp
  have hd : ((M ++ padBytes M.length).map UInt8.toNat).length / 136 = M.length / 136 + 1 := by
    rw [List.length_map, padded_length]; omega
  simp only [Keccak.keccak256, Keccak.sponge]
  rw [hp, ← List.map_append, hd]; rfl

/-- **The implementation is FIPS 202's Keccak-256** on every byte string, of any length. -/
theorem keccak256_spec (M : List UInt8) :
    Keccak.keccak256 (M.map UInt8.toNat) = (Ref.keccak256 M).map UInt8.toNat := by
  obtain ⟨w, b⟩ := absorb_spec _ _ (M ++ padBytes M.length) zero_wf (padded_length M)
  have hz : Ref.toString (bits (List.replicate 25 0)) = List.replicate 1600 false := by
    have : bits (List.replicate 25 0) = fun _ _ _ => false := by
      funext x y z; simp only [bits, zero_lane, Nat.zero_testBit]
    rw [this]; decide +kernel
  have hn : 8 * (136 * (M.length / 136 + 1)) / 1088 = M.length / 136 + 1 := by omega
  rw [keccak256_blocks, squeeze_spec w, b, Ref.keccak256, Ref.sponge, bitsOf_length, ← pad_spec,
    ← bitsOf_append, bitsOf_length, padded_length, hz, hn]

/-- The hash has 32 bytes, whatever the input's length. -/
theorem keccak256_length (M : List UInt8) :
    (Keccak.keccak256 (M.map UInt8.toNat)).length = 32 := by
  have w := (absorb_spec _ _ (M ++ padBytes M.length) zero_wf (padded_length M)).1
  rw [keccak256_blocks, squeeze_eq (by rw [w.1]; decide), List.length_map, List.length_range]

/-- The word the EVM's `KECCAK256` and the source semantics share (`Roadmap.Evm.Fixed.keccak`) is
the reference's 32 bytes, big-endian. -/
theorem keccakWord_spec (M : List UInt8) :
    Roadmap.Evm.keccakWord M = Keccak.ofBytes ((Ref.keccak256 M).map UInt8.toNat) := by
  have h := Storage.ofBytes_lt (Storage.keccak256_bytes (M.map UInt8.toNat)).1
  rw [keccak256_length, (by decide : 256 ^ 32 = 2 ^ 256)] at h
  rw [← keccak256_spec]; exact Nat.mod_eq_of_lt h

/-! ## Boundary controls

The digests were computed with an independent tool, PyCryptodome's `Crypto.Hash.keccak`
(`digest_bits=256`); the kernel evaluates the implementation and `keccak256_spec` carries the value to the reference. -/

/-- The 32 big-endian bytes of `n`. -/
def hex (n : Nat) : List UInt8 := (List.range 32).map fun i => UInt8.ofNat (n >>> (8 * (31 - i)))

theorem ref_vector {M : List UInt8} {n : Nat}
    (h : Keccak.keccak256 (M.map UInt8.toNat) = (hex n).map UInt8.toNat) : Ref.keccak256 M = hex n :=
  List.map_inj_right (fun _ _ => UInt8.toNat_inj.1) |>.1 ((keccak256_spec M).symm.trans h)

/-- Empty input. -/
example : Ref.keccak256 [] =
    hex 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470 :=
  ref_vector (by decide +kernel)

/-- Short input, one zero byte. -/
theorem ref_zero : Ref.keccak256 [0] =
    hex 0xbc36789e7a1e281436464229828f817d6612f7b477d66591ff96a9e064bcc98a :=
  ref_vector (by decide +kernel)

/-- One byte short of a block: the padding is the single byte `0x81`. -/
example : padBytes 135 = [0x81] ∧ Ref.keccak256 (List.replicate 135 97) =
    hex 0x34367dc248bbd832f4e3e69dfaac2f92638bd0bbd18f2912ba4ef454919cf446 :=
  ⟨by decide, ref_vector (by decide +kernel)⟩

/-- A full block: the padding is a second block. -/
example : (padBytes 136).length = 136 ∧ Ref.keccak256 (List.replicate 136 97) =
    hex 0xa6c4d403279fe3e0af03729caada8374b5ca54d8065329a3ebcaeb4b60aa386e :=
  ⟨padBytes_length 136, ref_vector (by decide +kernel)⟩

/-- No overlong input: FIPS 202 bounds no length, unlike SHA-256's `2^64` bits. -/
example : (Keccak.keccak256 ((List.replicate (2 ^ 64) 0).map UInt8.toNat)).length = 32 :=
  keccak256_length _

/-- An excluded input: `512` is no byte, and it does not hash as `512 % 256 = 0`. -/
example : Keccak.keccak256 [512] ≠ Keccak.keccak256 [0] := by
  rw [show [0] = [(0 : UInt8)].map UInt8.toNat from rfl, keccak256_spec, ref_zero]
  decide +kernel

/-- The Yellow Paper's gas of `KECCAK256` on `size` bytes at offset `0` of an empty memory: `30`,
`6` a word, and the memory's expansion.  The hash is an opcode, not a precompile: it has no
address and never fails, so gas alone bounds its input.  The repository models no opcode gas; this
is the schedule's formula, tied to no machine. -/
def opcodeGas (size : Nat) : Nat :=
  let w := (size + 31) / 32
  30 + 6 * w + (3 * w + w * w / 512)

example : opcodeGas 0 = 30 ∧ opcodeGas 1 = 39 ∧ opcodeGas 32 = 39 ∧ opcodeGas 33 = 48 := by decide

/-- Under Osaka's transaction gas cap (EIP-7825) no transaction hashes more than 2892992 bytes at
once. -/
theorem opcodeGas_cap (size : Nat) (h : ∀ cap ∈ Roadmap.Evm.osaka.txGasCap, opcodeGas size ≤ cap) :
    size ≤ 2892992 := by
  have h : opcodeGas size ≤ 2 ^ 24 := h _ rfl
  refine Nat.le_of_not_lt fun hs => ?_
  have hw : 90407 ≤ (size + 31) / 32 := by omega
  have := Nat.mul_le_mul hw hw
  simp only [opcodeGas] at h
  omega

example : opcodeGas 2892992 ≤ 2 ^ 24 := by decide

/-! ## Axioms -/

/-- info: 'Solidity.KeccakSpec.keccak256_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keccak256_spec
/-- info: 'Solidity.KeccakSpec.round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms round_spec
/-- info: 'Solidity.KeccakSpec.absorb_block' depends on axioms: [propext] -/
#guard_msgs in #print axioms absorb_block
/-- info: 'Solidity.KeccakSpec.keccak256_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keccak256_length
/-- info: 'Solidity.KeccakSpec.round_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms round_bijective
/-- info: 'Solidity.KeccakSpec.opcodeGas_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms opcodeGas_cap

end Solidity.KeccakSpec
