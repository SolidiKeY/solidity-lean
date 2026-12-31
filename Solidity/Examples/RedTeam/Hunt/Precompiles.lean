import Lean.Elab.Command
import Solidity.Precompiles.Osaka
import Solidity.Semantics.Nondeterminism.Fork

/-!
# Precompile hunt: malformed and extreme inputs

Attacks on `Solidity/Precompiles/`, judged by the published EIPs. **No attack succeeded.** A rule
that holds for every input is a theorem; one that needs curve arithmetic is a pinned run, whose
expected value follows from the EIP or from the Python reference `ref` written for
this hunt from the EIPs (not in the repository).

| Attack | EIP | Answer |
|---|---|---|
| Failure confused with empty success | 196, 197, 2537, 7951 | `output_length`, `empty_success` |
| Short input, surplus input | 152, 196, 197, 198, 2537, 4844 | `wrong_length`, `short_input`, `surplus_input`, `modexp_surplus` |
| Zero modulus, modulus one, wrong power | 198 | `powMod_eq`, `modexp_value`, `modexp_small_modulus` |
| Lengths at and past 1024 | 7823 | pins in `Modexp` |
| Long exponent with a zero head | 198, 7883 | `gas_zero_head`, `low_bits_differ` |
| Field element not below the modulus | 197, 2537, 7951 | `bnG2_not_canonical`, `blsG1_not_canonical`, `blsG2_not_canonical`, `blsFp_padding`, `key_refuses` |
| Out-of-range signature to `ecrecover` | none | `ecrecover_refuses` |
| Out-of-range signature, infinite or off-curve key | 7951 | `p256_refuses`, `key_refuses`, pin in `Signatures` |
| Sum at infinity, equal summands, x-coordinate past `n` | 7951 | pins in `Signatures` |
| Empty input | 196, 2537 | `bls_empty`, pin in `Curves` |
| Point off the curve or outside the subgroup, swapped coordinates | 197, 2537 | pins in `Curves` |
| Exceptional input of the map to G1 | 2537 | pin in `Curves` |
| Round count past the table | 152 | pin in `Curves` |
| Point encoding flags, proof at infinity | 4844 | `decompress_flags`, pins in `Kzg` |

No theorem here is about the group law, the pairing or a hash value: those are only run.

The World checks exercise the fork-specific stipend outcome (`World.stipend_outcomes`),
an empty success at the exact cost (`World.exact_gas`), nonempty returndata
(`World.identity_result`), and an affordable malformed input (`World.malformed_result`).
-/

namespace Solidity.HuntPrecompiles

open Solidity.Precompiles Solidity.Roadmap.Evm

/-! ## Failure and empty success -/
theorem sha256_length (d : Bytes) : ∀ o, sha256 d = some o → o.length = 32 := by
  rintro _ ⟨rfl⟩
  have block (h b) : (Hashes.shaBlock h b).length = 8 := by
    simp only [Hashes.shaBlock, List.length_map, List.length_range]
  have fold (l : List (List Nat)) (h : List Nat) (hh : h.length = 8) :
      (l.foldl Hashes.shaBlock h).length = 8 := by
    induction l generalizing h with
    | nil => exact hh
    | cons a l ih => exact ih _ (block h a)
  have flat (l : List Nat) : (l.map (Hashes.beBytes 4)).flatten.length = 4 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih, Hashes.beBytes, Nat.mul_add, Nat.add_comm]
  rw [List.length_map, Hashes.sha256, flat, fold _ _ rfl]

theorem encode_length (P : Pt Bn254.Fp) (Q : Pt Bls12381.Fp) (R : Pt Bls12381.F2) :
    (Bn254.encodeG1 P).length = 64 ∧ (Bls12381.encodeG1 Q).length = 128 ∧
      (Bls12381.encodeG2 R).length = 256 := by
  cases P <;> cases Q <;> cases R <;> simp only [Bn254.encodeG1, Bls12381.encodeG1,
    Bls12381.encodeG2, Bls12381.encodeFp, word, List.length_append, toBE_length, and_self]

/-- The output lengths the EIPs fix: EIP-196 and EIP-152 (64 bytes), EIP-197 (32), EIP-198 (the
declared modulus length), EIP-4844 (64), EIP-2537 (128, 256 or 32) and EIP-7951 (32 or none). -/
def OutputLength : Precompile → Bytes → Nat → Prop
  | .ecrecover, _, n | .p256Verify, _, n => n = 0 ∨ n = 32
  | .sha256, _, n | .ripemd160, _, n | .bnPairing, _, n | .blsPairing, _, n => n = 32
  | .identity, d, n => n = d.length
  | .modexp, d, n => n = Modexp.modLen d
  | .bnAdd, _, n | .bnMul, _, n | .blake2f, _, n | .pointEvaluation, _, n => n = 64
  | .blsG1Add, _, n | .blsG1Msm, _, n | .blsMapFpToG1, _, n => n = 128
  | .blsG2Add, _, n | .blsG2Msm, _, n | .blsMapFp2ToG2, _, n => n = 256

/-- No precompile returns an output of a wrong length. -/
theorem output_length (p : Precompile) (d o : Bytes) (h : Osaka.run p d = some o) :
    OutputLength p d o.length := by
  cases p <;> simp only [Osaka.run] at h <;> simp only [OutputLength]
  case ecrecover =>
    obtain rfl := Option.some.inj h
    split <;> simp only [word, toBE_length, List.length_nil, true_or, or_true]
  case sha256 => exact sha256_length d o h
  case ripemd160 => obtain rfl := Option.some.inj h; exact toBE_length ..
  case identity => obtain rfl := Option.some.inj h; rfl
  case modexp => exact Modexp.modexp_length h
  case blake2f => exact Blake2f.blake2f_length h
  case pointEvaluation =>
    rw [PointEval.pointEval_result h, List.length_append]; rfl
  case p256Verify =>
    have hw : (word 1).length = 32 := toBE_length ..
    unfold P256.p256Verify at h
    grind
  case bnAdd =>
    simp only [Bn254.add, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h; exact (encode_length _ .inf .inf).1
  case bnMul =>
    simp only [Bn254.mul, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h; exact (encode_length _ .inf .inf).1
  all_goals
    simp only [Bn254.pairing, Bls12381.pairing, Bls12381.g1Add, Bls12381.g2Add, Bls12381.g1Msm,
      Bls12381.g2Msm, Bls12381.mapFpToG1, Bls12381.mapFp2ToG2, Option.pure_def,
      Option.bind_eq_bind] at h
    split at h
    · cases h
    · simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, h⟩ := h
      first
        | obtain rfl := h
        | obtain ⟨_, _, rfl⟩ := h
      simp only [(encode_length .inf _ .inf).2.1, (encode_length .inf .inf _).2.2, word, toBE_length]

/-- An empty success comes only from the two signature checks (EIP-7951 for P-256), from the
identity of no bytes, and from a modulus declared empty (EIP-198). `Osaka.run_eq_none_iff` lists
the inputs that halt exceptionally instead. -/
theorem empty_success {p : Precompile} {d : Bytes} (h : Osaka.run p d = some []) :
    p = .ecrecover ∨ p = .p256Verify ∨ p = .identity ∧ d = [] ∨
      p = .modexp ∧ Modexp.modLen d = 0 := by
  have hl := output_length p d [] h
  cases p <;> simp only [OutputLength, List.length_nil] at hl
  case ecrecover => exact .inl rfl
  case p256Verify => exact .inr (.inl rfl)
  case identity => exact .inr (.inr (.inl ⟨rfl, List.eq_nil_of_length_eq_zero hl.symm⟩))
  case modexp => exact .inr (.inr (.inr ⟨rfl, hl.symm⟩))
  all_goals omega

/-! ## Short and surplus input -/
/-- Inputs of a fixed length or whole number of pairs: EIP-152, 4844, 197 and 2537. -/
theorem wrong_length (d : Bytes) :
    (d.length ≠ 213 → Blake2f.blake2f d = none) ∧ (d.length ≠ 192 → PointEval.pointEval d = none) ∧
      (d.length % 192 ≠ 0 → Bn254.pairing d = none) ∧
      (d.length ≠ 256 → Bls12381.g1Add d = none) ∧ (d.length ≠ 512 → Bls12381.g2Add d = none) ∧
      (d.length % 160 ≠ 0 → Bls12381.g1Msm d = none) ∧
      (d.length % 288 ≠ 0 → Bls12381.g2Msm d = none) ∧
      (d.length % 384 ≠ 0 → Bls12381.pairing d = none) ∧
      (d.length ≠ 64 → Bls12381.mapFpToG1 d = none) ∧
      (d.length ≠ 128 → Bls12381.mapFp2ToG2 d = none) := by
  simp +contextual only [Blake2f.blake2f_eq_none_iff, PointEval.pointEval_length,
    Bn254.pairing_eq_none_iff, Bls12381.g1Add_eq_none_iff, Bls12381.g2Add_eq_none_iff,
    Bls12381.g1Msm_eq_none_iff, Bls12381.g2Msm_eq_none_iff, Bls12381.pairing_eq_none_iff,
    Bls12381.mapFpToG1_eq_none_iff, Bls12381.mapFp2ToG2_eq_none_iff, ne_eq, not_false_eq_true,
    true_or, or_true, implies_true, and_self]

/-- Zero bytes after the input change no read. -/
theorem readPad_zeros (d : Bytes) (k start len : Nat) :
    readPad (d ++ List.replicate k 0) start len = readPad d start len := by
  apply List.ext_getElem
  · simp only [readPad_length]
  · intro i h _
    rw [readPad_length] at h
    simp only [readPad, List.getElem_append, List.getElem_replicate, List.length_map,
      List.length_take, List.length_drop, List.length_append, List.length_replicate,
      List.getElem_map, List.getElem_take, List.getElem_drop]
    split <;> split <;> try split
    all_goals first | rfl | omega

/-- Bytes after a read inside the input do not change it. -/
theorem readPad_surplus (d e : Bytes) {start len : Nat} (h : start + len ≤ d.length) :
    readPad (d ++ e) start len = readPad d start len := by
  unfold readPad
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length
    (by rw [List.length_drop]; omega)]

/-- EIP-196: a short input is "virtually padded with zeros at the end". EIP-198: it is "infinitely
right-padded with zero bytes". `ecrecover` does the same. -/
theorem short_input (d : Bytes) (k : Nat) :
    ecrecover (d ++ List.replicate k 0) = ecrecover d ∧
      Bn254.add (d ++ List.replicate k 0) = Bn254.add d ∧
      Bn254.mul (d ++ List.replicate k 0) = Bn254.mul d ∧
      Modexp.modexp (d ++ List.replicate k 0) = Modexp.modexp d := by
  simp only [ecrecover, Bn254.add, Bn254.mul, Modexp.modexp, Modexp.Malformed, Modexp.baseLen,
    Modexp.expLen, Modexp.modLen, readNat, readPad_zeros, and_self]

/-- EIP-196: "surplus bytes at the end are ignored". -/
theorem surplus_input (d e : Bytes) :
    (128 ≤ d.length → ecrecover (d ++ e) = ecrecover d) ∧
      (128 ≤ d.length → Bn254.add (d ++ e) = Bn254.add d) ∧
      (96 ≤ d.length → Bn254.mul (d ++ e) = Bn254.mul d) := by
  simp only [ecrecover, Bn254.add, Bn254.mul, readNat]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> repeat rw [readPad_surplus d e (by omega)]

/-- EIP-198: "excess data is ignored". -/
theorem modexp_surplus (d e : Bytes)
    (h : 96 + Modexp.baseLen d + Modexp.expLen d + Modexp.modLen d ≤ d.length) :
    Modexp.modexp (d ++ e) = Modexp.modexp d := by
  have word {s : Nat} (hs : s + 32 ≤ 96) : readNat (d ++ e) s 32 = readNat d s 32 := by
    simp only [readNat, readPad_surplus d e (start := s) (len := 32) (by omega)]
  simp only [Modexp.modexp, Modexp.Malformed, Modexp.baseLen, Modexp.expLen, Modexp.modLen,
    word (s := 0) (by decide), word (s := 32) (by decide), word (s := 64) (by decide)] at h ⊢
  simp only [readNat] at h ⊢
  repeat rw [readPad_surplus d e (by omega)]

/-! ## Modular exponentiation -/
namespace Modexp
open Solidity.Precompiles.Modexp

theorem powMod_go (m : Nat) : ∀ (k b e r : Nat), e < 2 ^ k → r % m = r →
    powMod.go m k b e r = r * b ^ e % m
  | 0, b, e, r, he, hr => by
    obtain rfl : e = 0 := by simpa using he
    simp only [powMod.go, Nat.pow_zero, Nat.mul_one, hr]
  | k + 1, b, e, r, he, hr => by
    unfold powMod.go
    by_cases h0 : e = 0
    · simp only [h0, if_true, Nat.pow_zero, Nat.mul_one, hr]
    · have hk : e / 2 < 2 ^ k := by rw [Nat.pow_succ] at he; omega
      have split : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
      by_cases h1 : e % 2 = 1
      · simp only [h0, h1, if_true, if_false]
        rw [powMod_go m k _ _ _ hk (Nat.mod_mod _ _), split, h1, Nat.pow_one, Nat.mul_mod,
          Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm b]
      · have h2 : e % 2 = 0 := by omega
        simp only [h0, h1, if_false]
        rw [powMod_go m k _ _ _ hk hr, split, h2, Nat.pow_zero, Nat.mul_one, Nat.mul_mod,
          ← Nat.pow_mod, ← Nat.mul_mod]

/-- Square and multiply computes the power, for every modulus. -/
theorem powMod_eq (b e m : Nat) : powMod b e m = b ^ e % m := by
  have he : e < 2 ^ bitLength e := by
    unfold bitLength
    by_cases h : e = 0
    · simp only [h, if_true]; exact Nat.one_pos
    · simp only [h, if_false]; exact Nat.lt_log2_self
  rw [powMod, powMod_go m _ _ _ _ he (Nat.mod_mod _ _), Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod,
    ← Nat.mul_mod, Nat.one_mul]

/-- EIP-198: the output is `(BASE**EXPONENT) % MODULUS` on as many bytes as the modulus. -/
theorem modexp_value {d : Bytes} (h : ¬Malformed d) :
    let mod := readNat d (96 + baseLen d + expLen d) (modLen d)
    modexp d = some (toBE (modLen d) (if mod = 0 then 0 else
      readNat d 96 (baseLen d) ^ readNat d (96 + baseLen d) (expLen d) % mod)) := by
  simp only [modexp, h, if_false, powMod_eq]

/-- A zero modulus gives zeros, not a failure; modulus one gives zeros too, also for `0 ^ 0`. -/
theorem modexp_small_modulus {d : Bytes} (h : ¬Malformed d)
    (hm : readNat d (96 + baseLen d + expLen d) (modLen d) = 0 ∨
      readNat d (96 + baseLen d + expLen d) (modLen d) = 1) :
    modexp d = some (toBE (modLen d) 0) := by
  rw [modexp_value h]
  rcases hm with hm | hm <;>
    simp only [hm, if_true, if_false, Nat.mod_one, Nat.one_ne_zero]

/-! EIP-7823: each length may be 1024 but not more. -/
#guard [[1024, 0, 1], [0, 1024, 1], [1, 1, 1024]].all fun l => (modexp (l.flatMap word)).isSome
#guard [[1025, 0, 0], [0, 1025, 0], [0, 0, 1025]].all fun l => (modexp (l.flatMap word)).isNone

/-- EIP-198: if the first 32 bytes of a long exponent are zero, its adjusted length is exactly the
length part. EIP-7883 makes the factor 16. -/
theorem gas_zero_head (e : Nat) (h : 32 < e) : iterations e 0 = 16 * (e - 32) := by
  simp only [iterations, bitLength, if_true]
  rw [if_neg (by omega)]
  omega

/-- The iteration count as the pseudocode of EIP-7883 spells it: `exponent & (2**256 - 1)` is the
last 32 bytes of a long exponent, where EIP-198 says the first 32. -/
def lowBitsIterations (e exp : Nat) : Nat :=
  max 1 (if e ≤ 32 then bitLength exp - 1 else 16 * (e - 32) + (bitLength (exp % 2 ^ 256) - 1))

/-- A 64-byte base, the 33-byte exponent 255 and an empty modulus. -/
def zeroHead : Bytes := word 64 ++ word 33 ++ word 0 ++ toBE 64 0 ++ toBE 33 255

/-- **The two readings differ**: 2048 gas or 2944. The model takes the first 32 bytes, as EIP-198
and the Osaka execution specification (`exp_head` in `modexp.py`) do; so this is an imprecision of
the EIP-7883 text, not a defect here. -/
theorem low_bits_differ : gas zeroHead = 2048 ∧
    complexity (baseLen zeroHead) (modLen zeroHead) *
      lowBitsIterations (expLen zeroHead) (readNat zeroHead 160 33) = 2944 := by decide +kernel
end Modexp

/-! ## Field elements not below the modulus -/
theorem ofBE_foldl (b : List Nat) (n : Nat) :
    b.foldl (fun n b => 256 * n + b) n = n * 256 ^ b.length + ofBE b := by
  induction b generalizing n with
  | nil => simp [ofBE, Hashes.ofBytes]
  | cons a b ih =>
    simp only [ofBE, Hashes.ofBytes, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, ih (256 * 0 + a), Nat.pow_succ]
    grind

theorem ofBE_append (a b : List Nat) : ofBE (a ++ b) = ofBE a * 256 ^ b.length + ofBE b := by
  rw [ofBE, Hashes.ofBytes, List.foldl_append]
  exact ofBE_foldl b _

/-- EIP-197: "An encoding value of `p` or larger is invalid", in each coordinate of a G2 point.
`Bn254.decodeG1_eq_none_iff` says it for G1. -/
theorem bnG2_not_canonical (b : List Nat) (i : Nat) (hi : i < 4)
    (h : Bn254.p ≤ ofBE ((b.drop (32 * i)).take 32)) : Bn254.decodeG2 b = none := by
  have bad {n : Nat} (hn : Bn254.p ≤ n) : Bn254.coord n = none := dif_neg (Nat.not_lt.mpr hn)
  have drop {α : Type} (o : Option α) : (o.bind fun _ => (none : Option Bn254.G2)) = none := by
    cases o <;> rfl
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals
    simp only [Nat.mul_zero, List.drop_zero, Nat.mul_one, Nat.reduceMul] at h
    simp only [Bn254.decodeG2, Option.bind_eq_bind, bad h, Option.bind_none, drop]

/-- EIP-2537: the integer of a coordinate "must be less than field modulus". -/
theorem blsG1_not_canonical (b : List Nat)
    (h : Bls12381.p ≤ ofBE (b.take 64) ∨ Bls12381.p ≤ ofBE ((b.drop 64).take 64)) :
    Bls12381.decodeG1 b = none := by
  simp only [← Bls12381.decodeFp_eq_none_iff] at h
  cases hx : Bls12381.decodeFp (b.take 64) <;>
    simp_all only [Bls12381.decodeG1, Option.bind_eq_bind, Option.bind_none, Option.bind_some,
      reduceCtorEq, false_or]

/-- EIP-2537: that the top 16 of the 64 bytes are zero "must be checked". -/
theorem blsFp_padding (top low : List Nat) (hl : low.length = 48) (h : ofBE top ≠ 0) :
    Bls12381.decodeFp (top ++ low) = none := by
  rw [Bls12381.decodeFp_eq_none_iff, ofBE_append, hl]
  have hp : Bls12381.p ≤ 256 ^ 48 := by decide +kernel
  have := Nat.mul_le_mul_right (256 ^ 48) (Nat.one_le_iff_ne_zero.mpr h)
  omega

/-- EIP-2537: a G2 point is refused when either of its two coordinate pairs is. By
`Bls12381.decodeFp2_eq_none_iff`, a pair is refused exactly when one of its coordinates is
`p` or more. -/
theorem blsG2_not_canonical (b : List Nat)
    (h : Bls12381.decodeFp2 (b.take 128) = none ∨
      Bls12381.decodeFp2 ((b.drop 128).take 128) = none) : Bls12381.decodeG2 b = none := by
  cases hx : Bls12381.decodeFp2 (b.take 128) <;>
    simp_all only [Bls12381.decodeG2, Option.bind_eq_bind, Option.bind_none, Option.bind_some,
      reduceCtorEq, false_or]

/-! ## Signatures -/
namespace Signatures

/-- `ecrecover` answers a parity word other than 27 or 28 (all 32 bytes count) and an `r` or `s`
outside `1 .. n - 1` with an empty success. -/
theorem ecrecover_refuses (d : Bytes)
    (h : readNat d 32 32 ≠ 27 ∧ readNat d 32 32 ≠ 28 ∨
      readNat d 64 32 = 0 ∨ Secp256k1.order ≤ readNat d 64 32 ∨
      readNat d 96 32 = 0 ∨ Secp256k1.order ≤ readNat d 96 32) : ecrecover d = some [] := by
  have hn : Secp256k1.recoverPoint (readNat d 0 32) (readNat d 32 32) (readNat d 64 32)
      (readNat d 96 32) = none := by
    unfold Secp256k1.recoverPoint
    rw [if_pos (by simp; omega)]
    rfl
  simp only [ecrecover, Secp256k1.recover, hn, Option.map_none]

/-- EIP-7951, checks 1 and 2, and 3 to 5 through `decodeKey`: each refusal is an empty success. -/
theorem p256_refuses (d : Bytes)
    (h : d.length ≠ 160 ∨ readNat d 32 32 = 0 ∨ P256.n ≤ readNat d 32 32 ∨
      readNat d 64 32 = 0 ∨ P256.n ≤ readNat d 64 32 ∨
      P256.decodeKey (readNat d 96 32) (readNat d 128 32) = none) :
    P256.p256Verify d = some [] := by
  simp only [P256.p256Verify]
  by_cases hl : d.length = 160
  · by_cases hr : readNat d 32 32 = 0 ∨ P256.n ≤ readNat d 32 32 ∨
        readNat d 64 32 = 0 ∨ P256.n ≤ readNat d 64 32
    · simp only [hr, if_true, ite_self]
    · have hk : P256.decodeKey (readNat d 96 32) (readNat d 128 32) = none := by
        simp only [not_or] at hr
        simpa only [hl, hr, ne_eq, not_true_eq_false, false_or] using h
      simp only [hr, hk, ite_self]
  · simp only [ne_eq, hl, not_false_eq_true, if_true]

/-- EIP-7951, checks 3 and 5: a key coordinate not below `p`, and the key `(0, 0)`. -/
theorem key_refuses {qx qy : Nat} (h : P256.p ≤ qx ∨ P256.p ≤ qy ∨ qx = 0 ∧ qy = 0) :
    P256.decodeKey qx qy = none := by
  unfold P256.decodeKey
  split <;> try rfl
  split <;> try rfl
  exact dif_neg fun hk => by omega

/-! EIP-7951, check 4: a key off the curve. -/
#guard (P256.decodeKey 1 1).isNone

/-- A call to `P256VERIFY` with the generator as key. -/
def byGenerator (h r s : Nat) : Bytes := [h, r, s,
  0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
  0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5].flatMap word

/-- The x-coordinate of twice the generator, modulo `n`. -/
def r₂ : Nat := 56515219790691171413109057904011688695424810155802929973526481321309856242040
/-! EIP-7951. With `h = r = s` the two summands are both `G`, so the sum needs the doubling branch
and the signature is valid. With `h = n - r` the sum is infinity and the answer is empty. A hash
of zero is allowed, and so is one not below `n`, with the same answer. In the last run the sum has
x-coordinate `n + 3`, which must be compared with `r = 3` modulo `n`. -/
#guard P256.p256Verify (byGenerator r₂ r₂ r₂) == some (word 1)
#guard P256.p256Verify (byGenerator (P256.n - r₂) r₂ 5) == some []
#guard [0, P256.n].all fun h => P256.p256Verify (byGenerator h r₂
  28257609895345585706554528952005844347712405077901464986763240660654928121020) == some (word 1)
#guard P256.p256Verify ([3, 3, 3, 0x4850d2963fe5d2f3c1b251a96ba095ebadeee7b736b34c6a731a8666fcca67bf,
  0x999c111ef77bf8d58fd61dcecf607598f61d6651366c9902400b7dd93112b636].flatMap word) == some (word 1)

/-! `ecrecover` with `R = 12345 G`, hash 1 and `s = 1 / 12345`: the public key is infinity, so the
answer is empty. With the other parity it is a real key (value from `ref`), unless a high byte of the parity word is set. -/
def atInfinity (v : Nat) : Bytes := [1, v,
  108607064596551879580190606910245687803607295064141551927605737287325610911759,
  67271029891456602152924350302333712038926772864279077702069196439932624887597].flatMap word
#guard ecrecover (atInfinity 28) == some []
#guard ecrecover (atInfinity 27) == some (word 0x212d3416e019be81502ba8accb5a00ddb0371c6a)
#guard ecrecover (atInfinity (256 + 27)) == some []
end Signatures

/-! ## Curve points and BLAKE2 -/
namespace Curves
open Bls12381

/-- EIP-2537: variable-length operations "must return an error if the input is empty". -/
theorem bls_empty : g1Msm [] = none ∧ g2Msm [] = none ∧ Bls12381.pairing [] = none := ⟨rfl, rfl, rfl⟩

/-! EIP-197 instead accepts the empty product, as `Bn254.lean` pins. EIP-196: "Both contracts
should succeed on empty input", and `(p, p)` is no second encoding of infinity. -/
#guard Bn254.add [] == some (toBE 64 0) && Bn254.mul [] == some (toBE 64 0)
#guard Bn254.add (word Bn254.p ++ word Bn254.p) == none

/-- The generator of G2 of EIP-197, imaginary parts first, or the wrong way round. -/
def bnG2 (imaginaryFirst : Bool) : Bytes :=
  let x := [11559732032986387107991004021392285783925812861821192530917403151452391805634,
    10857046999023057135944570762232829481370756359578518086990519993285655852781]
  let y := [4082367875863433681332203403145435568316851327593401208105741076214120093531,
    8495653923123431417604973247489272438418190587263600148770280649306958101930]
  (if imaginaryFirst then x ++ y else x.reverse ++ y.reverse).flatMap word

/-- A point of the twist with x-coordinate 1 that is not in G2 (found with `py_ecc`). -/
def bnLow : Bytes := [0, 1,
  5912654199736721486680175016176231956195085055698687135131307249486702594212,
  18278151005453108793778860132295291098363647455926340152056652516292830556603].flatMap word
/-! EIP-197: a pair with infinity on either side multiplies by one. `bnLow` satisfies the curve
equation, but is refused even when it is paired with infinity; so is `P2` with its parts swapped. -/
#guard Bn254.pairing (toBE 64 0 ++ bnG2 true) == some (word 1)
#guard Bn254.pairing (word 1 ++ word 2 ++ toBE 128 0) == some (word 1)
#guard Bn254.twist.onCurve (.aff ⟨Fin.ofNat _ (readNat bnLow 32 32), Fin.ofNat _ (readNat bnLow 0 32)⟩
  ⟨Fin.ofNat _ (readNat bnLow 96 32), Fin.ofNat _ (readNat bnLow 64 32)⟩)
#guard Bn254.pairing (toBE 64 0 ++ bnLow) == none
#guard Bn254.pairing (toBE 64 0 ++ bnG2 false) == none

/-- The point `(0, 2)` of the BLS curve, of order 3. -/
def order3 : Bytes := toBE 64 0 ++ toBE 64 2
/-! EIP-2537: "There is no subgroup check for the G1 addition precompile", so `(0, 2)` doubles to
`(0, -2)` and then adds to infinity; the pairing refuses it, although the G2 side is infinity. -/
#guard g1Add (order3 ++ order3) == some (toBE 64 0 ++ toBE 64 (p - 2))
#guard g1Add (order3 ++ toBE 64 0 ++ toBE 64 (p - 2)) == some (toBE 128 0)
#guard Bls12381.pairing (order3 ++ toBE 256 0) == none
#guard Bls12381.pairing (toBE 384 0) == some (word 1)

/-! EIP-2537: `(0, p)` is no second encoding of infinity, and a scalar may pass the group
order. Points off the curves are refused. -/
#guard g1Add (toBE 128 0 ++ toBE 64 0 ++ toBE 64 p) == none
#guard g1Add (toBE 128 1 ++ toBE 128 0) == none && g2Add (toBE 256 1 ++ toBE 256 0) == none
#guard g1Msm (encodeG1 PointEval.g1Gen ++ word (r + 1)) == some (encodeG1 PointEval.g1Gen)

/-! EIP-2537, map to G1: `u = 0` and `u² = -1/11` both make the denominator of the simplified SWU
map zero. The second is even, as zero is, so both take the same sign and the same point;
`Bls12381.lean` pins that point for zero. -/
def exceptional : Nat := 0x1f7462c8b6cbf74db38f4a9a3d71bda12f01df4948d09ff046edbdd403fc31088b69520ee5c57fb7cc51062bde821b8
#guard (11 * exceptional ^ 2 + 1) % p == 0
#guard mapFpToG1 (toBE 64 exceptional) == mapFpToG1 (toBE 64 0)

/-! EIP-152 with 11 rounds, one more than the message schedule has rows (value from `ref`), and the
least and greatest flags that are not 0 or 1. -/
#guard Blake2f.blake2f (toBE 4 11 ++ toBE 64 0 ++ (List.range 128).map Nat.toUInt8 ++ toBE 16 0 ++ [1]) ==
  some (ofHex "8aedf0559ce42ef90b8cb0c5265539ff3fc904a15bd38af9cf9722655f38b2d319edb41d6d2fd51ece8306680493cc01ecb31e0ac5b04435a791d536ce1a4947")
#guard [2, 255].all fun f => Blake2f.blake2f (toBE 4 0 ++ toBE 208 0 ++ [f]) == none
end Curves

/-! ## Point evaluation -/
namespace Kzg
open PointEval

/-- EIP-4844: apart from the one encoding of infinity, a point without the compression flag, or
with the infinity flag, is refused. -/
theorem decompress_flags (b : List Nat) (hi : b ≠ infinityBytes)
    (h : ofBE b / 2 ^ 383 % 2 ≠ 1 ∨ ofBE b / 2 ^ 382 % 2 ≠ 0) : decompress b = none := by
  unfold decompress
  rw [if_neg hi]
  exact if_pos (h.imp_right .inl)

/-- An input whose versioned hash matches its commitment. -/
def input (z y : Nat) (commitment proof : Bytes) : Bytes :=
  1 :: ((sha256 commitment).getD []).drop 1 ++ word z ++ word y ++ commitment ++ proof

def infinity : Bytes := toBE 48 (0xc0 * 256 ^ 47)
/-- The compressed generator of G1: the commitment to the constant polynomial 1. -/
def one : Bytes := toBE 48 (2 ^ 383 +
  0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb)

/-! EIP-4844: a constant polynomial has the proof at infinity; the value must match
it, field elements must be below the modulus, and infinity has one encoding. The point with
x-coordinate 0 has order 3, so refusing it is right. -/
#guard (pointEval (input 7 1 one infinity)).isSome
#guard pointEval (input 7 2 one infinity) == none
#guard pointEval (input 7 Bls12381.r infinity infinity) == none
#guard pointEval (input 7 0 (toBE 48 (0xe0 * 256 ^ 47)) infinity) == none
#guard pointEval (input 7 0 infinity infinity ++ [0]) == none
#guard decompress (0x80 :: List.replicate 47 0) == none
#guard Bls12381.curve1.mul 3 (.aff 0 2) == .inf
end Kzg

namespace World

open Solidity.Roadmap (Outcome)
open Solidity.Semantics.Nondeterminism (ForkSpec)

/-- P256VERIFY at the stipend fails on Osaka and falls through on Prague.
The shared ECRECOVER address fails at the stipend on both forks. -/
theorem stipend_outcomes :
    let osaka := ForkSpec.osaka
    let prague := ForkSpec.prague
    osaka.precompileOutcome? Osaka.fixed 0x100 [] osaka.gas.callStipend = some (.revert []) ∧
    prague.precompileOutcome? Osaka.fixed 0x100 [] prague.gas.callStipend = none ∧
    osaka.precompileOutcome? Osaka.fixed 1 [] osaka.gas.callStipend = some (.revert []) ∧
    prague.precompileOutcome? Osaka.fixed 1 [] prague.gas.callStipend = some (.revert []) := by
  decide +kernel

/-- The Osaka table answers the empty P256VERIFY input with an empty success
at the exact cost. One less unit of gas gives an empty revert. -/
theorem exact_gas :
    let gas := Osaka.gas .p256Verify []
    ForkSpec.osaka.precompileOutcome? Osaka.fixed 0x100 [] gas = some (.success []) ∧
    ForkSpec.osaka.precompileOutcome? Osaka.fixed 0x100 [] (gas - 1) = some (.revert []) := by
  decide +kernel

/-- Prague preserves the identity table's nonempty payload and gas threshold for this input. -/
theorem identity_result :
    let input : Bytes := [17, 34, 51]
    let gas := Osaka.gas .identity input
    ForkSpec.prague.precompileOutcome? Osaka.fixed 4 input gas =
      (Osaka.run .identity input).map Outcome.success ∧
    ForkSpec.prague.precompileOutcome? Osaka.fixed 4 input (gas - 1) = some (.revert []) := by
  decide +kernel

/-- Invalid BLAKE2F input fails even when the forwarded gas covers its cost. -/
theorem malformed_result :
    Osaka.run .blake2f [] = none ∧
    ForkSpec.osaka.precompileOutcome? Osaka.fixed 9 [] (Osaka.gas .blake2f []) =
      some (.revert []) := by
  decide +kernel

end World

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  -- Keep the visited constants across theorems so shared dependencies are traversed once.
  let mut seen : CollectAxioms.State := {}
  for (name, info) in env.constants.map₂.toList do
    if (`Solidity.HuntPrecompiles).isPrefixOf name && info matches .thmInfo _ then
      seen := (((CollectAxioms.collect name).run env).run seen).2
      let unexpected := seen.axioms.filter fun dependency => !allowed.contains dependency
      unless unexpected.isEmpty do
        throwError "unexpected logical dependencies for {name}: {unexpected}"

end Solidity.HuntPrecompiles

/-- info: 'Solidity.HuntPrecompiles.empty_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntPrecompiles.empty_success
