import Solidity.Precompiles.Basic
import Solidity.Language.FixedPoint.Abi
import Solidity.Semantics.Nondeterminism.Fork

/-!
# SHA-256, RIPEMD-160 and the identity precompile against their standards

`Ref` is written from FIPS 180-4 and from Dobbertin, Bosselaers and Preneel's
"RIPEMD-160: A Strengthened Version of RIPEMD", over `BitVec 32` words and
`UInt8` bytes, sharing no definition with `Solidity.Hashes`. The round
constants are computed from the roots of primes that both standards define them
by, not copied. `sha256_eq_ref`, `ripemd160_eq_ref` and the existing
`Precompiles.identity_eq` cover every input.

FIPS 180-4 defines SHA-256 only for messages below `2^64` bits. `Ref` writes the
length modulo `2^64`, as MD4 and RIPEMD-160 do; `length_field_value` says the
field holds the true length on the FIPS domain, and `price_fits_cap` puts every
input whose price fits Osaka's transaction gas cap far inside it.
-/

namespace Solidity.PrecompileSpec.Sha2Ripemd
open Solidity.Precompiles

namespace Ref
abbrev Word := BitVec 32

/-! ## Padding and parsing -/
/-- Zero bytes after `0x80`: the padded length is `56` modulo `64` before the
length field. -/
def zeros (n : Nat) : Nat := (64 - (n + 9) % 64) % 64
/-- `n` is the message length in bytes, `field` the eight bytes of its bit length. -/
def pad (m field : List UInt8) : List UInt8 :=
  m ++ [0x80] ++ List.replicate (zeros m.length) 0 ++ field
/-- Byte `i` of `x`, the least significant one being byte `0`. -/
def byte {w : Nat} (x : BitVec w) (i : Nat) : UInt8 := ⟨x.extractLsb' (8 * i) 8⟩
/-- Most significant byte first (SHA-256). -/
def bigEndian {w : Nat} (k : Nat) (x : BitVec w) : List UInt8 :=
  (List.range k).reverse.map (byte x)
/-- Least significant byte first (RIPEMD-160). -/
def littleEndian {w : Nat} (k : Nat) (x : BitVec w) : List UInt8 := (List.range k).map (byte x)
/-- The bit length of an `n`-byte message as a 64-bit block. -/
def lengthBits (n : Nat) : BitVec 64 := BitVec.ofNat 64 (8 * n)
/-- Word `j` of 64-byte block `i`, most significant byte first. -/
def wordBE (m : List UInt8) (i j : Nat) : Word :=
  let b (o : Nat) : BitVec 8 := (m.getD (64 * i + 4 * j + o) 0).toBitVec
  b 0 ++ b 1 ++ b 2 ++ b 3
/-- Word `j` of 64-byte block `i`, least significant byte first. -/
def wordLE (m : List UInt8) (i j : Nat) : Word :=
  let b (o : Nat) : BitVec 8 := (m.getD (64 * i + 4 * j + o) 0).toBitVec
  b 3 ++ b 2 ++ b 1 ++ b 0

/-! ## Constants -/
/-- The integer `k`-th root of `n` below `2^40`, one binary digit at a time. -/
def root (k n : Nat) : Nat :=
  (List.range 40).foldr (fun b r => if (r + 2 ^ b) ^ k ≤ n then r + 2 ^ b else r) 0
/-- The primes below `312`, the first sixty-four. -/
def primes : List Nat :=
  (List.range 312).filter fun p => 2 ≤ p && (List.range p).all fun d => d < 2 || p % d != 0
/-- FIPS 4.2.2: the first 32 bits of the fractional parts of the cube roots of
the first sixty-four primes. -/
def K (t : Nat) : Word := BitVec.ofNat 32 (root 3 (primes.getD t 0 * 2 ^ (3 * 32)))
/-- FIPS 5.3.3: the same bits of the square roots of the first eight primes. -/
def H0 (i : Nat) : Word := BitVec.ofNat 32 (root 2 (primes.getD i 0 * 2 ^ (2 * 32)))

/-! ## SHA-256 (FIPS 180-4, sections 4.1.2 and 6.2.2) -/
def Ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
def Maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def Sigma0 (x : Word) : Word := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
def Sigma1 (x : Word) : Word := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
def sigma0 (x : Word) : Word := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)
def sigma1 (x : Word) : Word := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)
/-- The message schedule of the block with words `M`. -/
def W (M : Nat → Word) (t : Nat) : Word :=
  if t < 16 then M t
  else sigma1 (W M (t - 2)) + W M (t - 7) + sigma0 (W M (t - 15)) + W M (t - 16)
structure Sha where
  (a b c d e f g h : Word)
def Sha.round (k w : Word) (v : Sha) : Sha :=
  let T1 := v.h + Sigma1 v.e + Ch v.e v.f v.g + k + w
  let T2 := Sigma0 v.a + Maj v.a v.b v.c
  ⟨T1 + T2, v.a, v.b, v.c, v.d + T1, v.e, v.f, v.g⟩
/-- The working variables after `t` rounds on the block with words `M`. -/
def Sha.rounds (M : Nat → Word) (v : Sha) : Nat → Sha
  | 0 => v
  | t + 1 => (rounds M v t).round (K t) (W M t)
def Sha.compress (M : Nat → Word) (v : Sha) : Sha :=
  let r := v.rounds M 64
  ⟨r.a + v.a, r.b + v.b, r.c + v.c, r.d + v.d, r.e + v.e, r.f + v.f, r.g + v.g, r.h + v.h⟩
/-- The hash value after `i` blocks of the padded message `m`. -/
def Sha.hash (m : List UInt8) : Nat → Sha
  | 0 => ⟨H0 0, H0 1, H0 2, H0 3, H0 4, H0 5, H0 6, H0 7⟩
  | i + 1 => (hash m i).compress (wordBE m i)
def Sha.words (v : Sha) : List Word := [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h]
def sha256 (msg : List UInt8) : List UInt8 :=
  let m := pad msg (bigEndian 8 (lengthBits msg.length))
  (Sha.hash m (m.length / 64)).words.flatMap (bigEndian 4)

/-! ## RIPEMD-160 (Dobbertin, Bosselaers, Preneel, appendix A) -/
/-- The function of round `n`, counted from `0`. -/
def f (n : Nat) (x y z : Word) : Word :=
  match n with
  | 0 => x ^^^ y ^^^ z
  | 1 => (x &&& y) ||| (~~~x &&& z)
  | 2 => (x ||| ~~~y) ^^^ z
  | 3 => (x &&& z) ||| (y &&& ~~~z)
  | _ => x ^^^ (y ||| ~~~z)
/-- Added constants of round `n`: `0`, then `2^30` times the square roots of
`2, 3, 5, 7` (left line); the cube roots of the same primes, then `0` (right). -/
def rmdK (right : Bool) (n : Nat) : Word :=
  if right then if n = 4 then 0 else BitVec.ofNat 32 (root 3 ([2, 3, 5, 7].getD n 0 * 2 ^ (3 * 30)))
  else if n = 0 then 0 else BitVec.ofNat 32 (root 2 ([2, 3, 5, 7].getD (n - 1) 0 * 2 ^ (2 * 30)))
/-- The message-word permutations. -/
def rho (i : Nat) : Nat := [7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8].getD i 0
def pi (i : Nat) : Nat := (9 * i + 5) % 16
/-- The message word of step `j`: `rho` once per round, on the right after `pi`. -/
def msgWord (right : Bool) (j : Nat) : Nat :=
  Nat.repeat rho (j / 16) (if right then pi (j % 16) else j % 16)
/-- The rotation of message word `x` in round `n`, for both lines. -/
def shift (n x : Nat) : Nat :=
  (([[11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8],
     [12, 13, 11, 15, 6, 9, 9, 7, 12, 15, 11, 13, 7, 8, 7, 7],
     [13, 15, 14, 11, 7, 7, 6, 8, 13, 14, 13, 12, 5, 5, 6, 9],
     [14, 11, 12, 14, 8, 6, 5, 5, 15, 12, 15, 14, 9, 9, 8, 6],
     [15, 12, 13, 13, 9, 5, 8, 6, 14, 11, 12, 11, 8, 6, 5, 5]] :
    List (List Nat)).getD n []).getD x 0
structure Rmd where
  (a b c d e : Word)
/-- One step with round function `g`, message word `x`, constant `k`, rotation `s`. -/
def Rmd.step (g : Word → Word → Word → Word) (x k : Word) (s : Nat) (v : Rmd) : Rmd :=
  ⟨v.e, (v.a + g v.b v.c v.d + x + k).rotateLeft s + v.e, v.b, v.c.rotateLeft 10, v.d⟩
/-- One line after `j` steps on the block with words `X`; the right line takes
the round functions in reverse order. -/
def Rmd.line (right : Bool) (X : Nat → Word) (v : Rmd) : Nat → Rmd
  | 0 => v
  | j + 1 =>
    let (n, x) := (j / 16, msgWord right j)
    (line right X v j).step (f (if right then 4 - n else n)) (X x) (rmdK right n) (shift n x)
def Rmd.compress (X : Nat → Word) (v : Rmd) : Rmd :=
  let l := v.line false X 80
  let r := v.line true X 80
  ⟨v.b + l.c + r.d, v.c + l.d + r.e, v.d + l.e + r.a, v.e + l.a + r.b, v.a + l.b + r.c⟩
/-- The chaining value after `i` blocks of the padded message `m`. -/
def Rmd.hash (m : List UInt8) : Nat → Rmd
  | 0 => ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩
  | i + 1 => (hash m i).compress (wordLE m i)
def Rmd.words (v : Rmd) : List Word := [v.a, v.b, v.c, v.d, v.e]
def ripemd160 (msg : List UInt8) : List UInt8 :=
  let m := pad msg (littleEndian 8 (lengthBits msg.length))
  (Rmd.hash m (m.length / 64)).words.flatMap (littleEndian 4)

end Ref
open Ref

/-! ## Constants and tables -/
theorem primes_length : primes.length = 64 := by decide +kernel
/-- `root` is the integer root at every radicand used for `K` and `H0`. -/
theorem root_exact : (∀ p ∈ primes, root 3 (p * 2 ^ 96) ^ 3 ≤ p * 2 ^ 96 ∧
      p * 2 ^ 96 < (root 3 (p * 2 ^ 96) + 1) ^ 3) ∧
    (∀ p ∈ primes.take 8, root 2 (p * 2 ^ 64) ^ 2 ≤ p * 2 ^ 64 ∧
      p * 2 ^ 64 < (root 2 (p * 2 ^ 64) + 1) ^ 2) := by decide +kernel
theorem shaK_eq : ∀ t < 64, Hashes.shaK.getD t 0 = (K t).toNat := by decide +kernel
/-- The tables of both lines; every rotation is proper and every index in the block. -/
theorem rmd_tables : ∀ right, ∀ j < 80,
    (if right then Hashes.rmdR'.getD j 0 else Hashes.rmdR.getD j 0) = msgWord right j ∧
    (if right then Hashes.rmdS'.getD j 0 else Hashes.rmdS.getD j 0) =
      shift (j / 16) (msgWord right j) ∧
    (if right then Hashes.rmdK'.getD (j / 16) 0 else Hashes.rmdK.getD (j / 16) 0) =
      (rmdK right (j / 16)).toNat ∧
    msgWord right j < 16 ∧ 0 < shift (j / 16) (msgWord right j) ∧
      shift (j / 16) (msgWord right j) < 32 := by decide +kernel

/-! ## Words -/
theorem add_word (x y : Word) : Hashes.add32 x.toNat y.toNat = (x + y).toNat :=
  (BitVec.toNat_add x y).symm
theorem not_word (x : Word) : Hashes.not32 x.toNat = (~~~x).toNat := by
  simp only [Hashes.not32, Hashes.mask32, BitVec.toNat_not, Nat.mod_eq_of_lt x.isLt]
theorem rotr_word (x : Word) (n : Nat) (h0 : 0 < n) (h : n < 32) :
    Hashes.rotr32 x.toNat n = (x.rotateRight n).toNat := by
  rw [Hashes.rotr32, if_neg (by omega), Hashes.mask32, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_rotateRight, Nat.or_mod_two_pow, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.isLt)]
theorem rotl_word (x : Word) (n : Nat) (h0 : 0 < n) (h : n < 32) :
    Hashes.rotl32 x.toNat n = (x.rotateLeft n).toNat := by
  rw [Hashes.rotl32, if_neg (by omega), Hashes.mask32, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt h]
/-- A left fold over a range follows any sequence its step follows. -/
theorem fold_range {β : Type} (step : β → Nat → β) (S : Nat → β) (n : Nat) (s : β) (h0 : s = S 0)
    (h : ∀ t < n, step (S t) t = S (t + 1)) : (List.range n).foldl step s = S n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih fun t ht => h t (by omega)]
    exact h n (by omega)
theorem getD_range (g : Nat → Nat) (n i : Nat) (h : i < n) :
    ((List.range n).map g).getD i 0 = g i := by simp [List.getD_eq_getElem?_getD, h]

/-! ## Padding, blocks and bytes -/
theorem byte_eq {w : Nat} (x : BitVec w) (i : Nat) :
    Nat.toUInt8 ((x.toNat >>> (8 * i)) % 256) = byte x i := by
  refine UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq ?_)
  simp [byte, BitVec.extractLsb'_toNat]
theorem be_eq {w : Nat} (k : Nat) (x : BitVec w) :
    (Hashes.beBytes k x.toNat).map Nat.toUInt8 = bigEndian k x := by
  simp only [Hashes.beBytes, bigEndian, List.map_map, Function.comp_def, byte_eq]
theorem length_field_byte (n i : Nat) (h : i < 8) :
    ((8 * n) >>> (8 * i)) % 256 = (byte (lengthBits n) i).toNat := by
  have e : (byte (lengthBits n) i).toNat = ((8 * n) % 2 ^ 64) >>> (8 * i) % 2 ^ 8 := by
    simp [byte, lengthBits, BitVec.extractLsb'_toNat]
  rw [e, show (256 : Nat) = 2 ^ 8 from rfl]
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < 8
  · simp [hj, show 8 * i + j < 64 by omega]
  · simp [hj]
/-- The implementation's padding, in both byte orders, is the reference's. -/
theorem pad_eq (le : Bool) (msg : List UInt8) :
    Hashes.pad le (msg.map UInt8.toNat) =
      (pad msg ((if le then littleEndian else bigEndian) 8 (lengthBits msg.length))).map
        UInt8.toNat := by
  have hz : (119 - msg.length % 64) % 64 = zeros msg.length := by unfold zeros; omega
  have hf : ∀ l : List Nat, (∀ i ∈ l, i < 8) →
      l.map (fun i => ((8 * msg.length) >>> (8 * i)) % 256) =
        (l.map (byte (lengthBits msg.length))).map UInt8.toNat := by
    intro l hl
    rw [List.map_map]
    exact List.map_congr_left fun i hi => length_field_byte _ i (hl i hi)
  have h1 := hf (List.range 8) fun i => List.mem_range.mp
  have h2 := hf (List.range 8).reverse fun i hi => List.mem_range.mp (List.mem_reverse.mp hi)
  simp only [Hashes.pad, pad, List.length_map, hz, List.map_append, List.map_replicate]
  cases le
  · exact congrArg _ h2
  · exact congrArg _ h1
theorem blocks_eq (k : Nat) (data : List Nat) (h : 64 * k ≤ data.length) :
    Hashes.blocks k data = (List.range k).map fun i => (data.drop (64 * i)).take 64 := by
  induction k generalizing data with
  | zero => rfl
  | succ k ih =>
    have hne : data.isEmpty = false := by cases data <;> simp_all; omega
    rw [Hashes.blocks, hne, ih _ (by rw [List.length_drop]; omega), List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, List.drop_drop, Nat.mul_add, Nat.add_comm]
/-- The four bytes the implementation reads for word `j` of block `i`. -/
theorem word_bytes (m : List UInt8) (i j : Nat) (hj : j < 16) (h : 64 * (i + 1) ≤ m.length) :
    ((((m.map UInt8.toNat).drop (64 * i)).take 64).drop (4 * j)).take 4 =
      (List.range 4).map fun o => (m.getD (64 * i + 4 * j + o) 0).toNat := by
  apply List.ext_getElem (by simp; omega)
  intro o h1 h2
  have ho : 64 * i + (4 * j + o) < m.length := by simp at h2; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho, Nat.add_assoc]
theorem wordBE_eq (m : List UInt8) (i j : Nat) (hj : j < 16) (h : 64 * (i + 1) ≤ m.length) :
    Hashes.ofBytes (((((m.map UInt8.toNat).drop (64 * i)).take 64).drop (4 * j)).take 4) =
      (wordBE m i j).toNat := by
  have hs : ∀ (a : Nat) (b : UInt8), a <<< 8 ||| b.toNat = 256 * a + b.toNat := fun a b => by
    rw [← Nat.shiftLeft_add_eq_or_of_lt b.toNat_lt, Nat.shiftLeft_eq, Nat.mul_comm]
  rw [word_bytes m i j hj h]
  simp only [wordBE, BitVec.toNat_append, UInt8.toNat_toBitVec, hs]
  simp [Hashes.ofBytes, List.range_succ]
theorem wordLE_eq (m : List UInt8) (i j : Nat) (hj : j < 16) (h : 64 * (i + 1) ≤ m.length) :
    ((((((m.map UInt8.toNat).drop (64 * i)).take 64).drop (4 * j)).take 4).foldr
      (fun b acc => (acc <<< 8) ||| b) 0) = (wordLE m i j).toNat := by
  rw [word_bytes m i j hj h]
  simp only [wordLE, BitVec.toNat_append, UInt8.toNat_toBitVec]
  simp [List.range_succ]
/-- Every padded message is a whole number of 64-byte blocks. -/
theorem pad_length (m field : List UInt8) (h : field.length = 8) :
    64 * ((pad m field).length / 64) = (pad m field).length := by
  simp [pad, zeros, h]; omega

/-! ## SHA-256 -/
def Ref.Sha.nats (v : Sha) : List Nat := v.words.map BitVec.toNat
theorem schedule_eq (M : Nat → Word) (blk : List Nat)
    (h : ∀ j < 16, Hashes.ofBytes ((blk.drop (4 * j)).take 4) = (M j).toNat) :
    Hashes.shaSchedule blk = (List.range 64).map fun t => (W M t).toNat := by
  have h0 : ((List.range 16).map fun j => Hashes.ofBytes ((blk.drop (4 * j)).take 4)) =
      (List.range (16 + 0)).map fun t => (W M t).toNat :=
    List.map_congr_left fun j hj => by
      rw [h j (List.mem_range.mp hj), W, if_pos (List.mem_range.mp hj)]
  unfold Hashes.shaSchedule
  rw [h0]
  refine fold_range _ (fun t => (List.range (16 + t)).map fun t => (W M t).toNat) 48 _ rfl
    fun t _ => ?_
  dsimp only
  rw [getD_range _ _ _ (by omega), getD_range _ _ _ (by omega), getD_range _ _ _ (by omega),
    getD_range _ _ _ (by omega), ← Nat.add_assoc, List.range_succ, List.map_append,
    List.map_singleton]
  congr 2
  conv => rhs; rw [W, if_neg (by omega)]
  simp only [rotr_word, Nat.reduceLT, ← BitVec.toNat_ushiftRight,
    ← BitVec.toNat_xor, add_word, sigma0, sigma1, Nat.add_comm 16 t]
  ac_rfl
theorem sha_rounds_eq (M : Nat → Word) (v : Sha) (blk : List Nat)
    (h : ∀ j < 16, Hashes.ofBytes ((blk.drop (4 * j)).take 4) = (M j).toNat) :
    Hashes.shaBlock v.nats blk = (v.compress M).nats := by
  unfold Hashes.shaBlock
  rw [schedule_eq M blk h]
  dsimp only
  rw [fold_range _ (fun t => (v.rounds M t).nats) 64 v.nats rfl fun t ht => ?_]
  rotate_left
  · generalize hu : v.rounds M t = u
    simp only [getD_range _ 64 t ht, shaK_eq t ht, Sha.nats, Sha.words, Sha.rounds, hu,
      List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, rotr_word,
      Nat.reduceLT, not_word, ← BitVec.toNat_and, ← BitVec.toNat_xor, add_word, Sha.round,
      Sigma0, Sigma1, Ch, Maj, BitVec.add_assoc]
  · dsimp only [Sha.compress]
    generalize v.rounds M 64 = r
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.map_cons, List.map_nil, Sha.nats, Sha.words, List.getD_cons_zero,
      List.getD_cons_succ, add_word, BitVec.add_comm]
theorem shaH0_eq : Hashes.shaH0 = (Sha.hash [] 0).nats := by decide +kernel
theorem sha_hash_eq (m : List UInt8) (k : Nat) (h : 64 * k ≤ m.length) :
    (Hashes.blocks k (m.map UInt8.toNat)).foldl Hashes.shaBlock Hashes.shaH0 =
      (Sha.hash m k).nats := by
  rw [blocks_eq _ _ (by simpa using h), List.foldl_map]
  refine fold_range _ (fun i => (Sha.hash m i).nats) k _ shaH0_eq fun i hi => ?_
  exact sha_rounds_eq (wordBE m i) _ _ fun j hj => wordBE_eq m i j hj (by omega)
/-- The SHA-256 precompile is SHA-256, on every input. -/
theorem sha256_eq_ref (d : List UInt8) : Precompiles.sha256 d = some (Ref.sha256 d) := by
  have hb : ∀ l : List Word, ((l.map BitVec.toNat).map (Hashes.beBytes 4)).flatten.map Nat.toUInt8 =
      l.flatMap (bigEndian 4) := fun l => by
    simp only [List.map_flatten, List.map_map, List.flatMap_def, Function.comp_def, be_eq]
  have hl := pad_length d (bigEndian 8 (lengthBits d.length)) (by simp [bigEndian])
  simp only [Precompiles.sha256, Hashes.sha256, pad_eq, Bool.false_eq_true, ↓reduceIte,
    List.length_map, sha_hash_eq _ _ (Nat.le_of_eq hl), Sha.nats, hb, Ref.sha256]

/-! ## RIPEMD-160 -/
def Ref.Rmd.nats (v : Rmd) : List Nat := v.words.map BitVec.toNat
theorem f_eq (j : Nat) (x y z : Word) :
    Hashes.rmdF j x.toNat y.toNat z.toNat = (f (j / 16) x y z).toNat := by
  unfold Hashes.rmdF f
  generalize j / 16 = n
  match n with
  | 0 | 1 | 2 | 3 | n + 4 =>
    simp only [not_word, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_xor]
theorem line_eq (right : Bool) (X : Nat → Word) (v : Rmd) :
    Hashes.rmdLine right ((List.range 16).map fun j => (X j).toNat) v.nats =
      (v.line right X 80).nats := by
  refine fold_range _ (fun t => (v.line right X t).nats) 80 _ rfl fun j hj => ?_
  obtain ⟨hr, hs, hk, hx, h0, h32⟩ := rmd_tables right j hj
  have hf (x y z : Word) : (if right then Hashes.rmdF (79 - j) x.toNat y.toNat z.toNat
      else Hashes.rmdF j x.toNat y.toNat z.toNat) =
      (f (if right then 4 - j / 16 else j / 16) x y z).toNat := by
    cases right <;> simp [f_eq, show (79 - j) / 16 = 4 - j / 16 by omega]
  generalize hu : v.line right X j = u
  simp only [hr, hs, hk, getD_range _ 16 _ hx, Rmd.line, hu, Rmd.nats, Rmd.words, hf,
    List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, add_word,
    rotl_word _ _ h0 h32, rotl_word _ 10 (show 0 < 10 by decide) (show 10 < 32 by decide), Rmd.step,
    BitVec.add_assoc]
theorem rmd_block_eq (X : Nat → Word) (v : Rmd) (blk : List Nat)
    (h : ∀ j < 16, ((blk.drop (4 * j)).take 4).foldr (fun b acc => (acc <<< 8) ||| b) 0 =
      (X j).toNat) :
    Hashes.rmdBlock v.nats blk = (v.compress X).nats := by
  unfold Hashes.rmdBlock
  rw [List.map_congr_left fun j hj => h j (List.mem_range.mp hj)]
  dsimp only [Rmd.compress]
  rw [line_eq, line_eq]
  generalize v.line false X 80 = l, v.line true X 80 = r
  simp only [Rmd.nats, Rmd.words, List.map_cons, List.map_nil,
    Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, add_word, BitVec.add_assoc]
theorem rmdH0_eq : Hashes.rmdH0 = (Rmd.hash [] 0).nats := by decide +kernel
theorem rmd_hash_eq (m : List UInt8) (k : Nat) (h : 64 * k ≤ m.length) :
    (Hashes.blocks k (m.map UInt8.toNat)).foldl Hashes.rmdBlock Hashes.rmdH0 =
      (Rmd.hash m k).nats := by
  rw [blocks_eq _ _ (by simpa using h), List.foldl_map]
  refine fold_range _ (fun i => (Rmd.hash m i).nats) k _ rmdH0_eq fun i hi => ?_
  exact rmd_block_eq (wordLE m i) _ _ fun j hj => wordLE_eq m i j hj (by omega)
/-- A word written from the big-endian value of `bs` is `bs`, left-padded with zeros. -/
theorem toBE_ofBytes (k : Nat) (bs : List UInt8) :
    toBE (k + bs.length) (Hashes.ofBytes (bs.map UInt8.toNat)) = List.replicate k 0 ++ bs := by
  have h : ∀ k n, toBE k n = Language.FixedPoint.beBytes k n := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ k ih =>
      intro n
      rw [Language.FixedPoint.beBytes, ← ih]
      simp [toBE, Hashes.beBytes, List.range_succ_eq_map, Function.comp_def, Nat.mul_add,
        Nat.add_comm _ 8, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow n 8]
  have h0 : ∀ k, Language.FixedPoint.beBytes k 0 = List.replicate k 0 := by
    intro k
    induction k <;> simp_all [Language.FixedPoint.beBytes, List.replicate_succ']
  have hv : Hashes.ofBytes (bs.map UInt8.toNat) = bs.foldl (fun a b => a * 256 + b.toNat) 0 := by
    simp only [Hashes.ofBytes, List.foldl_map, Nat.mul_comm]
  rw [h, hv, Language.FixedPoint.beBytes_foldl, h0]
theorem ref_ripemd160_length (d : List UInt8) : (Ref.ripemd160 d).length = 20 := by
  simp [Ref.ripemd160, Rmd.words, littleEndian]
/-- The RIPEMD-160 precompile is RIPEMD-160 on every input, after twelve zero bytes. -/
theorem ripemd160_eq_ref (d : List UInt8) :
    Precompiles.ripemd160 d = some (List.replicate 12 0 ++ Ref.ripemd160 d) := by
  have hb : ∀ l : List Word, ((l.map BitVec.toNat).map (Hashes.leBytes 4)).flatten =
      (l.flatMap (littleEndian 4)).map UInt8.toNat := fun l => by
    simp only [List.map_flatten, List.map_map, List.flatMap_def, Function.comp_def]
    congr 1
  have hl := pad_length d (littleEndian 8 (lengthBits d.length)) (by simp [littleEndian])
  have hv : Hashes.ripemd160Nat (d.map UInt8.toNat) =
      Hashes.ofBytes ((Ref.ripemd160 d).map UInt8.toNat) := by
    simp only [Hashes.ripemd160Nat, Hashes.ripemd160, pad_eq, ↓reduceIte, List.length_map,
      rmd_hash_eq _ _ (Nat.le_of_eq hl), Rmd.nats, hb, Ref.ripemd160]
  rw [Precompiles.ripemd160, word, hv, ← toBE_ofBytes, ref_ripemd160_length]

/-! ## Laws for callers -/
/-- The implementation's padded length: whole blocks, one more once the message
leaves no room for `0x80` and the length field. -/
theorem padded_length (le : Bool) (msg : List UInt8) :
    (Hashes.pad le (msg.map UInt8.toNat)).length = 64 * ((msg.length + 8) / 64 + 1) := by
  rw [pad_eq]
  cases le <;> simp [pad, zeros, bigEndian, littleEndian] <;> omega
/-- In bits, `0x80` and the zero bytes are a one and the least number `k` of
zeros with `l + 1 + k = 448` modulo `512` (FIPS 180-4, 5.1.1). -/
theorem zeros_least (n : Nat) : (8 * n + 1 + (8 * zeros n + 7)) % 512 = 448 ∧
    ∀ k, (8 * n + 1 + k) % 512 = 448 → 8 * zeros n + 7 ≤ k := by
  unfold zeros
  exact ⟨by omega, fun k h => by omega⟩
/-- The length field is the bit length exactly below `2^61` bytes, the FIPS domain. -/
theorem length_field_value (n : Nat) : (lengthBits n).toNat = 8 * n ↔ n < 2 ^ 61 := by
  simp only [lengthBits, BitVec.toNat_ofNat]
  omega
/-- Both hash precompiles return one 32-byte word. -/
theorem output_length (d o : List UInt8)
    (h : Precompiles.sha256 d = some o ∨ Precompiles.ripemd160 d = some o) : o.length = 32 := by
  rw [sha256_eq_ref, ripemd160_eq_ref] at h
  rcases h with h | h <;> cases h <;>
    simp [Ref.sha256, Sha.words, bigEndian, ref_ripemd160_length]
/-- Upper bounds from gas: the longest inputs whose precompile price alone fits
Osaka's transaction gas cap (EIP-7825). Memory and calldata costs come on top. -/
theorem price_fits_cap (cap : Nat)
    (hc : Semantics.Nondeterminism.ForkSpec.osaka.txGasCap = some cap) (d : List UInt8) :
    (sha256Gas d ≤ cap ↔ d.length ≤ 44739072) ∧ (ripemd160Gas d ≤ cap ↔ d.length ≤ 4473760) ∧
      (identityGas d ≤ cap ↔ d.length ≤ 178956800) := by
  cases hc
  unfold sha256Gas ripemd160Gas identityGas words
  omega

/-! ## Boundary controls

The digests of the bytes `0, 1, …, n - 1` below were computed in this lane's VM
by OpenSSL 3.0.13 and Python's `hashlib`, those of SHA-256 also by Python's own
`_sha2`. `n = 55` is the longest one-block message, `56` the shortest two-block one. -/
def upto (n : Nat) : List UInt8 := (List.range n).map Nat.toUInt8
theorem ref_sha256_of {d o : List UInt8} (h : Precompiles.sha256 d = some o) :
    Ref.sha256 d = o := Option.some.inj ((sha256_eq_ref d).symm.trans h)
theorem ref_ripemd160_of {d o : List UInt8}
    (h : Precompiles.ripemd160 d = some (List.replicate 12 0 ++ o)) : Ref.ripemd160 d = o :=
  List.append_cancel_left (Option.some.inj ((ripemd160_eq_ref d).symm.trans h))
example : Ref.sha256 (upto 0) = toBE 32
    0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 :=
  ref_sha256_of (by decide +kernel)
example : Ref.ripemd160 (upto 0) = toBE 20 0x9c1185a5c5e9fc54612808977ee8f548b2258d31 :=
  ref_ripemd160_of (by decide +kernel)
example : Ref.sha256 (upto 55) = toBE 32
    0x463eb28e72f82e0a96c0a4cc53690c571281131f672aa229e0d45ae59b598b59 :=
  ref_sha256_of (by decide +kernel)
example : Ref.ripemd160 (upto 55) = toBE 20 0x3c86963b3ff646a65ae42996e9664c747cc7e5e6 :=
  ref_ripemd160_of (by decide +kernel)
example : Ref.sha256 (upto 56) = toBE 32
    0xda2ae4d6b36748f2a318f23e7ab1dfdf45acdc9d049bd80e59de82a60895f562 :=
  ref_sha256_of (by decide +kernel)
example : Ref.ripemd160 (upto 56) = toBE 20 0xebdd79cfd4fd9949ef8089673d2620427f487cfb :=
  ref_ripemd160_of (by decide +kernel)
-- one block to 55 bytes, two from 56 to 119
example : ∀ p ∈ [(0, 64), (55, 64), (56, 128), (119, 128)], ∀ le,
    (Hashes.pad le ((upto p.1).map UInt8.toNat)).length = p.2 := by
  intro p hp le; rw [padded_length]; revert p; decide +kernel
-- `0x80` is a one bit and seven zero bits
example : (0x80 : UInt8).toBitVec = 1#1 ++ 0#7 := rfl
-- overlong: `2^61` bytes is the first length whose field wraps, to that of the empty message
example : lengthBits (2 ^ 61) = lengthBits 0 := by decide +kernel
example : (lengthBits (2 ^ 61 - 1)).toNat = 2 ^ 64 - 8 := by decide +kernel
-- identity: the empty input, and any length at all
example : Precompiles.identity [] = some [] := identity_eq []
example (n : Nat) (b : UInt8) :
    (Precompiles.identity (List.replicate n b)).map List.length = some n := by simp [identity_eq]
-- gas: the base price alone for the empty input, one word up to 32 bytes, two from 33
example : (sha256Gas [], ripemd160Gas [], identityGas []) = (60, 600, 15) := rfl
example : (sha256Gas (upto 32), ripemd160Gas (upto 32), identityGas (upto 32)) = (72, 720, 18) := by
  decide +kernel
example : (sha256Gas (upto 33), ripemd160Gas (upto 33), identityGas (upto 33)) = (84, 840, 21) := by
  decide +kernel
-- one byte more, and the price alone exceeds the cap
example (b : UInt8) : ¬ sha256Gas (List.replicate 44739073 b) ≤ 2 ^ 24 ∧
    ¬ ripemd160Gas (List.replicate 4473761 b) ≤ 2 ^ 24 ∧
    ¬ identityGas (List.replicate 178956801 b) ≤ 2 ^ 24 := by
  simp only [price_fits_cap _ rfl, List.length_replicate]; decide
/-- The results named above, for one axiom check. -/
def results := And.intro @sha256_eq_ref (And.intro @ripemd160_eq_ref (And.intro @root_exact
  (And.intro @primes_length (And.intro @padded_length (And.intro @zeros_least
  (And.intro @length_field_value (And.intro @output_length @price_fits_cap)))))))
/-- info: 'Solidity.PrecompileSpec.Sha2Ripemd.results' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms results

end Solidity.PrecompileSpec.Sha2Ripemd
