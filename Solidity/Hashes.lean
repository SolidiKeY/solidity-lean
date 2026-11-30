/-!
# SHA-256 and RIPEMD-160, computed

solc's `sha256(bytes memory b)` and `ripemd160(bytes memory b)` call the
EVM's precompiles at addresses `2` and `3`, which compute the standard hashes
of the bytes.  These are those hashes, written as `Keccak.lean` writes
Keccak-256: over `Nat`s, words below `2^32`, every recursion structural, so
that the kernel evaluates the hash of literal bytes (`decide +kernel`) and
`#run` computes the real value (`docs/semantic-gaps.md`, "Hashing and the
ABI").  The program-level functions are `sha256Bytes` and `ripemd160Bytes`
(`Semantics/Heap.lean`), `@[irreducible]` as `keccakBytes` is.
-/

namespace Solidity.Hashes

def mask32 : Nat := 2 ^ 32 - 1

def add32 (a b : Nat) : Nat := (a + b) % 2 ^ 32

def not32 (x : Nat) : Nat := mask32 - x % 2 ^ 32

def rotr32 (x n : Nat) : Nat :=
  if n = 0 then x else ((x >>> n) ||| (x <<< (32 - n))) &&& mask32

def rotl32 (x n : Nat) : Nat :=
  if n = 0 then x else ((x <<< n) &&& mask32) ||| (x >>> (32 - n))

/-- Big-endian bytes of `x`, `n` of them. -/
def beBytes (n x : Nat) : List Nat := (List.range n).reverse.map fun i => (x >>> (8 * i)) % 256

/-- Little-endian bytes of `x`, `n` of them. -/
def leBytes (n x : Nat) : List Nat := (List.range n).map fun i => (x >>> (8 * i)) % 256

/-- Big-endian bytes as a number. -/
def ofBytes (bs : List Nat) : Nat := bs.foldl (fun n b => 256 * n + b) 0

/-- The message padded as MD4 and its successors pad: `0x80`, zeros to `56`
modulo `64`, the length in bits on eight bytes (`le`: little-endian). -/
def pad (le : Bool) (msg : List Nat) : List Nat :=
  let zeros := (119 - msg.length % 64) % 64
  let len := 8 * msg.length
  msg ++ [0x80] ++ List.replicate zeros 0 ++ (if le then leBytes 8 len else beBytes 8 len)

/-- The 64-byte blocks of padded data; `k` bounds them. -/
def blocks : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | k + 1, data => if data.isEmpty then [] else data.take 64 :: blocks k (data.drop 64)

/-- Stack-safe execution of block partitioning; the reference definition stays unchanged. -/
private def blocksRev : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | k + 1, data, acc => if data.isEmpty then acc.reverse
      else blocksRev k (data.drop 64) (data.take 64 :: acc)

private def blocksTR (k : Nat) (data : List Nat) : List (List Nat) := blocksRev k data []

private theorem blocksRev_eq (k : Nat) (data : List Nat) (acc : List (List Nat)) :
    blocksRev k data acc = acc.reverse ++ blocks k data := by
  induction k generalizing data acc with
  | zero => simp [blocksRev, blocks]
  | succ k ih =>
    by_cases h : data.isEmpty <;>
      simp [blocksRev, blocks, h, ih, List.reverse_cons, List.append_assoc]

/-- The compiler replacement preserves every block, hence both hash algorithms byte for byte. -/
@[csimp] private theorem blocks_eq_blocksTR : blocks = blocksTR := by
  funext k data
  simpa [blocksTR] using (blocksRev_eq k data []).symm

/-! ## SHA-256 (FIPS 180-4) -/

def shaK : List Nat := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def shaH0 : List Nat := [
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- The message schedule of one block: its sixteen words, then 48 more. -/
def shaSchedule (blk : List Nat) : List Nat :=
  let w0 : List Nat := (List.range 16).map fun i => ofBytes ((blk.drop (4 * i)).take 4)
  (List.range 48).foldl (fun w t =>
    let i := t + 16
    let x := w.getD (i - 15) 0
    let y := w.getD (i - 2) 0
    let s0 := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)
    let s1 := rotr32 y 17 ^^^ rotr32 y 19 ^^^ (y >>> 10)
    w ++ [add32 (add32 (w.getD (i - 16) 0) s0) (add32 (w.getD (i - 7) 0) s1)]) w0

/-- One block compressed into the eight words. -/
def shaBlock (h : List Nat) (blk : List Nat) : List Nat :=
  let w := shaSchedule blk
  let v := (List.range 64).foldl (fun (v : List Nat) t =>
    let a := v.getD 0 0
    let b := v.getD 1 0
    let c := v.getD 2 0
    let d := v.getD 3 0
    let e := v.getD 4 0
    let f := v.getD 5 0
    let g := v.getD 6 0
    let hh := v.getD 7 0
    let S1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ (not32 e &&& g)
    let t1 := add32 (add32 (add32 hh S1) (add32 ch (shaK.getD t 0))) (w.getD t 0)
    let S0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := add32 S0 maj
    [add32 t1 t2, a, b, c, add32 d t1, e, f, g]) h
  (List.range 8).map fun i => add32 (h.getD i 0) (v.getD i 0)

/-- SHA-256 of `msg` (bytes below `256`), its 32 bytes. -/
def sha256 (msg : List Nat) : List Nat :=
  let data := pad false msg
  let h := (blocks (data.length / 64) data).foldl shaBlock shaH0
  (h.map (beBytes 4)).flatten

/-- SHA-256 of `msg` as a number, below `2^256`. -/
def sha256Nat (msg : List Nat) : Nat := ofBytes (sha256 msg)

/-! ## RIPEMD-160 (Dobbertin, Bosselaers, Preneel) -/

def rmdR : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
  3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
  1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
  4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13]

def rmdR' : List Nat := [
  5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
  6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
  15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
  8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
  12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11]

def rmdS : List Nat := [
  11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
  7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
  11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
  11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
  9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6]

def rmdS' : List Nat := [
  8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
  9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
  9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
  15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
  8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11]

def rmdK : List Nat := [0x00000000, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xa953fd4e]

def rmdK' : List Nat := [0x50a28be6, 0x5c4dd124, 0x6d703ef3, 0x7a6d76e9, 0x00000000]

/-- The boolean function of round `j / 16`. -/
def rmdF (j x y z : Nat) : Nat :=
  match j / 16 with
  | 0 => x ^^^ y ^^^ z
  | 1 => (x &&& y) ||| (not32 x &&& z)
  | 2 => (x ||| not32 y) ^^^ z
  | 3 => (x &&& z) ||| (y &&& not32 z)
  | _ => x ^^^ (y ||| not32 z)

/-- One line's 80 steps over the five words `[a, b, c, d, e]`; the right
line reads the functions in reverse order. -/
def rmdLine (right : Bool) (x : List Nat) (v : List Nat) : List Nat :=
  (List.range 80).foldl (fun (v : List Nat) j =>
    let a := v.getD 0 0
    let b := v.getD 1 0
    let c := v.getD 2 0
    let d := v.getD 3 0
    let e := v.getD 4 0
    let f := if right then rmdF (79 - j) b c d else rmdF j b c d
    let r := if right then rmdR'.getD j 0 else rmdR.getD j 0
    let s := if right then rmdS'.getD j 0 else rmdS.getD j 0
    let k := if right then rmdK'.getD (j / 16) 0 else rmdK.getD (j / 16) 0
    let t := add32 (rotl32 (add32 (add32 a f) (add32 (x.getD r 0) k)) s) e
    [e, t, b, rotl32 c 10, d]) v

/-- One block compressed into the five words. -/
def rmdBlock (h : List Nat) (blk : List Nat) : List Nat :=
  let x : List Nat := (List.range 16).map fun i =>
    ((blk.drop (4 * i)).take 4).foldr (fun b acc => (acc <<< 8) ||| b) 0
  let l := rmdLine false x h
  let r := rmdLine true x h
  let g (i : Nat) (u : List Nat) : Nat := u.getD (i % 5) 0
  [add32 (g 1 h) (add32 (g 2 l) (g 3 r)), add32 (g 2 h) (add32 (g 3 l) (g 4 r)),
    add32 (g 3 h) (add32 (g 4 l) (g 0 r)), add32 (g 4 h) (add32 (g 0 l) (g 1 r)),
    add32 (g 0 h) (add32 (g 1 l) (g 2 r))]

def rmdH0 : List Nat := [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]

/-- RIPEMD-160 of `msg` (bytes below `256`), its 20 bytes. -/
def ripemd160 (msg : List Nat) : List Nat :=
  let data := pad true msg
  let h := (blocks (data.length / 64) data).foldl rmdBlock rmdH0
  (h.map (leBytes 4)).flatten

/-- RIPEMD-160 of `msg` as a number, below `2^160`. -/
def ripemd160Nat (msg : List Nat) : Nat := ofBytes (ripemd160 msg)

private def str (s : String) : List Nat := s.toUTF8.toList.map UInt8.toNat

#guard sha256Nat [] == 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
#guard sha256Nat (str "abc") ==
    0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
-- two blocks: the padding past the first block's end
#guard sha256Nat (str "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") ==
    0x248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1
#guard ripemd160Nat [] == 0x9c1185a5c5e9fc54612808977ee8f548b2258d31
#guard ripemd160Nat (str "abc") == 0x8eb208f7e05d987a9b044a8e98c6b087f15a0bfc
#guard ripemd160Nat (str "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") ==
    0x12a053384a9c0c88e405a06c27dcf49ada62eb2b

end Solidity.Hashes

namespace Solidity.Hashes
@[macro_inline] private def add32Word (a b : Nat) : Nat :=
  (UInt32.ofNat a + UInt32.ofNat b).toNat
@[macro_inline] private def not32Word (a : Nat) : Nat := (~~~UInt32.ofNat a).toNat
@[noinline] private def rotr32Reference (a n : Nat) : Nat := rotr32 a n
@[macro_inline] private def rotr32Word (a n : Nat) : Nat :=
  if a < 2^32 ∧ n < 32 then
    if n = 0 then a else
      ((UInt32.ofNat a >>> UInt32.ofNat n) |||
        (UInt32.ofNat a <<< UInt32.ofNat (32-n))).toNat
  else rotr32Reference a n
private theorem add32_eq_word : add32 = add32Word := by
  funext a b
  simp [add32, add32Word, Nat.add_mod]
private theorem not32_eq_word : not32 = not32Word := by
  funext a
  simp [not32, not32Word, mask32, UInt32.size]
private theorem rotr32_eq_word : rotr32 = rotr32Word := by
  funext a n
  by_cases h : a < 2^32 ∧ n < 32
  · by_cases hn : n = 0
    · simp [rotr32Word, rotr32, h, hn]
    · have hn32 : n < 2^32 := Nat.lt_trans h.2 (by decide)
      have hsub : 32-n < 32 := by omega
      have hsub32 : 32-n < 2^32 := Nat.lt_trans hsub (by decide)
      have hr : a >>> n < 2^32 := Nat.lt_of_le_of_lt (Nat.shiftRight_le a n) h.1
      simp only [rotr32Word, if_pos h, if_neg hn, UInt32.toNat_or,
        UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt hn32, Nat.mod_eq_of_lt hsub32,
        Nat.mod_eq_of_lt h.2, Nat.mod_eq_of_lt hsub]
      simp only [rotr32, if_neg hn, mask32, Nat.and_two_pow_sub_one_eq_mod,
        Nat.or_mod_two_pow, Nat.mod_eq_of_lt hr]
  · simp [rotr32Word, rotr32Reference, h]
end Solidity.Hashes


namespace Solidity.Hashes
private theorem add32Word_apply (a b : Nat) : add32Word a b = add32 a b := congrFun (congrFun (Eq.symm add32_eq_word) a) b
private theorem not32Word_apply (a : Nat) : not32Word a = not32 a := congrFun (Eq.symm not32_eq_word) a
private theorem rotr32Word_apply (a b : Nat) : rotr32Word a b = rotr32 a b := congrFun (congrFun (Eq.symm rotr32_eq_word) a) b
end Solidity.Hashes
namespace Solidity.Hashes.ShaRounds
private theorem getD_toList (w : Array Nat) (i : Nat) :
    w.toList.getD i 0 = w.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList,
    Array.getD_eq_getD_getElem?]
private theorem getD_toArray (w : List Nat) (i : Nat) :
    w.toArray.getD i 0 = w.getD i 0 := by
  exact (getD_toList w.toArray i).symm
private def stepList (w : List Nat) (t : Nat) : List Nat :=
  let i := t + 16
    let x := w.getD (i - 15) 0
    let y := w.getD (i - 2) 0
    let s0 := rotr32Word x 7 ^^^ rotr32Word x 18 ^^^ (x >>> 3)
    let s1 := rotr32Word y 17 ^^^ rotr32Word y 19 ^^^ (y >>> 10)
    w ++ [add32Word (add32Word (w.getD (i - 16) 0) s0) (add32Word (w.getD (i - 7) 0) s1)]
@[macro_inline] private def stepArray (w : Array Nat) (t : Nat) : Array Nat :=
  let i := t + 16
    let x := w.getD (i - 15) 0
    let y := w.getD (i - 2) 0
    let s0 := rotr32Word x 7 ^^^ rotr32Word x 18 ^^^ (x >>> 3)
    let s1 := rotr32Word y 17 ^^^ rotr32Word y 19 ^^^ (y >>> 10)
    w.push (add32Word (add32Word (w.getD (i - 16) 0) s0) (add32Word (w.getD (i - 7) 0) s1))
private theorem stepArray_toList (w : Array Nat) (t : Nat) :
    (stepArray w t).toList = stepList w.toList t := by
  simp only [stepArray, stepList, Array.toList_push, getD_toList]
private def scheduleArray (blk : List Nat) : Array Nat :=
  let w0 : List Nat := (List.range 16).map fun i => ofBytes ((blk.drop (4 * i)).take 4)
  (List.range 48).foldl stepArray w0.toArray
private theorem scheduleArray_toList (blk : List Nat) :
    (scheduleArray blk).toList = shaSchedule blk := by
  unfold scheduleArray shaSchedule
  have hom :=
    (List.foldl_hom Array.toList (g₁ := stepArray) (g₂ := stepList) (l := List.range 48)
      (init := ((List.range 16).map fun i => ofBytes ((blk.drop (4 * i)).take 4)).toArray)
      (fun w t => (stepArray_toList w t).symm)).symm
  unfold stepList at hom
  simp only [add32Word_apply, rotr32Word_apply] at hom
  simpa only [List.toList_toArray] using hom
private def kArray : Array Nat := shaK.toArray
private structure Work where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  hh : Nat
private def Work.ofList (h : List Nat) : Work :=
  ⟨h.getD 0 0, h.getD 1 0, h.getD 2 0, h.getD 3 0,
    h.getD 4 0, h.getD 5 0, h.getD 6 0, h.getD 7 0⟩
private def Work.toList (v : Work) : List Nat :=
  [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.hh]
@[simp] private theorem Work.of_to (v : Work) : Work.ofList v.toList = v := by
  cases v; rfl
@[macro_inline] private def roundWork (w : Array Nat) (v : Work) (t : Nat) : Work :=
  let s1 := rotr32Word v.e 6 ^^^ rotr32Word v.e 11 ^^^ rotr32Word v.e 25
  let ch := (v.e &&& v.f) ^^^ (not32Word v.e &&& v.g)
  let t1 := add32Word (add32Word (add32Word v.hh s1) (add32Word ch (kArray.getD t 0))) (w.getD t 0)
  let s0 := rotr32Word v.a 2 ^^^ rotr32Word v.a 13 ^^^ rotr32Word v.a 22
  let maj := (v.a &&& v.b) ^^^ (v.a &&& v.c) ^^^ (v.b &&& v.c)
  let t2 := add32Word s0 maj
  ⟨add32Word t1 t2, v.a, v.b, v.c, add32Word v.d t1, v.e, v.f, v.g⟩
private def roundList (w : Array Nat) (v : List Nat) (t : Nat) : List Nat :=
  (roundWork w (Work.ofList v) t).toList
private theorem fold_normalized (w : Array Nat) (h xs : List Nat) (ne : xs ≠ []) :
    xs.foldl (roundList w) (Work.ofList h).toList = xs.foldl (roundList w) h := by
  cases xs with
  | nil => contradiction
  | cons t ts => simp only [List.foldl_cons, roundList, Work.of_to]
private theorem fold_work (w : Array Nat) (h : List Nat) :
    ((List.range 64).foldl (roundWork w) (Work.ofList h)).toList =
      (List.range 64).foldl (roundList w) h := by
  have hom := (List.foldl_hom Work.toList (l := List.range 64) (init := Work.ofList h)
    (g₁ := roundWork w) (g₂ := roundList w)
    (fun v t => by simp only [roundList, Work.of_to])).symm
  exact hom.trans (fold_normalized w h (List.range 64) (by decide))
private def blockWork (h blk : List Nat) : List Nat :=
  let w := scheduleArray blk
  let v := ((List.range 64).foldl (roundWork w) (Work.ofList h)).toList
  (List.range 8).map fun i => add32Word (h.getD i 0) (v.getD i 0)
private theorem blockWork_eq (h blk : List Nat) : blockWork h blk = shaBlock h blk := by
  unfold blockWork shaBlock
  dsimp only
  rw [← scheduleArray_toList blk, fold_work]
  unfold roundList roundWork Work.ofList Work.toList <;>
    simp only [kArray, getD_toList, getD_toArray, add32Word_apply, not32Word_apply, rotr32Word_apply]
private theorem blockWork_eq_fun : blockWork = shaBlock := by
  funext h blk
  exact blockWork_eq h blk
@[csimp] private theorem shaBlock_eq_work : shaBlock = blockWork := (Eq.symm blockWork_eq_fun)
end Solidity.Hashes.ShaRounds


namespace Solidity.Hashes.ShaStream

structure State where
  h : List Nat
  pendingRev : List Nat
  count : Nat

def start (h : List Nat) : State := ⟨h, [], 0⟩

def push (s : State) (byte : Nat) : State :=
  if s.count = 63 then start (shaBlock s.h (byte :: s.pendingRev).reverse)
  else ⟨s.h, byte :: s.pendingRev, s.count + 1⟩

def tail (n : Nat) : List Nat :=
  [128] ++ List.replicate ((119 - n % 64) % 64) 0 ++ beBytes 8 (8 * n)

def finish (n : Nat) (s : State) : List Nat :=
  let done := (tail n).foldl push s
  (done.h.map (beBytes 4)).flatten

private theorem fold_short (s : State) (xs : List Nat)
    (bound : s.count + xs.length < 64) :
    xs.foldl push s = ⟨s.h, xs.reverse ++ s.pendingRev, s.count + xs.length⟩ := by
  induction xs generalizing s with
  | nil => cases s; simp
  | cons b xs ih =>
    have hn : s.count ≠ 63 := by
      simp only [List.length_cons] at bound
      omega
    have ht : (push s b).count + xs.length < 64 := by
      simp only [push, if_neg hn]
      simp only [List.length_cons] at bound
      omega
    rw [List.foldl_cons, ih (push s b) ht]
    simp [push, hn, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm]

private theorem fold_block (xs h : List Nat) (len : xs.length = 64) :
    xs.foldl push (start h) = start (shaBlock h xs) := by
  have hd : (xs.drop 63).length = 1 := by simp [List.length_drop, len]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hd
  have hp : (xs.take 63).length = 63 := List.length_take_of_le (by omega)
  have he : xs.take 63 ++ [b] = xs := by
    simpa [hb] using List.take_append_drop 63 xs
  have hr : (b :: (xs.take 63).reverse).reverse = xs := by simpa using he
  calc
    xs.foldl push (start h) =
        [b].foldl push ((xs.take 63).foldl push (start h)) := by
      rw [← List.foldl_append, he]
    _ = start (shaBlock h xs) := by
      rw [fold_short (start h) (xs.take 63) (by simp [start, hp])]
      simp [push, start, hp, hr]

private theorem fold_aligned (k : Nat) (data h : List Nat)
    (len : data.length = k * 64) :
    data.foldl push (start h) = start ((blocks k data).foldl shaBlock h) := by
  induction k generalizing data h with
  | zero =>
    have hd : data = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hd, blocks, start]
  | succ k ih =>
    have hn : ¬ data.isEmpty := by
      simp only [List.isEmpty_iff_length_eq_zero]
      omega
    have ht : (data.take 64).length = 64 := List.length_take_of_le (by omega)
    have hd : (data.drop 64).length = k * 64 := by
      simp only [List.length_drop]
      omega
    calc
      data.foldl push (start h) =
          (data.drop 64).foldl push ((data.take 64).foldl push (start h)) := by
        rw [← List.foldl_append, List.take_append_drop]
      _ = (data.drop 64).foldl push (start (shaBlock h (data.take 64))) := by
        rw [fold_block (data.take 64) h ht]
      _ = start ((blocks k (data.drop 64)).foldl shaBlock
          (shaBlock h (data.take 64))) := ih _ _ hd
      _ = start ((blocks (k + 1) data).foldl shaBlock h) := by
        simp [blocks, hn]

private theorem padded_aligned (msg : List Nat) :
    (pad false msg).length = ((pad false msg).length / 64) * 64 := by
  have hm : (pad false msg).length % 64 = 0 := by
    simp [pad, beBytes] <;> omega
  simpa [hm] using (Nat.mod_add_div' (pad false msg).length 64).symm

/-- Exact unrestricted-Nat agreement; there is no byte-range premise. -/
theorem finish_fold (msg : List Nat) :
    finish msg.length (msg.foldl push (start shaH0)) = sha256 msg := by
  have hp : msg ++ tail msg.length = pad false msg := by
    simp [tail, pad, List.append_assoc]
  change (((tail msg.length).foldl push (msg.foldl push (start shaH0))).h.map
    (beBytes 4)).flatten = sha256 msg
  rw [← List.foldl_append, hp,
    fold_aligned ((pad false msg).length / 64) (pad false msg) shaH0 (padded_aligned msg)]
  rfl

end Solidity.Hashes.ShaStream

namespace Solidity.Hashes
/-- Incremental execution; the reference message and padding stay unchanged. -/
private def sha256Stream (msg : List Nat) : List Nat :=
  ShaStream.finish msg.length (msg.foldl ShaStream.push (ShaStream.start shaH0))
@[csimp] private theorem sha256_eq_stream : sha256 = sha256Stream := by
  funext msg
  exact (ShaStream.finish_fold msg).symm
end Solidity.Hashes
