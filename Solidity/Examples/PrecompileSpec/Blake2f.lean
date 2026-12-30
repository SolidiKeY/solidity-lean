import Solidity.Precompiles.Blake2f

/-! # `BLAKE2F` (0x09) against RFC 7693 and EIP-152

`F` is the compression function of RFC 7693, section 3.2, on `BitVec 64`, and `run` is EIP-152's
byte interface to it. `blake2f_eq_run` proves the executable model equal to `run` on every input,
and `call_eq` adds the gas limit. The reference shares no helper with the model. -/

namespace Solidity.Examples.PrecompileSpec.Blake2f

/-! ## The reference: RFC 7693 -/

abbrev Word := BitVec 64

/-- Section 2.6: the first 64 bits of the fractional parts of the square roots of the first eight
primes (`iv_spec`). -/
def IV : Vector Word 8 := #v[
  0x6A09E667F3BCC908, 0xBB67AE8584CAA73B, 0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1,
  0x510E527FADE682D1, 0x9B05688C2B3E6C1F, 0x1F83D9ABFB41BD6B, 0x5BE0CD19137E2179]

/-- Section 2.7: the message schedule. -/
def SIGMA : Vector (Vector (Fin 16) 16) 10 := #v[
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  #v[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
  #v[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
  #v[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
  #v[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
  #v[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
  #v[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
  #v[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
  #v[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
  #v[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]

/-- Section 3.1: the mixing function, one assignment per line. -/
def G (v : Vector Word 16) (a b c d : Fin 16) (x y : Word) : Vector Word 16 :=
  let v := v.set a (v[a] + v[b] + x)
  let v := v.set d ((v[d] ^^^ v[a]).rotateRight 32)
  let v := v.set c (v[c] + v[d])
  let v := v.set b ((v[b] ^^^ v[c]).rotateRight 24)
  let v := v.set a (v[a] + v[b] + y)
  let v := v.set d ((v[d] ^^^ v[a]).rotateRight 16)
  let v := v.set c (v[c] + v[d])
  v.set b ((v[b] ^^^ v[c]).rotateRight 63)

/-- Section 3.2: round `i`, four column steps and four diagonal steps. -/
def round (m : Vector Word 16) (i : Nat) (v : Vector Word 16) : Vector Word 16 :=
  let s := SIGMA[i % 10]'(Nat.mod_lt _ (by decide))
  let v := G v 0 4 8 12 m[s[0]] m[s[1]]
  let v := G v 1 5 9 13 m[s[2]] m[s[3]]
  let v := G v 2 6 10 14 m[s[4]] m[s[5]]
  let v := G v 3 7 11 15 m[s[6]] m[s[7]]
  let v := G v 0 5 10 15 m[s[8]] m[s[9]]
  let v := G v 1 6 11 12 m[s[10]] m[s[11]]
  let v := G v 2 7 8 13 m[s[12]] m[s[13]]
  G v 3 4 9 14 m[s[14]] m[s[15]]

/-- Section 3.2: the working vector before the first round, for the 128-bit byte counter `t`. -/
def start (h : Vector Word 8) (t : Nat) (f : Bool) : Vector Word 16 :=
  let v : Vector Word 16 := h ++ IV
  let v := v.set 12 (v[12] ^^^ BitVec.ofNat 64 t)
  let v := v.set 13 (v[13] ^^^ BitVec.ofNat 64 (t / 2 ^ 64))
  if f then v.set 14 (v[14] ^^^ 0xFFFFFFFFFFFFFFFF) else v

/-- Section 3.2: the compression function, with EIP-152's number of rounds `r`. -/
def F (r : Nat) (h : Vector Word 8) (m : Vector Word 16) (t : Nat) (f : Bool) : Vector Word 8 :=
  let v := Nat.fold r (fun i _ v => round m i v) (start h t f)
  Vector.ofFn fun i : Fin 8 => h[i] ^^^ v[i.val] ^^^ v[i.val + 8]

/-! ## The reference: EIP-152 -/

/-- The number a little-endian byte string denotes. -/
def le : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * le bs

/-- The eight little-endian bytes of a word. -/
def wordBytes (w : Word) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat (w.toNat / 256 ^ i)

/-- `d[start : start + len]`. -/
def field (d : List UInt8) (start len : Nat) : List UInt8 := (d.drop start).take len

/-- `[4 rounds (big-endian)][64 h][128 m][16 t][1 f]`, 213 bytes exactly, `f` being 0 or 1. -/
def run (d : List UInt8) : Option (List UInt8) :=
  if d.length = 213 then
    let r := le (field d 0 4).reverse
    let h := Vector.ofFn fun i : Fin 8 => BitVec.ofNat 64 (le (field d (4 + 8 * i) 8))
    let m := Vector.ofFn fun i : Fin 16 => BitVec.ofNat 64 (le (field d (68 + 8 * i) 8))
    let t := le (field d 196 16)
    match field d 212 1 with
    | [0] => some ((F r h m t false).toList.flatMap wordBytes)
    | [1] => some ((F r h m t true).toList.flatMap wordBytes)
    | _ => none
  else none

/-- A call with gas limit `g`: one unit per round; a malformed input or too little gas fails. The
result is the output and the gas left. -/
def call (g : Nat) (d : List UInt8) : Option (List UInt8 × Nat) :=
  let r := le (field d 0 4).reverse
  if r ≤ g then (run d).map fun o => (o, g - r) else none

/-- The constants are the ones section 2.6 defines: `n * 2 ^ 64 + IV[i]` is the integer square root
of `p * 2 ^ 128`. -/
theorem iv_spec : ∀ i : Fin 8,
    let p := #v[2, 3, 5, 7, 11, 13, 17, 19][i]
    let s := #v[1, 1, 2, 2, 3, 3, 4, 4][i] * 2 ^ 64 + IV[i].toNat
    s ^ 2 ≤ p * 2 ^ 128 ∧ p * 2 ^ 128 < (s + 1) ^ 2 := by decide +kernel

/-- Every row of the schedule is a permutation of the sixteen message words. -/
theorem sigma_perm : ∀ r : Fin 10, ∀ j : Fin 16, j ∈ SIGMA[r] := by decide +kernel

/-! ## The compression function -/

section Agreement
open Solidity.Precompiles (ofBE readNat readPad toBE)
open Solidity.Precompiles.Blake2f (mix rotr leWord compress blake2f flag gas rounds)

/-- A reference vector in the representation of the model. -/
def enc {n : Nat} (v : Vector Word n) : Array UInt64 := v.toArray.map UInt64.ofBitVec

theorem enc_get {n : Nat} (v : Vector Word n) (i : Nat) (h : i < n) :
    (enc v)[i]! = UInt64.ofBitVec v[i] := by
  simp [enc, h]

theorem enc_set {n : Nat} (v : Vector Word n) (i : Nat) (h : i < n) (x : UInt64) :
    (enc v).set! i x = enc (v.set i x.toBitVec) := by
  rw [enc, enc, Array.set!_eq_setIfInBounds, Array.setIfInBounds_def,
    dif_pos (by simpa using h), Vector.toArray_set, Array.map_set]

/-- `v` with the four entries a mixing step touches. -/
def put (v : Vector Word 16) (a b c d : Fin 16) (p q r s : Word) : Vector Word 16 :=
  (((v.set a p).set b q).set c r).set d s

theorem G_eq (v : Vector Word 16) (a b c d : Fin 16) (x y : Word) (h : [a, b, c, d].Nodup) :
    G v a b c d x y =
      let p := v[a] + v[b] + x
      let s := (v[d] ^^^ p).rotateRight 32
      let r := v[c] + s
      let q := (v[b] ^^^ r).rotateRight 24
      let p := p + q + y
      let s := (s ^^^ p).rotateRight 16
      let r := r + s
      put v a b c d p ((q ^^^ r).rotateRight 63) r s := by
  simp only [List.nodup_cons, List.mem_cons, not_or, Fin.ext_iff, List.not_mem_nil] at h
  obtain ⟨⟨ab, ac, ad, -⟩, ⟨bc, bd, -⟩, ⟨cd, -⟩, -⟩ := h
  have get (p q r s : Word) : (put v a b c d p q r s)[a] = p ∧ (put v a b c d p q r s)[b] = q ∧
      (put v a b c d p q r s)[c] = r ∧ (put v a b c d p q r s)[d] = s := by
    simp only [put, Fin.getElem_fin, Vector.getElem_set, Ne.symm ab, Ne.symm ac, Ne.symm ad,
      Ne.symm bc, Ne.symm bd, Ne.symm cd, if_true, if_false, and_self]
  have set (p q r s x : Word) : (put v a b c d p q r s).set a x = put v a b c d x q r s ∧
      (put v a b c d p q r s).set b x = put v a b c d p x r s ∧
      (put v a b c d p q r s).set c x = put v a b c d p q x s ∧
      (put v a b c d p q r s).set d x = put v a b c d p q r x := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Vector.ext <;> intro i hi <;>
      simp only [put, Vector.getElem_set] <;> grind
  have put_put (p q r s p' q' r' s' : Word) :
      put (put v a b c d p q r s) a b c d p' q' r' s' = put v a b c d p' q' r' s' := by
    show ((((put v a b c d p q r s).set a p').set b q').set c r').set d s' = _
    simp only [set]
  have self : v = put v a b c d v[a] v[b] v[c] v[d] := by
    simp only [put, Fin.getElem_fin, Vector.set_getElem_self]
  generalize v[a] = p, v[b] = q, v[c] = r, v[d] = s at self
  generalize hw : put v a b c d p q r s = w at self
  subst self
  rw [← hw]
  simp only [G, get, set, put_put]

theorem mix_eq (v : Vector Word 16) (a b c d : Fin 16) (x y : Word) (h : [a, b, c, d].Nodup) :
    mix (enc v) a b c d (.ofBitVec x) (.ofBitVec y) = enc (G v a b c d x y) := by
  have r32 (x : Word) : rotr (.ofBitVec x) 32 = .ofBitVec (x.rotateRight 32) := rfl
  have r24 (x : Word) : rotr (.ofBitVec x) 24 = .ofBitVec (x.rotateRight 24) := rfl
  have r16 (x : Word) : rotr (.ofBitVec x) 16 = .ofBitVec (x.rotateRight 16) := rfl
  have r63 (x : Word) : rotr (.ofBitVec x) 63 = .ofBitVec (x.rotateRight 63) := rfl
  simp only [G_eq v a b c d x y h, put, mix, enc_get _ _ (Fin.isLt _), ← UInt64.ofBitVec_add,
    ← UInt64.ofBitVec_xor, r32, r24, r16, r63, enc_set _ _ (Fin.isLt _), Fin.getElem_fin]

theorem sigma_eq : ∀ r : Fin 10, ∀ j : Fin 16,
    (Precompiles.Blake2f.sigma[r.val]!)[j.val]! = (SIGMA[r][j]).val := by decide +kernel

theorem round_eq (m v : Vector Word 16) (i : Nat) :
    Precompiles.Blake2f.round (enc m) (enc v) Precompiles.Blake2f.sigma[i % 10]! =
      enc (round m i v) := by
  have s (j : Nat) (hj : j < 16) := sigma_eq ⟨i % 10, Nat.mod_lt _ (by decide)⟩ ⟨j, hj⟩
  simp only [Precompiles.Blake2f.round, Nat.reduceMul, Nat.reduceAdd, s 0 (by decide),
    s 1 (by decide), s 2 (by decide), s 3 (by decide), s 4 (by decide), s 5 (by decide),
    s 6 (by decide), s 7 (by decide), s 8 (by decide), s 9 (by decide), s 10 (by decide),
    s 11 (by decide), s 12 (by decide), s 13 (by decide), s 14 (by decide), s 15 (by decide),
    enc_get m _ (Fin.isLt _)]
  have g (v : Vector Word 16) (a b c d : Fin 16) (h) (x y : Word) := mix_eq v a b c d x y h
  rw [show mix (enc v) 0 4 8 12 _ _ = _ from g v 0 4 8 12 (by decide) _ _,
    show mix (enc _) 1 5 9 13 _ _ = _ from g _ 1 5 9 13 (by decide) _ _,
    show mix (enc _) 2 6 10 14 _ _ = _ from g _ 2 6 10 14 (by decide) _ _,
    show mix (enc _) 3 7 11 15 _ _ = _ from g _ 3 7 11 15 (by decide) _ _,
    show mix (enc _) 0 5 10 15 _ _ = _ from g _ 0 5 10 15 (by decide) _ _,
    show mix (enc _) 1 6 11 12 _ _ = _ from g _ 1 6 11 12 (by decide) _ _,
    show mix (enc _) 2 7 8 13 _ _ = _ from g _ 2 7 8 13 (by decide) _ _,
    show mix (enc _) 3 4 9 14 _ _ = _ from g _ 3 4 9 14 (by decide) _ _]
  rfl

theorem rounds_eq (m v : Vector Word 16) (r : Nat) :
    (List.range r).foldl (fun v i => Precompiles.Blake2f.round (enc m) v
        Precompiles.Blake2f.sigma[i % 10]!) (enc v) =
      enc (Nat.fold r (fun i _ v => round m i v) v) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ, List.foldl_append, ih, Nat.fold_succ, List.foldl_cons, List.foldl_nil,
      round_eq]

/-- The model's compression function is the RFC's, for every number of rounds. -/
theorem compress_eq (r : Nat) (h : Vector Word 8) (m : Vector Word 16) (t : Nat) (f : Bool) :
    compress r (enc h) (enc m) (.ofBitVec (.ofNat 64 t)) (.ofBitVec (.ofNat 64 (t / 2 ^ 64))) f =
      enc (F r h m t f) := by
  have iv4 : Precompiles.Blake2f.iv[4]! = .ofBitVec (h ++ IV)[12] := by
    rw [Vector.getElem_append_right (by decide) (by decide)]; rfl
  have iv5 : Precompiles.Blake2f.iv[5]! = .ofBitVec (h ++ IV)[13] := by
    rw [Vector.getElem_append_right (by decide) (by decide)]; rfl
  have app : enc h ++ Precompiles.Blake2f.iv = enc (h ++ IV) := by
    rw [enc, enc, Vector.toArray_append, Array.map_append]; rfl
  have st : (let v := enc h ++ Precompiles.Blake2f.iv
      let v := (v.set! 12 (Precompiles.Blake2f.iv[4]! ^^^ .ofBitVec (.ofNat 64 t))).set! 13
        (Precompiles.Blake2f.iv[5]! ^^^ .ofBitVec (.ofNat 64 (t / 2 ^ 64)))
      if f then v.set! 14 (~~~ v[14]!) else v) = enc (start h t f) := by
    simp only [app, iv4, iv5, enc_set (n := 16) _ 12 (by decide),
      enc_set (n := 16) _ 13 (by decide),
      enc_get (n := 16) _ 14 (by decide), enc_set (n := 16) _ 14 (by decide)]
    have h13 (x) : ((h ++ IV).set 12 x)[13] = (h ++ IV)[13] :=
      Vector.getElem_set_ne (by decide) (by decide) (by decide)
    cases f <;> simp only [start, h13, UInt64.toBitVec_xor, UInt64.toBitVec_not,
      ← BitVec.xor_allOnes, if_true, if_false, Bool.false_eq_true]
    rfl
  simp only [compress] at st ⊢
  rw [st, rounds_eq]
  apply Array.ext
  · simp [enc]
  · intro i hi _
    have hi : i < 8 := by simpa using hi
    simp [enc_get _ _ hi, enc_get _ i (Nat.lt_add_right 8 hi),
      enc_get _ (i + 8) (Nat.add_lt_add_right hi 8)]
    simp [F, enc]

/-! ## The byte interface -/

theorem le_append (a b : List UInt8) : le (a ++ b) = le a + 256 ^ a.length * le b := by
  induction a with
  | nil => simp [le]
  | cons x a ih => simp [le, ih, Nat.pow_succ, Nat.mul_add, Nat.add_assoc]; grind

theorem le_lt (a : List UInt8) : le a < 256 ^ a.length := by
  induction a with
  | nil => simp [le]
  | cons x a ih => have := x.toNat_lt; simp only [le, List.length_cons, Nat.pow_succ]; omega

/-- The model's big-endian value reads a reversed string as little-endian. -/
theorem ofBE_reverse (a : List UInt8) : ofBE (a.map UInt8.toNat).reverse = le a := by
  rw [ofBE, Hashes.ofBytes, List.foldl_reverse]
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.map_cons, List.foldr_cons, ih, le, Nat.add_comm]

theorem leWord_eq (d : List UInt8) (s : Nat) :
    leWord (d.map UInt8.toNat) s = .ofBitVec (.ofNat 64 (le (field d s 8))) := by
  rw [leWord, ← List.map_drop, ← List.map_take, ofBE_reverse]; rfl

theorem readNat_eq (d : List UInt8) (s len : Nat) (h : s + len ≤ d.length) :
    readNat d s len = le (field d s len).reverse := by
  have : len - ((d.drop s).take len).length = 0 := by simp; omega
  rw [← ofBE_reverse, List.map_reverse, List.reverse_reverse]
  simp only [readNat, readPad, field, List.length_map, this, List.replicate_zero, List.append_nil]

theorem wordBytes_eq (w : Word) : (toBE 8 (UInt64.ofBitVec w).toNat).reverse = wordBytes w := by
  simp only [toBE, Hashes.beBytes, wordBytes, List.map_reverse, List.reverse_reverse, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [Nat.shiftRight_eq_div_pow, Nat.pow_mul, ← UInt8.toNat_inj]

theorem counter_eq (d : List UInt8) (h : d.length = 213) :
    let t := le (field d 196 16)
    leWord (d.map UInt8.toNat) 196 = .ofBitVec (.ofNat 64 t) ∧
      leWord (d.map UInt8.toNat) 204 = .ofBitVec (.ofNat 64 (t / 2 ^ 64)) := by
  have split : field d 196 16 = field d 196 8 ++ field d 204 8 := by
    simp only [field]; rw [← List.take_append_drop 8 ((d.drop 196).take 16)]
    simp [List.take_take, List.drop_take]
  have len : (field d 196 8).length = 8 := by simp [field, h]
  have lt := le_lt (field d 196 8)
  simp only [leWord_eq, split, le_append, len] at lt ⊢
  constructor <;> congr 1 <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_ofNat] <;> omega

/-- The executable precompile is EIP-152's function, on every input. -/
theorem blake2f_eq_run (d : List UInt8) : blake2f d = run d := by
  by_cases h : d.length = 213
  · obtain ⟨b, hb⟩ : ∃ b, field d 212 1 = [b] :=
      List.length_eq_one_iff.mp (by simp [field, h])
    have hf : flag d = b.toNat := by rw [flag, readNat_eq d 212 1 (by omega), hb]; simp [le]
    have hr : rounds d = le (field d 0 4).reverse := readNat_eq d 0 4 (by omega)
    have words (n s : Nat) : ((List.range n).toArray.map fun i =>
        leWord (d.map UInt8.toNat) (s + 8 * i)) =
          enc (Vector.ofFn fun i : Fin n => BitVec.ofNat 64 (le (field d (s + 8 * i) 8))) := by
      apply Array.ext
      · simp [enc]
      · intro i _ _
        simp only [enc, leWord_eq, Array.getElem_map, List.getElem_toArray, List.getElem_range,
          Vector.getElem_toArray, Vector.getElem_ofFn]
    have out (v : Vector Word 8) : ((enc v).toList.flatMap fun w => (toBE 8 w.toNat).reverse) =
        v.toList.flatMap wordBytes := by
      simp only [enc, Array.toList_map, List.flatMap_map, wordBytes_eq]; rfl
    simp only [blake2f, run, h, hf, hr, words, counter_eq d h, compress_eq, out, hb]
    split <;> rename_i hm
    · have : b ≠ 0 ∧ b ≠ 1 := by constructor <;> rintro rfl <;> simp at hm
      split <;> simp_all
    · have : b = 0 ∨ b = 1 := by simp only [← UInt8.toNat_inj]; simp; omega
      rcases this with rfl | rfl <;> simp
  · simp [blake2f, run, h]

/-! ## Laws for callers -/

/-- EIP-152's two checks: a call succeeds exactly on 213 bytes ending in 0 or 1. -/
theorem blake2f_isSome_iff (d : List UInt8) :
    (blake2f d).isSome ↔ d.length = 213 ∧ (d[212]? = some 0 ∨ d[212]? = some 1) := by
  rw [blake2f_eq_run, run]
  by_cases h : d.length = 213
  · have : field d 212 1 = [d[212]] := by
      rw [field, List.drop_eq_getElem_cons (by omega)]; rfl
    simp only [h, if_true, this, true_and, List.getElem?_eq_getElem (show 212 < d.length by omega)]
    split <;> simp_all
  · simp [h]

/-- With no round the chaining value cancels and the message is not read: the output is the
initialization vector with the counter and the final-block flag. -/
theorem F_zero (h : Vector Word 8) (m : Vector Word 16) (t : Nat) (f : Bool) :
    F 0 h m t f = #v[IV[0], IV[1], IV[2], IV[3], IV[4] ^^^ BitVec.ofNat 64 t,
      IV[5] ^^^ BitVec.ofNat 64 (t / 2 ^ 64), if f then ~~~IV[6] else IV[6], IV[7]] := by
  apply Vector.ext
  intro i hi
  have lo : (h ++ IV)[i] = h[i] := Vector.getElem_append_left hi
  have up : (h ++ IV)[i + 8] = IV[i] := by
    rw [Vector.getElem_append_right (by omega) (by omega)]; simp only [Nat.add_sub_cancel]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases f <;>
    simp only [Nat.zero_add, Nat.reduceAdd] at lo up <;>
    simp [F, start, Vector.getElem_set, lo, up, ← BitVec.xor_allOnes, ← BitVec.xor_assoc]

/-- The final-block flag complements word 14 of the starting vector and nothing else. -/
theorem start_final (h : Vector Word 8) (t : Nat) :
    start h t true = (start h t false).set 14 (~~~(start h t false)[14]) := by
  simp only [start, if_true, ← BitVec.xor_allOnes, if_false, Bool.false_eq_true]; rfl

/-- For every number of rounds, the final block runs the same rounds and output step as another
block, from the starting vector with word 14 complemented. -/
theorem F_final (r : Nat) (h : Vector Word 8) (m : Vector Word 16) (t : Nat) :
    F r h m t true =
      let v := Nat.fold r (fun i _ v => round m i v)
        ((start h t false).set 14 (~~~(start h t false)[14]))
      Vector.ofFn fun i : Fin 8 => h[i] ^^^ v[i.val] ^^^ v[i.val + 8] := by
  rw [F, start_final]

/-- With no round the flag always changes the output. -/
theorem F_zero_final_ne (h : Vector Word 8) (m : Vector Word 16) (t : Nat) :
    F 0 h m t true ≠ F 0 h m t false := by
  rw [F_zero, F_zero]
  intro e
  have e : ~~~IV[6] = IV[6] := congrArg (fun v : Vector Word 8 => v[6]) e
  exact absurd e (by decide)

/-- With zero rounds the precompile's output depends only on the counter and the flag: the 192
bytes of chaining value and message are ignored. -/
theorem blake2f_zero_rounds (d e : List UInt8) (hd : d.length = 213) (he : e.length = 213)
    (rd : field d 0 4 = [0, 0, 0, 0]) (re : field e 0 4 = [0, 0, 0, 0])
    (tail : d.drop 196 = e.drop 196) : blake2f d = blake2f e := by
  have t : field d 196 16 = field e 196 16 := by rw [field, field, tail]
  have f : field d 212 1 = field e 212 1 := by
    have := congrArg (List.drop 16) tail
    rw [List.drop_drop, List.drop_drop] at this; rw [field, field, this]
  have z : le [0, 0, 0, 0].reverse = 0 := rfl
  simp only [blake2f_eq_run, run, hd, he, if_true, rd, re, t, f, z, F_zero]

/-- The model's charge is the number of rounds the input asks for once the field is there. -/
theorem gas_eq (d : List UInt8) (h : 4 ≤ d.length) : gas d = le (field d 0 4).reverse :=
  readNat_eq d 0 4 h

/-- Under every gas limit, the model's output and charge give EIP-152's call. -/
theorem call_eq (g : Nat) (d : List UInt8) :
    (if gas d ≤ g then (blake2f d).map fun o => (o, g - gas d) else none) = call g d := by
  by_cases h : d.length = 213
  · rw [gas_eq d (by omega), blake2f_eq_run]; rfl
  · simp [call, blake2f_eq_run, run, h]

/-- The EVM's gas limit: a well-formed input succeeds exactly when the limit covers its rounds. -/
theorem call_isSome_iff (g : Nat) (d : List UInt8) :
    (call g d).isSome ↔ le (field d 0 4).reverse ≤ g ∧ (blake2f d).isSome := by
  rw [call, blake2f_eq_run]; split <;> rename_i h <;> simp [h]

/-- The charge fits in the four-byte field, for every input. -/
theorem gas_lt (d : List UInt8) : gas d < 2 ^ 32 := by
  have e : gas d = le ((d.take 4 ++ List.replicate (4 - (d.take 4).length) 0).reverse) := by
    rw [← ofBE_reverse]
    simp [gas, rounds, readNat, readPad]
  have := le_lt ((d.take 4 ++ List.replicate (4 - (d.take 4).length) 0).reverse)
  simp only [List.length_reverse, List.length_append, List.length_replicate] at this
  rw [e]; have l : (d.take 4).length ≤ 4 := by simp; omega
  rwa [Nat.add_sub_of_le l] at this

/-! ## Boundary controls -/

/-- `n` zero bytes, then `f`. -/
def zeros (n : Nat) (f : UInt8) : List UInt8 := List.replicate n 0 ++ [f]

-- Empty, short (one byte, no flag byte) and overlong inputs fail; 213 bytes succeed.
example : blake2f [] = none := by decide
example : blake2f [1] = none := by decide
example : blake2f (zeros 211 1) = none := by decide +kernel
example : blake2f (zeros 213 1) = none := by decide +kernel
example : (blake2f (zeros 212 1)).isSome := by decide +kernel
-- The flag byte must be 0 or 1.
example : (blake2f (zeros 212 0)).isSome := by decide +kernel
example : blake2f (zeros 212 2) = none := by decide +kernel
example : blake2f (zeros 212 255) = none := by decide +kernel
-- Gas is read before validation, with a short header padded on the right. EIP-152 prices only
-- 213-byte inputs, and `call_eq` shows that a call cannot tell.
example : gas [] = 0 := by decide
example : gas [1] = 16777216 ∧ le (field [1] 0 4).reverse = 1 := by decide

/-- The largest header, `2 ^ 32 - 1` rounds. -/
def longest : List UInt8 := [255, 255, 255, 255] ++ zeros 208 1

-- One unit of gas too little fails; the exact amount succeeds (not evaluated: by the laws).
example : gas longest = 4294967295 := by decide +kernel
example : call 4294967294 longest = none := by decide +kernel
example : (call 4294967295 longest).isSome := by
  rw [call_isSome_iff, blake2f_isSome_iff]; decide +kernel

/-! ## Test vectors

The two digests were computed with Python's `hashlib.blake2b` for this file. The input bytes are
written out from RFC 7693, section 3.3: `chain` is `IV` with the parameter block `0x01010040` for an
unkeyed 64-byte digest. Twelve rounds use every row of `SIGMA`. The kernel checks the first. -/

open Solidity.Precompiles (ofHex)

def chain : List UInt8 := ofHex "48c9bdf267e6096a3ba7ca8485ae67bb2bf894fe72f36e3cf1361d5f3af54fa5d182e6ad7f520e511f6c3e2b8c68059b6bbd41fbabd9831f79217e1319cde05b"

def bytes (start len : Nat) : List UInt8 := (List.range' start len).map UInt8.ofNat

/-- The compression input for one block of the message, padded with zeros. -/
def block (h m : List UInt8) (t : UInt8) (f : UInt8) : List UInt8 :=
  [0, 0, 0, 12] ++ h ++ (m ++ List.replicate (128 - m.length) 0) ++ zeros 0 t ++ zeros 15 f

-- BLAKE2b-512 of the bytes 0, …, 99: one final block.
example : blake2f (block chain (bytes 0 100) 100 1) = some (ofHex
    "6f793eb4374a48b0775acaf9adcf8e45e54270c9475f004ad8d5973e2aca52747ff4ed04ae967275b9f9eb0e1ff75fb4f794fa8be9add7a41304868d103fab10") := by
  decide +kernel

-- BLAKE2b-512 of the bytes 0, …, 199: a block that is not final, then the final one.
#guard ((blake2f (block chain (bytes 0 128) 128 0)).bind fun h =>
    blake2f (block h (bytes 128 72) 200 1)) == some (ofHex
    "fb3c1f0f56a56f8e316fdf5d853c8c872c39635d083634c3904fc3ac07d1b578e85ff0e480e92d44ade33b62e893ee32343e79ddf6ef292e89b582d312502314")

end Agreement
end Solidity.Examples.PrecompileSpec.Blake2f

/-- info: 'Solidity.Examples.PrecompileSpec.Blake2f.blake2f_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.PrecompileSpec.Blake2f.blake2f_eq_run
/-- info: 'Solidity.Examples.PrecompileSpec.Blake2f.call_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.PrecompileSpec.Blake2f.call_eq
/-- info: 'Solidity.Examples.PrecompileSpec.Blake2f.blake2f_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.PrecompileSpec.Blake2f.blake2f_isSome_iff
/-- info: 'Solidity.Examples.PrecompileSpec.Blake2f.blake2f_zero_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.PrecompileSpec.Blake2f.blake2f_zero_rounds
/-- info: 'Solidity.Examples.PrecompileSpec.Blake2f.F_zero_final_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.PrecompileSpec.Blake2f.F_zero_final_ne
/-- info: 'Solidity.Examples.PrecompileSpec.Blake2f.F_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.PrecompileSpec.Blake2f.F_final
/-- info: 'Solidity.Examples.PrecompileSpec.Blake2f.call_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.PrecompileSpec.Blake2f.call_isSome_iff
