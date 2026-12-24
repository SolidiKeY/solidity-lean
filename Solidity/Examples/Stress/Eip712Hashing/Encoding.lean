import Solidity.RevertBytes
import Solidity.Semantics.AllocBytes

/-!
# EIP-712's `encodeData`, and how far it is injective

`Value.enc` is the encoder the specification describes, written over byte lists without
the contract: an atomic member is its word, a `string`, a struct and an array are hashes.
`Value.enc_inj`: values of one type with one encoding are equal, or two different strings
hashed on the way, one for each side, collide.
-/

namespace Solidity.Examples.Stress.Eip712Hashing
open Solidity Semantics

abbrev Word := PrimTy.uint.Denote

theorem word_range (v : Word) : 0 ≤ v.1 ∧ v.1 < 2 ^ 256 := by
  have h := v.2
  simp only [PrimTy.inRange, decide_eq_true_eq] at h
  exact ⟨h.1, by omega⟩

/-- `keccak256` of a byte string, as the model computes it. -/
def hashBytes (bs : List UInt8) : Word := keccakBytes (bs.map fun b => (b.toNat : Int))
/-- A word's 32 bytes, big-endian. -/
def word32 (w : Word) : List UInt8 := Semantics.wordBytes w.1.toNat

theorem word32_length (w : Word) : (word32 w).length = 32 := by simp [word32, wordBytes]

theorem word32_inj {a b : Word} (h : word32 a = word32 b) : a = b := by
  have dig : ∀ k < 32, a.1.toNat / 256 ^ k % 256 = b.1.toNat / 256 ^ k % 256 := fun k hk => by
    have := congrArg (·[31 - k]?) h
    simp only [word32, wordBytes, List.getElem?_map, List.getElem?_range (show 31 - k < 32 by omega),
      Option.map_some, Option.some.injEq, show 31 - (31 - k) = k by omega] at this
    have d (n : Nat) : (n % 256).toUInt8.toNat = n % 256 := UInt8.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide))
    simpa only [d] using congrArg UInt8.toNat this
  have low : ∀ k ≤ 32, a.1.toNat % 256 ^ k = b.1.toNat % 256 ^ k := fun k => by
    induction k with
    | zero => intro _; simp [Nat.mod_one]
    | succ k ih => intro hk; rw [Nat.pow_succ, Nat.mod_mul, Nat.mod_mul, ih (by omega), dig k (by omega)]
  have l := low 32 (Nat.le_refl _)
  have ra := (word_range a); have rb := (word_range b)
  apply Subtype.ext
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at l
  omega

/-- A value as EIP-712's `encodeData` sees it: an atomic word, a `string` or `bytes`, a struct with its
encoded type, or an array. -/
inductive Value
  | word (w : Word)
  | bytes (bs : List UInt8)
  | struct (type : List UInt8) (members : List Value)
  | array (elems : List Value)

mutual
/-- `encodeData` of one member: 32 bytes, a hash for every shape but the atomic one. -/
def Value.enc : Value → List UInt8
  | .word w => word32 w
  | .bytes bs => word32 (hashBytes bs)
  | .struct t ms => word32 (hashBytes (word32 (hashBytes t) ++ encs ms))
  | .array es => word32 (hashBytes (encs es))
def encs : List Value → List UInt8
  | [] => []
  | v :: vs => v.enc ++ encs vs
end

mutual
/-- The strings hashed on the way, type strings aside. -/
def Value.hashed : Value → List (List UInt8)
  | .word _ => []
  | .bytes bs => [bs]
  | .struct t ms => (word32 (hashBytes t) ++ encs ms) :: hasheds ms
  | .array es => encs es :: hasheds es
def hasheds : List Value → List (List UInt8)
  | [] => []
  | v :: vs => v.hashed ++ hasheds vs
end

mutual
/-- Two values of one type, as far as encoding needs it: structs have one type and as many
members, arrays may differ in length. -/
def Value.Same : Value → Value → Prop
  | .word _, .word _ => True
  | .bytes _, .bytes _ => True
  | .struct t ms, .struct u ns => t = u ∧ ms.length = ns.length ∧ Sames ms ns
  | .array es, .array fs => Sames es fs
  | _, _ => False
def Sames : List Value → List Value → Prop
  | v :: vs, w :: ws => v.Same w ∧ Sames vs ws
  | _, _ => True
end

/-- Two different strings, one hashed for each side, with one hash. -/
def Collides (ps qs : List (List UInt8)) : Prop := ∃ p ∈ ps, ∃ q ∈ qs, p ≠ q ∧ hashBytes p = hashBytes q

theorem Collides.mono {ps qs ps' qs'} (h : Collides ps qs) (hp : ps ⊆ ps') (hq : qs ⊆ qs') : Collides ps' qs' :=
  let ⟨p, a, q, b, c⟩ := h; ⟨p, hp a, q, hq b, c⟩

theorem Value.enc_length (v : Value) : v.enc.length = 32 := by cases v <;> simp only [enc, word32_length]

theorem hash_split {p q ps qs} (h : hashBytes p = hashBytes q) (k : p = q → P ∨ Collides ps qs) :
    P ∨ Collides (p :: ps) (q :: qs) := by
  by_cases e : p = q
  · exact (k e).imp_right (·.mono (List.subset_cons_self ..) (List.subset_cons_self ..))
  · exact .inr ⟨p, .head _, q, .head _, e, h⟩

mutual
/-- Equal encodings come from equal values, or name two different strings, one hashed for each side, that collide. -/
theorem Value.enc_inj (a b : Value) (s : a.Same b) (h : a.enc = b.enc) : a = b ∨ Collides a.hashed b.hashed := by
  match a with
  | .word _ => cases b with
    | word _ => simp only [Value.enc] at h; exact .inl (congrArg _ (word32_inj h))
    | _ => simp only [Value.Same] at s
  | .bytes _ => cases b with
    | bytes _ =>
      simp only [Value.enc, Value.hashed] at h ⊢
      exact hash_split (word32_inj h) fun e => .inl (congrArg _ e)
    | _ => simp only [Value.Same] at s
  | .struct t ms => cases b with
    | struct u ns =>
      simp only [Value.enc, Value.hashed, Value.Same] at h s ⊢
      obtain ⟨rfl, _, s⟩ := s
      exact hash_split (word32_inj h) fun e => (encs_inj ms ns s (List.append_cancel_left e)).imp_left (congrArg _)
    | _ => simp only [Value.Same] at s
  | .array vs => cases b with
    | array ws =>
      simp only [Value.enc, Value.hashed, Value.Same] at h s ⊢
      exact hash_split (word32_inj h) fun e => (encs_inj vs ws s e).imp_left (congrArg _)
    | _ => simp only [Value.Same] at s
/-- The same for the members of a struct or the elements of an array, encoded one after the other. -/
theorem encs_inj (vs ws : List Value) (s : Sames vs ws) (h : encs vs = encs ws) :
    vs = ws ∨ Collides (hasheds vs) (hasheds ws) := by
  match vs, ws with
  | [], [] => exact .inl rfl
  | [], w :: ws => have := congrArg List.length h; simp [encs, w.enc_length] at this; omega
  | v :: vs, [] => have := congrArg List.length h; simp [encs, v.enc_length] at this
  | v :: vs, w :: ws =>
    simp only [encs, Sames, hasheds] at h s ⊢
    have ⟨h₁, h₂⟩ := List.append_inj h (by rw [v.enc_length, w.enc_length])
    rcases v.enc_inj w s.1 h₁ with rfl | c
    · exact (encs_inj vs ws s.2 h₂).imp (congrArg _) (·.mono (List.subset_append_right ..) (List.subset_append_right ..))
    · exact .inr (c.mono (List.subset_append_left ..) (List.subset_append_left ..))
end
/-- info: 'Solidity.Examples.Stress.Eip712Hashing.Value.enc_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Value.enc_inj

end Solidity.Examples.Stress.Eip712Hashing
