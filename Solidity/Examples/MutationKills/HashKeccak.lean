import Solidity.Hash.Bridge
import Solidity.Hashes
import Solidity.Keccak
import Solidity.Signature

/-!
# Mutation kills: hashing and the KeY signature

Each theorem is a law of a definition of `Hash/`, `Hashes.lean`, `Keccak.lean` or
`Signature.lean` that one small change of the definition breaks, where the modules
mentioning the definition still checked.  The docstrings name the change.
-/

namespace Solidity.MutationKillsHashKeccak

/-- Absorbing no data leaves the sponge state as it is, whatever the block bound.
Mutant: `absorb` returns `[]` on empty data. -/
theorem absorb_nil (k : Nat) (st : List Nat) : Keccak.absorb k st [] = st := by
  cases k <;> rfl

/-- A message one byte short of a block is padded by the single byte that carries both the
domain bits `ds` and the final bit `0x80`.  Mutant: `sponge` pads with `ds` alone. -/
theorem sponge_one_byte_pad (ds : Nat) (msg : List Nat) (h : msg.length % 136 = 135) :
    Keccak.sponge ds msg =
      (((Keccak.absorb ((msg.length + 1) / 136) (List.replicate 25 0)
        (msg ++ [ds ||| 0x80])).take 4).map fun w =>
          (List.range 8).map fun j => (w >>> (8 * j)) % 256).flatten := by
  simp only [Keccak.sponge, h, Nat.reduceSub, if_true, List.length_append, List.length_singleton]

/-- SHA3-256 of 135 bytes `a`, the published function's value on the one-byte padding. -/
theorem sha3_135 : Keccak.ofBytes (Keccak.sponge 0x06 (List.replicate 135 97)) =
    0x8094bb53c44cfb1e67b7c30447f9a1c33696d2463ecc1d9c92538913392843c9 := by
  decide +kernel

/-- Rotating by nothing is the identity.  Mutant: `rotl32 x 0` is `0`. -/
theorem rotl32_zero (x : Nat) : Hashes.rotl32 x 0 = x := rfl

/-- A left rotation of a 32-bit word is a 32-bit word.  Mutant: `rotl32` without its mask. -/
theorem rotl32_lt {x : Nat} (h : x < 2 ^ 32) (n : Nat) : Hashes.rotl32 x n < 2 ^ 32 := by
  unfold Hashes.rotl32
  split
  · exact h
  · exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h)

/-- The hash of the collision counterexample sends every input to the zero word.
Mutant: it sends every input to `1`. -/
theorem constantHash_hash (F : Roadmap.Fixed) (b : Roadmap.Bytes) :
    ((Hash.Bridge.constantHash F).hash b).val = 0 := rfl

/-- An adaptive query sees the earlier answers only: one more answer `a` leaves the queries
made so far and adds the one chosen from the answers before `a`.
Mutant: each query also sees its own answer. -/
theorem lazyQueries_append {α : Type _} (s : List Nat → α) (t : List Nat) (a : Nat) :
    Hash.lazyQueries s (t ++ [a]) = Hash.lazyQueries s t ++ [s t] := by
  simp only [Hash.lazyQueries, List.length_append, List.length_singleton, List.range_succ,
    List.map_append, List.map_cons, List.map_nil, List.take_left']
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.take_append_of_le_length (Nat.le_of_lt (List.mem_range.mp hi))]

/-- An operator KeY's `int` does not have evaluates to `0`.  Mutant: it evaluates to `1`. -/
theorem evalZ_off_zArith (op : BinOp) (h : op.zArith = false) (a b : Int) :
    op.evalZ a b = 0 := by
  cases op <;> first | rfl | cases h

end Solidity.MutationKillsHashKeccak

/-- info: 'Solidity.MutationKillsHashKeccak.absorb_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsHashKeccak.absorb_nil
/-- info: 'Solidity.MutationKillsHashKeccak.sponge_one_byte_pad' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsHashKeccak.sponge_one_byte_pad
/-- info: 'Solidity.MutationKillsHashKeccak.sha3_135' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsHashKeccak.sha3_135
/-- info: 'Solidity.MutationKillsHashKeccak.rotl32_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.MutationKillsHashKeccak.rotl32_zero
/-- info: 'Solidity.MutationKillsHashKeccak.rotl32_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsHashKeccak.rotl32_lt
/-- info: 'Solidity.MutationKillsHashKeccak.constantHash_hash' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsHashKeccak.constantHash_hash
/-- info: 'Solidity.MutationKillsHashKeccak.lazyQueries_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsHashKeccak.lazyQueries_append
/-- info: 'Solidity.MutationKillsHashKeccak.evalZ_off_zArith' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.MutationKillsHashKeccak.evalZ_off_zArith
