import Solidity.Semantics.Ops

/-!
# `^` laws for `taclets/Calls.sol`

`bitXorSymbolic` reads `^` symbolically, where the scoped closer's lemmas
(`Close.uintBitwise_and_*`) know only `&`: `x ^ 0`, `0 ^ x` and `x ^ x` on
`Semantics.uintBitwise`, proved here and given to that function's leaves
(`Derived1.lean`).  A closer case for a separate step: these belong with
`Close.uintBitwise_and_*` in the scoped closer's simp set.
-/

namespace Solidity.Taclets.Calls

open Solidity.Semantics

/-- `i ^ 0` is `i`, at an `int256` (two's complement reads a word back as the
integer it was). -/
theorem uintBitwise_xor_zero_right (x : Int)
    (h : -57896044618658097711785492504343953926634992332820282019728792003956564819968 ≤ x) :
    uintBitwise (· ^^^ ·) x 0 = x := by
  have h0 : wordOf 0 = 0 := rfl
  cases x with
  | ofNat a => simp only [uintBitwise, Nat.xor_zero, Int.ofNat_eq_coe]
  | negSucc n =>
    simp only [uintBitwise, h0, Nat.xor_zero, signedOf]
    simp only [wordOf]; split <;> omega

/-- `0 ^ i` is `i`, at an `int256`. -/
theorem uintBitwise_xor_zero_left (x : Int)
    (h : -57896044618658097711785492504343953926634992332820282019728792003956564819968 ≤ x) :
    uintBitwise (· ^^^ ·) 0 x = x := by
  cases x with
  | ofNat a => simp only [uintBitwise, Nat.zero_xor, Int.ofNat_eq_coe]
  | negSucc n =>
    have h0' : wordOf (Int.ofNat 0) = 0 := rfl
    simp only [uintBitwise, h0', Nat.zero_xor, signedOf]
    simp only [wordOf]; split <;> omega

/-- `i ^ i` is `0`. -/
theorem uintBitwise_xor_self (x : Int) : uintBitwise (· ^^^ ·) x x = 0 := by
  cases x <;> simp [uintBitwise, signedOf, Nat.xor_self]

end Solidity.Taclets.Calls
