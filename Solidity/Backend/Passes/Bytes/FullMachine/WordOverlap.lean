import Solidity.Backend.Passes.Bytes.FullMachine.Memory
import Solidity.Backend.Scalar.Shifts

/-! Word identities shared by the existing scalar and byte-memory evaluators.
These normalize their representations without copying either opcode semantics. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine

theorem environmentWord_nat (w : Scalar.Word) : (environmentWord w).1.toNat = w.toNat := by
  simp only [environmentWord, lenU, Int.toNat_natCast]

theorem encode_wrap (n : Nat) :
    Scalar.encodeValue .uint (Environment.wrap n) = BitVec.ofNat 256 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [Scalar.encode_uint_toNat, Environment.wrap_nat, BitVec.toNat_ofNat]

theorem encode_sub (a b : Scalar.Word) :
    Scalar.encodeValue .uint (Environment.wrap (a.toNat + 2^256 - b.toNat)) = a - b := by
  rw [encode_wrap]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub']
  rw [Nat.add_sub_assoc (Nat.le_of_lt b.isLt)]

theorem encode_shl (value : Scalar.Word) (shift : Nat) :
    Scalar.encodeValue .uint (Environment.wrap (value.toNat * 2^shift)) =
      value <<< shift := by
  rw [encode_wrap, Scalar.shiftLeft_word]

theorem encode_shr (value : Scalar.Word) (shift : Nat) :
    Scalar.encodeValue .uint (Environment.wrap (value.toNat / 2^shift)) =
      value >>> shift := by
  rw [encode_wrap]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← Nat.shiftRight_eq_div_pow, ← BitVec.toNat_ushiftRight]
  exact Nat.mod_eq_of_lt (value >>> shift).isLt

theorem encode_shl_guarded (value shift : Scalar.Word) :
    Scalar.encodeValue .uint (Environment.wrap (value.toNat * 2^shift.toNat)) =
      (if shift.toNat < 256 then value <<< shift.toNat else 0) := by
  rw [encode_shl]
  split
  · rfl
  · exact BitVec.shiftLeft_eq_zero (by omega)

theorem encode_shr_guarded (value shift : Scalar.Word) :
    Scalar.encodeValue .uint (Environment.wrap (value.toNat / 2^shift.toNat)) =
      (if shift.toNat < 256 then value >>> shift.toNat else 0) := by
  rw [encode_shr]
  split
  · rfl
  · exact BitVec.ushiftRight_eq_zero (by omega)

theorem encode_immediate (width : Fin 33) (imm : Vector UInt8 width.val) :
    Scalar.encodeValue .uint (uintOfNat (ofBytesBE imm.toList)) =
      Scalar.immediate imm.toList := by
  have bound : ofBytesBE imm.toList < 256^width.val := by
    simpa only [Vector.length_toList] using Environment.LoadV2.bytes_bound imm.toList
  have small := Environment.constant_bound width ⟨ofBytesBE imm.toList, bound⟩
  rw [uintOfNat_eq_lenU small]
  apply BitVec.eq_of_toNat_eq
  simp only [Scalar.encode_uint_toNat, lenU, Int.toNat_natCast, Scalar.immediate,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

#print axioms environmentWord_nat
#print axioms encode_wrap
#print axioms encode_sub
#print axioms encode_shl
#print axioms encode_shr
#print axioms encode_shl_guarded
#print axioms encode_shr_guarded
#print axioms encode_immediate

end Solidity.Backend.Passes.Bytes.FullMachine
