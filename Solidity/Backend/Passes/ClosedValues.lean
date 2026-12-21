import Solidity.Backend.Passes.PublishedValues
import Solidity.Backend.Scalar.SignedChecked

/-! Apply the published uniform closed-value certificate to the SAME intrinsic
expression recognized by the existing symbolic compiler. The two target
semantics stay separate; primitive ABI-word observations agree. -/
namespace Solidity.Backend.Passes.ClosedValues

theorem represented_word {p : PrimTy} {v : p.Denote} {w : Evm.Word}
    (h : Evm.ReprV p v w) :
    ∃ a : Fin Evm.W, w = .val a ∧
      Backend.Scalar.encodeValue p v = BitVec.ofNat 256 a.val := by
  cases p with
  | uint => exact PublishedValues.represented_word h
  | bool =>
    refine ⟨Evm.bword v, h, ?_⟩
    cases v <;> rfl
  | int =>
    obtain ⟨a, hw, hv⟩ := h
    refine ⟨a, hw, ?_⟩
    apply BitVec.eq_of_toInt_eq
    rw [Backend.Scalar.encode_int_toInt, hv, ← Backend.Scalar.sgn_word]
    congr 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.val < 2^256 from a.isLt)]

variable {C : Contract} {Γ : Ctx} {p : PrimTy} {e : Val C Γ p}
  {b L frame : Nat} {F : Evm.Frag Γ}
  {σ : State C Γ} {base : Nat → Fin Evm.W} {m : Evm.Machine}


theorem bytes (c : Backend.Scalar.ClosedCertificate e) :
    Backend.decode c.bytes = some c.code := Backend.decode_encode c.code

end Solidity.Backend.Passes.ClosedValues
