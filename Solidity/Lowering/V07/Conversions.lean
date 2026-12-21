import Solidity.Lowering.V07.Scalar

/-! Value-level conversions use the published Source operations. These are
not certificates for production compilation or declaration admission. -/
namespace Solidity.Lowering.V07
variable {D : Source.Layout}

theorem implicit_integer_range (a b : Source.IntTy) (allowed : a.implicit b = true)
    (x : Int) (hx : a.lo ≤ x ∧ x ≤ a.hi) : b.lo ≤ x ∧ x ≤ b.hi := by
  have h := Source.implicit_int_range allowed
  omega

theorem implicit_integer_run (a b : Source.IntTy) (allowed : a.implicit b = true)
    (x : Int) (hx : a.lo ≤ x ∧ x ≤ a.hi) :
    Source.convVal (.int b) (.int x hx : Source.Val D (.int a)) =
      .ok (.int x (implicit_integer_range a b allowed x hx)) := by
  simp only [Source.convVal, Source.mkInt, dif_pos (implicit_integer_range a b allowed x hx)]
  rfl


theorem explicit_integer_run (a b : Source.IntTy) (x : Int) (hx : a.lo ≤ x ∧ x ≤ a.hi) :
    Source.convExplicitVal (.int b) (.int x hx : Source.Val D (.int a)) =
      .ok (.int (b.wrap x) (b.wrap_mem x)) := rfl




end Solidity.Lowering.V07
