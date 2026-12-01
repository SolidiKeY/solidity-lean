import Solidity.DocLint.Model
import Solidity.Docs.ProseCalibrated.Allowance

namespace Solidity.DocLint

open Solidity.Goals.ProseCalibrated

def Row.allowance (r : Row) (hr : 0 < r.ratioDen) (hm : 0 < r.marginDen)
    (hs : 0 < r.residualDen) : Allowance :=
  ⟨⟨r.ratioNum, r.ratioDen, hr⟩,
    Rational.add ⟨r.marginNum, r.marginDen, hm⟩ ⟨r.residualNum, r.residualDen, hs⟩⟩

theorem Row.clean_eq_calibrated (r : Row) (he : r.enforced = true)
    (hr : 0 < r.ratioDen) (hm : 0 < r.marginDen) (hs : 0 < r.residualDen) :
    r.clean = (r.allowance hr hm hs).fits r.measured r.denominator := by
  simp [Row.clean, Row.allowance, Allowance.fits, Rational.add, he,
    Nat.ne_of_gt hr, Nat.ne_of_gt hm, Nat.ne_of_gt hs,
    Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem Row.clean_iff_within (r : Row) (he : r.enforced = true)
    (hr : 0 < r.ratioDen) (hm : 0 < r.marginDen) (hs : 0 < r.residualDen) :
    r.clean = true ↔ (r.allowance hr hm hs).Within r.measured r.denominator := by
  rw [r.clean_eq_calibrated he hr hm hs]
  exact Solidity.Docs.ProseCalibrated.exact _ _ _

end Solidity.DocLint
