namespace Solidity.DocLint

structure Row where
  area : String
  metric : String
  measured : Nat
  denominator : Nat
  ratioNum : Nat
  ratioDen : Nat
  marginNum : Nat
  marginDen : Nat
  residualNum : Nat
  residualDen : Nat
  enforced : Bool

def Row.clean (r : Row) : Bool :=
  !r.enforced ||
    (r.ratioDen != 0 && r.marginDen != 0 && r.residualDen != 0 &&
      decide (r.measured * r.ratioDen * r.marginDen * r.residualDen ≤
        r.ratioNum * r.denominator * r.marginDen * r.residualDen +
        r.marginNum * r.ratioDen * r.residualDen +
        r.residualNum * r.ratioDen * r.marginDen))

def clean (rows : List Row) : Bool := rows.all Row.clean

example : Row.clean ⟨"A", "docs_lines", 2, 2, 1, 2, 1, 2, 1, 2, true⟩ = true := by decide
example : Row.clean ⟨"A", "docs_lines", 3, 2, 1, 2, 1, 2, 1, 2, true⟩ = false := by decide
example : Row.clean ⟨"A", "docs_lines", 0, 0, 0, 0, 0, 1, 0, 1, true⟩ = false := by decide

end Solidity.DocLint
