import Solidity.Source.Agreement.PrimitiveTypes


namespace Solidity.Source.Agreement

theorem uint_range (n : Int) : PrimTy.uint.inRange n = true ↔
    IntTy.u256.lo ≤ n ∧ n ≤ IntTy.u256.hi := by
  simp only [PrimTy.inRange, decide_eq_true_eq, IntTy.lo, IntTy.hi,
    IntTy.u256, Bool.false_eq_true, if_false]
  omega

theorem int_range (n : Int) : PrimTy.int.inRange n = true ↔
    ({ IntTy.u256 with signed := true } : IntTy).lo ≤ n ∧
    n ≤ ({ IntTy.u256 with signed := true } : IntTy).hi := by
  simp only [PrimTy.inRange, decide_eq_true_eq, IntTy.lo, IntTy.hi,
    IntTy.u256, if_true]
  omega

def ofModel (D : Layout) : (p : PrimTy) → p.Denote → Source.Val D (sourceTy p)
  | .bool, b => .bool b
  | .uint, v => .int v.1 ((uint_range v.1).mp v.2)
  | .int, v => .int v.1 ((int_range v.1).mp v.2)

theorem ofModel_related (D : Layout) (p : PrimTy) (v : p.Denote) :
    PrimitiveRel D p (ofModel D p v) v := by
  cases p <;> constructor

theorem false_not_true (D : Layout) :
    ¬ PrimitiveRel D .bool (.bool false) true := by
  intro h
  cases h

theorem signed_upper_control :
    PrimTy.uint.inRange (2 ^ 255) = true ∧
      PrimTy.int.inRange (2 ^ 255) = false := by
  simp only [PrimTy.inRange, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

end Solidity.Source.Agreement
