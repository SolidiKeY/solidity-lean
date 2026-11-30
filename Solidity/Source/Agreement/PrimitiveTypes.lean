import Solidity.Source.State
import Solidity.Semantics.Run


namespace Solidity.Source.Agreement

def sourceTy : PrimTy → STy
  | .bool => .bool
  | .uint => .int IntTy.u256
  | .int => .int { IntTy.u256 with signed := true }

inductive PrimitiveRel (D : Layout) :
    (p : PrimTy) → Source.Val D (sourceTy p) → p.Denote → Prop where
  | bool (b : Bool) : PrimitiveRel D .bool (.bool b) b
  | uint (v : PrimTy.uint.Denote)
      (h : IntTy.u256.lo ≤ v.1 ∧ v.1 ≤ IntTy.u256.hi) :
      PrimitiveRel D .uint (.int v.1 h) v
  | int (v : PrimTy.int.Denote)
      (h : ({ IntTy.u256 with signed := true } : IntTy).lo ≤ v.1 ∧
        v.1 ≤ ({ IntTy.u256 with signed := true } : IntTy).hi) :
      PrimitiveRel D .int (.int v.1 h) v

end Solidity.Source.Agreement
