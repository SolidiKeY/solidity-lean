import Solidity.Backend.MemoryCopies.Interface
import Solidity.Source.Eval
import Solidity.Source.Hoare

/-! Explicit external obligations. No instance is postulated. A consumer must
supply the producing item's actual theorem at the specified types. These are
local boundaries; they are not substitutes for the producers' frozen APIs. -/
namespace Solidity.Backend.MemoryCopies

structure NewArrayLengthPanicPremise {E : Source.Env} {Γ : Source.RCtx}
    {τ σ : Source.STy} (global : Source.Glob E) (frame : Source.Fr)
    (fuel : Nat) (newable : τ.newable = true) (length : Source.RExpr E Γ σ)
    (index : σ.isIndex = true) (value : Source.RVal E.layout σ) (count : Nat)
    (before reached : Source.EMState E Γ) : Prop where
  evaluation : (Source.evalE global frame fuel length).run before = (.ok value, reached)
  conversion : (Source.indexNat (E := E) (Γ := Γ) value).run reached = (.ok count, reached)
  oversized : 2 ^ 64 ≤ count
  failure : (Source.evalE global frame (fuel + 1)
    (Source.RExpr.newArray (τ := τ) newable length index)).run before =
      (Source.panic .alloc, reached)

end Solidity.Backend.MemoryCopies
