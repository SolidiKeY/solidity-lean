import Solidity.Correctness.Lowering.Total.ConstructorPlacement
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand

/-! # Kernel-checked positional named-type controls -/

namespace Solidity.Examples.Lowering.Total.FullDomain.TypePaths

open Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2

/-- A nested raw type exercising all four edge constructors. -/
def nested : RawTy :=
  .array (.mapping (.fixed (.named "Key") 3)
    (.mapping (.named "Value") (.array (.named "Value"))))

/-- Nested arrays, fixed arrays and both mapping positions retain exact paths. -/
example : namedTypePaths nested =
    [([.array, .mappingKey, .fixed], "Key"),
     ([.array, .mappingValue, .mappingKey], "Value"),
     ([.array, .mappingValue, .mappingValue, .array], "Value")] := rfl

/-- Identical names in different positions remain separate list entries. -/
example : namedTypePaths (.mapping (.named "T") (.named "T")) =
    [([.mappingKey], "T"), ([.mappingValue], "T")] := rfl

/-- A named root is included at the empty path. -/
example : namedTypePaths (.named "T") = [([], "T")] := rfl

/-- Zero-length fixed arrays still have a structural element type. -/
example : namedTypePaths (.fixed (.named "T") 0) = [([.fixed], "T")] := rfl

/-- Lookup soundness applies to the nested mapping value occurrence. -/
example : typeAt nested [.array, .mappingValue, .mappingKey] = some (.named "Value") :=
  namedTypePaths_sound _ _ _ (by simp [nested, namedTypePaths, prefixTypePaths])

/-- Lookup completeness preserves the other occurrence of the same text. -/
example : ([.array, .mappingValue, .mappingValue, .array], "Value") ∈
    namedTypePaths nested := namedTypePaths_complete _ _ _ rfl

/-- A wrong constructor edge is rejected. -/
example : typeAt nested [.fixed] = none := rfl

/-- No text is enumerated at a wrong constructor edge. -/
example (text : String) : ([.fixed], text) ∉ namedTypePaths nested := by
  rw [mem_namedTypePaths_iff]
  simp [nested, typeAt, typeChild]

/-- Paths cannot continue past a named leaf. -/
example : typeAt nested [.array, .mappingKey, .fixed, .array] = none := rfl

/-- An internal constructor is not a named occurrence. -/
example (text : String) : ([], text) ∉ namedTypePaths nested := by
  rw [mem_namedTypePaths_iff]
  simp [nested, typeAt]

end Solidity.Examples.Lowering.Total.FullDomain.TypePaths
