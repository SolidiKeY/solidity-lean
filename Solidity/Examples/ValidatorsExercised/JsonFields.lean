import Solidity.Correctness.Frontend.ValidatorsExercised.JsonFields

/-! Controls for `jsonFields`: field readers succeed on present fields of the
right kind and refuse missing keys, wrong kinds and `null` for `opt`. -/
namespace Solidity.Examples.ValidatorsExercised.JsonFields
open Lean Solidity.Frontend

def node : Json := Json.mkObj
  [("name", "f"), ("id", (7 : Int)), ("flag", true), ("args", Json.arr #[(1 : Int), (2 : Int)]),
   ("gone", Json.null)]

example : J.str? node "name" = some "f" := by decide
example : J.id? node = some 7 := by decide
example : TryPanicSourcePlan.boolField node "flag" = some true := by decide
example : TryPanicSourcePlan.memberAt node "args" 1 = some (2 : Int) := by decide
-- missing key
example : J.opt node "nope" = none := by decide
example : J.ref? node = none := by decide
-- wrong kind
example : J.str? node "id" = none := by decide
example : TryPanicSourcePlan.intField node "name" = none := by decide
example : J.arr? node "name" = none := by decide
-- null for opt
example : J.opt node "gone" = none := by decide
example : J.arr? node "gone" = none := by decide

/-- A use: whatever `str?` returns is the string stored at the key. -/
example (j : Json) (k s : String) (h : J.str? j k = some s) : j.getObjVal? k = .ok (.str s) :=
  ValidatorsExercised.jsonFields.2.2.2.2.1 j k s h

end Solidity.Examples.ValidatorsExercised.JsonFields
