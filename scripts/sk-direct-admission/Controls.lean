import Solidity.Tools.DirectRuntime

/-! Run with the regenerated Mapping, Counter and Enum fixtures from census.mjs.
These check the retained declaration and the actual listing capture, not closure. -/
open Lean Solidity Solidity.Frontend Solidity.Frontend.ExecutableAst.Shared

private def parsed (s : String) : Except String SpecExpr := do
  let (e, []) ← specExpr 0 (← tokens s) | throw "suffix"
  return e

#guard match parsed "a <-> b -> c -> d || e" with
  | .ok (.iff (.name "a") (.imp (.name "b") (.imp (.name "c") (.binop _ _ _)))) => true
  | _ => false
#guard match parsed "\\exists address a; net(a) == \\old(net(a))" with
  | .ok (.ex .uint "a" (.binop .eqB (.net _) (.old (.net _)))) => true
  | _ => false
#guard !(parsed "\\forall uint 0; true").isOk
#guard !(parsed "a <->").isOk
#guard !(parsed "a -> b junk").isOk
#guard !(keyClauses "@custom:key noCallback").isOk
#guard !(directContractClauses "@custom:key noCallback\nextra").isOk
#guard (directContractClauses "text\n@custom:key noCallback\n@notice documentation").isOk
#print axioms specified_obligation_iff
#print axioms obligation_noCallback_iff

private def source (file : String) : IO Json := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let some c := (J.nodes j).find? (fun n => J.kind n == "ContractDefinition")
    | throw (IO.userError "missing contract")
  return c

private def capture (c : Json) (name : String) : Except String Tools.DirectRuntime.RequestGoalCapture := do
  let (_, goals) ← Tools.DirectRuntime.checkWithGoals (Json.mkObj
    [("contract", c), ("function", toJson name), ("listing", toJson true)])
  let [g] := goals.toList | throw s!"no unique admitted goal for {name}"
  return g

private def changeMember (c : Json) (name : String) (edit : Json → Json) : Json :=
  c.setObjVal! "nodes" (toJson ((J.arrD c "nodes").map fun n =>
    if J.str? n "name" == some name then edit n else n))

private def changeField (n : Json) (key : String) (edit : Json → Json) : Json :=
  n.setObjVal! key (edit ((J.opt n key).getD .null))

def main (files : List String) : IO Unit := do
  let [mapping, counter, enums] := files | throw (IO.userError "expected Mapping Counter Enum")
  let c ← source mapping
  let g ← IO.ofExcept (capture c "set")
  let some d := Semantics.lookupBy "set" g.contract.funs | throw (IO.userError "missing function")
  unless g.specified && !g.formula.callsBack false && g.contract.inv.length == 1 &&
      d.spec.requires.length == 1 && d.spec.ensures.length == 2 &&
      g.contract.widths == [("myMap{}#address", 20)] && d.widths == [("_addr#address", 20)] do
    throw (IO.userError "lost invariant, clauses, or address path")
  let withDoc := fun (s : String) => c.setObjVal! "documentation" (Json.mkObj [("text", toJson s)])
  let guarded ← IO.ofExcept (capture (withDoc "@custom:key noCallback") "set")
  unless guarded.specified && !guarded.formula.callsBack false do
    throw (IO.userError "callback guard failed")
  let badKey := changeMember c "myMap" fun n => changeField n "typeName" fun t =>
    changeField t "keyType" fun k => changeField k "typeDescriptions" fun d =>
      d.setObjVal! "typeIdentifier" (toJson "t_address_payable")
  if (capture badKey "set").isOk then throw (IO.userError "inconsistent mapping key")
  for bad in ["@custom:key invariant unknown == 0", "@custom:key invariant true junk",
              "@custom:key noCallback extra", "@custom:key requires true"] do
    if (capture (withDoc bad) "set").isOk then throw (IO.userError s!"accepted {bad}")
  let g ← IO.ofExcept (capture (← source counter) "increment")
  unless g.contract.inits.map Prod.fst == ["limit"] && g.contract.inv.length == 1 do
    throw (IO.userError "lost deployment initializer or invariant")
  let e ← source enums
  let wrong := changeMember e "status" fun n => changeField n "typeName" fun t =>
    changeField t "pathNode" fun path => path.setObjVal! "referencedDeclaration" (toJson 999)
  if (capture wrong "reset").isOk then throw (IO.userError "inconsistent enum identity")
  let magic := changeMember e "Status" fun n => n.setObjVal! "name" (toJson "msg")
  if (contract executableReader magic).isOk then throw (IO.userError "magic enum name")
  let g ← IO.ofExcept (capture e "cancel")
  unless g.contract.enums == [("Status", ["Pending","Shipped","Accepted","Rejected","Canceled"])] &&
      g.contract.widths == [("status#enum", 1)] do throw (IO.userError "enum order or marker")
  IO.println "direct admission controls passed"
