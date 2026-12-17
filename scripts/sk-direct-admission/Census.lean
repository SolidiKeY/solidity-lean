import Solidity.Tools.DirectRuntime
/-! Admission census row source: run the direct/executable frontend
(`Solidity.Tools.DirectRuntime.check`) in listing mode, one request per
public or external function of each contract in each solc AST fixture given on
the command line, and print one JSON line per function:
`{"file","contract","function","status","reason"}`, `status` being `admitted`
or `refused`. Listing mode builds the obligation and stops: no proof search.
Driven by `census.mjs`; run with `lake env lean --run`. -/
open Lean

def selected (n : Json) : Bool :=
  (n.getObjValAs? String "nodeType").toOption == some "FunctionDefinition" &&
  ((n.getObjValAs? String "visibility").toOption == some "public" ||
   (n.getObjValAs? String "visibility").toOption == some "external")

/-- One function's verdict: the frontend's own status and reason. -/
def verdict (contract fn : Json) : String × String :=
  let request := Json.mkObj [("contract", contract), ("listing", true),
    ("sourceId", (fn.getObjVal? "id").toOption.getD .null)]
  match Solidity.Tools.DirectRuntime.check request with
  | .error reason => ("refused", reason)
  | .ok rows =>
    match rows.getArrVal? 0 with
    | .error _ => ("refused", "no listing row")
    | .ok row =>
      let reason := (row.getObjValAs? String "reason").toOption.getD ""
      match (row.getObjValAs? String "status").toOption with
      | some "ready" => ("admitted", "")
      | some s => ("refused", if reason.isEmpty then s else reason)
      | none => ("refused", "no listing status")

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
-- Keep the trusted dependency set visible to the census check without
-- emitting diagnostics on its JSON channel.
/--
info: 'Solidity.Frontend.ExecutableAst.Shared.specified_obligation_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms specified_obligation_iff
/--
info: 'Solidity.Frontend.ExecutableAst.Shared.obligation_noCallback_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obligation_noCallback_iff

example (lower : BodyLoopLowerer) (pre : PlainEntryPre) (C : Contract)
    (name : String) (box : Bool) (φ : Fml C []) (inv : C.inv.isEmpty = false) :
    obligation lower pre C name false box = .ok φ ↔
      specObligation C name = .ok φ ∧ φ.callsBack false = false :=
  invariant_obligation_iff lower pre C name box φ inv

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

private def auditFixtures (mapping counter enums : String) : IO Unit := do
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
  -- Removing both function clauses must still build the specified formula.
  for doc in ["", "@custom:key box"] do
    let only := changeMember c "set" fun n =>
      n.setObjVal! "documentation" (Json.mkObj [("text", toJson doc)])
    let (rows, goals) ← IO.ofExcept (Tools.DirectRuntime.checkWithGoals (Json.mkObj
      [("contract", only), ("function", toJson "set"), ("listing", toJson true)]))
    let [goal] := goals.toList | throw (IO.userError "invariant-only capture")
    let row ← IO.ofExcept (rows.getArrVal? 0)
    unless J.str? row "tag" == some "specified" && J.str? row "status" == some "ready" &&
        !goal.specified && goal.contract.inv.length == 1 do
      throw (IO.userError "invariant-only dispatch")
    let invalid := only.setObjVal! "documentation" (Json.mkObj
      [("text", toJson "@custom:key invariant unknown == 0")])
    if (capture invalid "set").isOk then throw (IO.userError "ignored invariant")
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
  IO.eprintln "direct admission controls passed"

def main (args : List String) : IO UInt32 := do
  let files ← match args with
    | "--controls" :: mapping :: counter :: enums :: rest => do
      auditFixtures mapping counter enums
      pure rest
    | _ => pure args
  for file in files do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let nodes := ((j.getObjVal? "ast").bind (·.getObjValAs? (Array Json) "nodes")).toOption.getD #[]
    for c in nodes do
      unless (c.getObjValAs? String "nodeType").toOption == some "ContractDefinition" do continue
      let cname := (c.getObjValAs? String "name").toOption.getD ""
      for fn in (c.getObjValAs? (Array Json) "nodes").toOption.getD #[] do
        unless selected fn do continue
        let (status, reason) := verdict c fn
        IO.println (Json.mkObj [("file", toJson file), ("contract", toJson cname),
          ("function", toJson ((fn.getObjValAs? String "name").toOption.getD "")),
          ("kind", toJson ((fn.getObjValAs? String "kind").toOption.getD "")),
          ("status", toJson status), ("reason", toJson reason)]).compress
  return 0
