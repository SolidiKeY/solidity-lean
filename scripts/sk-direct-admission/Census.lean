import Solidity.Tools.DirectRuntime
/-! Admission census row source: run the direct/executable frontend
(`Solidity.Tools.DirectRuntime.check`) in listing mode, one request per
public or external function of each contract in each solc AST fixture given on
the command line, and print one JSON line per function:
`{"file","contract","function","status","reason"}`, `status` being `admitted`
or `refused`. Listing mode builds the obligation and stops: no proof search,
unless the first argument is `--verify` (see `verdict`).
Driven by `census.mjs`; run with `lake env lean --run`. -/
open Lean

def selected (n : Json) : Bool :=
  (n.getObjValAs? String "nodeType").toOption == some "FunctionDefinition" &&
  ((n.getObjValAs? String "visibility").toOption == some "public" ||
   (n.getObjValAs? String "visibility").toOption == some "external")

/-- One function's verdict: the frontend's own status and reason. With
`verify`, an admitted function is also checked (proof search): its status is
then `admitted` and its reason the checker's verdict (`proved`, `refuted`,
`pending`, or `unsupported: …`). -/
def verdict (verify : Bool) (contract fn : Json) : String × String :=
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
      | some "ready" =>
        if !verify then ("admitted", "") else
        match Solidity.Tools.DirectRuntime.check (request.setObjVal! "listing" false) with
        | .error reason => ("admitted", s!"error: {reason}")
        | .ok rows =>
          let row := (rows.getArrVal? 0).toOption.getD .null
          let status := (row.getObjValAs? String "status").toOption.getD "no status"
          let why := (row.getObjValAs? String "reason").toOption.getD ""
          ("admitted", if status == "unsupported" then s!"unsupported: {why}" else status)
      | some s => ("refused", if reason.isEmpty then s else reason)
      | none => ("refused", "no listing status")

def main (args : List String) : IO UInt32 := do
  let verify := args.head? == some "--verify"
  let files := if verify then args.tail else args
  for file in files do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let nodes := ((j.getObjVal? "ast").bind (·.getObjValAs? (Array Json) "nodes")).toOption.getD #[]
    for c in nodes do
      unless (c.getObjValAs? String "nodeType").toOption == some "ContractDefinition" do continue
      let cname := (c.getObjValAs? String "name").toOption.getD ""
      for fn in (c.getObjValAs? (Array Json) "nodes").toOption.getD #[] do
        unless selected fn do continue
        let (status, reason) := verdict verify c fn
        IO.println (Json.mkObj [("file", toJson file), ("contract", toJson cname),
          ("function", toJson ((fn.getObjValAs? String "name").toOption.getD "")),
          ("kind", toJson ((fn.getObjValAs? String "kind").toOption.getD "")),
          ("status", toJson status), ("reason", toJson reason)]).compress
  return 0
