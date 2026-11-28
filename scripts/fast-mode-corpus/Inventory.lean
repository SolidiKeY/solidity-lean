import Solidity.Frontend.Import

/-! Discover declarations from the Lean environment rather than parsing source.
The imported frontend report can contain functions that failed admission and
therefore do not occur in `Contract.funs`. -/
namespace FastModeCorpus
open Lean Elab Command Solidity Solidity.Frontend

syntax "#benchmark_inventory " str : command

elab_rules : command
  | `(#benchmark_inventory $output:str) => do
    let env ← getEnv
    let mut contracts : Array Json := #[]
    for (name, info) in env.constants.toList do
      let some index := env.getModuleIdxFor? name | continue
      let moduleName := env.header.moduleNames[index.toNat]!
      unless (`Solidity.Examples.Benchmark).isPrefixOf moduleName do continue
      unless info.type == mkConst ``Contract do continue
      let contract ← liftTermElabM <| unsafe evalConst Contract name
      let functions := contract.funs.map fun (f, d) =>
        let source := d.sourceDecl.map fun (info : SourceFunction) => Json.mkObj [
          ("declaration", toJson info.declaration), ("name", toJson info.name),
          ("signature", toJson info.signature),
          ("getter", toJson (match info.callable with | .getter _ => true | _ => false))]
        Json.mkObj [("name", toJson f), ("skip", toJson d.spec.skip), ("sourceDecl", toJson source)]
      let hasReport := env.contains (name ++ `report)
      let report ← if hasReport then do
        let rows ← liftTermElabM <| unsafe evalConst (List ImportRow) (name ++ `report)
        pure <| rows.map fun r => Json.mkObj [
          ("name", toJson r.name), ("sourceName", toJson r.sourceName),
          ("sourceSignature", toJson r.sourceSignature), ("params", toJson r.params),
          ("sourceId", toJson r.sourceId),
          ("status", toJson r.status.toStr), ("tag", toJson r.tag.toStr),
          ("reason", toJson r.reason)]
      else pure []
      contracts := contracts.push <| Json.mkObj [
        ("module", toJson moduleName.toString), ("contract", toJson name.toString),
        ("functions", toJson functions), ("constructor", toJson contract.ctor.isSome),
        ("hasReport", toJson hasReport), ("report", toJson report)]
    let some path := output.raw.isStrLit? | throwError "expected output path"
    IO.FS.writeFile path (toJson contracts).pretty
end FastModeCorpus
