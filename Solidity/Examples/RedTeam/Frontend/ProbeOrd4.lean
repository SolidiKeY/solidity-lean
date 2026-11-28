import Solidity.Frontend.Import
import Solidity.Tools.Upstream
import Solidity.Semantics.NumericLowering
solc_import "ProbeOrd4.ast.json" hash 0xa3ca903600e9d862 as Imported.ProbeOrd4
namespace ProbeNSOrd4
open Lean Solidity Solidity.Frontend
#eval IO.println (String.intercalate "\n" (Imported.ProbeOrd4.report.filter (·.status != .elaborated) |>.map fun r => s!"ROW {r.sourceName} {repr r.status} {r.reason}"))
private def observe (C : Contract) (name : String) (want : String) : IO Unit := do
  match Solidity.Tools.runReport C (State.init C) name [] with
  | .error e => IO.println s!"NOELAB {name} {e}"
  | .ok ls =>
    let got := match ls with | "ok" :: r :: _ => r | h :: _ => h | [] => "?"
    let good := got == want || (want == "REVERT" && ls.head? != some "ok")
    IO.println s!"{if good then "same" else "DIFF"} {name} evm={want} model={got}"

#eval observe Imported.ProbeOrd4 "v1" "returns 1212"
#eval observe Imported.ProbeOrd4 "v10" "returns 123"
#eval observe Imported.ProbeOrd4 "v11" "returns 123123"
#eval observe Imported.ProbeOrd4 "v2" "returns 120"
#eval observe Imported.ProbeOrd4 "v3" "returns 121012"
#eval observe Imported.ProbeOrd4 "v4" "returns 123123"
#eval observe Imported.ProbeOrd4 "v5" "returns 102"
#eval observe Imported.ProbeOrd4 "v6" "returns 123123"
#eval observe Imported.ProbeOrd4 "v7" "returns 123123"
#eval observe Imported.ProbeOrd4 "v8" "returns 1234334"
#eval observe Imported.ProbeOrd4 "v9" "returns 123132"
end ProbeNSOrd4
