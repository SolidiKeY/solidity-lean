import Lean.Data.Json
import Solidity.Goals.OracleRatchetGated

/-! The oracle ratchet's verdict, decided by the proved `gate` and `improves` of
`Solidity/Goals/OracleRatchetGated.lean` (theorem `oracleRatchetGated_holds`).

    lake env lean --run scripts/oracle-ratchet/Check.lean gate MANIFEST RUN
    lake env lean --run scripts/oracle-ratchet/Check.lean improves OLD NEW

Prints one JSON line `{"accepted": …, "failures": […]}` and exits 0 exactly when the
checked function returns `true`. The failure list is diagnostics only. -/

open Lean Solidity.OracleRatchet

def field (j : Json) (k : String) : Except String String := j.getObjValAs? String k

def decodeCase (j : Json) : Except String Case := do
  let id ← field j "id"
  match ← field j "pin" with
  | "agree" => pure ⟨id, .agree⟩
  | "known-mismatch" => pure ⟨id, .knownMismatch (← field j "finding") (← field j "outcome")⟩
  | p => throw s!"{id}: unknown pin {p}"

def decodeRow (j : Json) : Except String Row := do
  let id ← field j "id"
  match ← field j "observed" with
  | "agree" => pure ⟨id, .agree⟩
  | "mismatch" => pure ⟨id, .mismatch (← field j "outcome")⟩
  | "blocked" => pure ⟨id, .blocked ((field j "reason").toOption.getD "")⟩
  | o => throw s!"{id}: unknown observation {o}"

def load (path : String) (key : String) : IO (Array Json) := do
  let text ← IO.FS.readFile path
  match Json.parse text >>= (·.getObjValAs? (Array Json) key) with
  | .ok a => pure a
  | .error e => throw <| IO.userError s!"{path}: {e}"

def decodeAll {α} (f : Json → Except String α) (a : Array Json) : IO (List α) :=
  match a.toList.mapM f with
  | .ok xs => pure xs
  | .error e => throw <| IO.userError e

def render : Observed → String
  | .agree => "agree"
  | .mismatch o => s!"mismatch {o}"
  | .blocked r => s!"blocked {r}"

def gateFailures (manifest : List Case) (run : List Row) : List String :=
  (manifest.filterMap fun c => match lookup run c.id with
    | none => some s!"{c.id}: recorded case missing from run"
    | some o => if o == c.pin.verdict then none
      else some s!"{c.id}: pinned {render c.pin.verdict}, observed {render o}") ++
  (run.filterMap fun r =>
    if r.observed.isMismatch && !manifest.any (·.id == r.id) then
      some s!"{r.id}: new mismatch {render r.observed}" else none) ++
  (if unique (manifest.map Case.id) then [] else ["duplicate manifest id"]) ++
  (if unique (run.map Row.id) then [] else ["duplicate run id"])

def report (accepted : Bool) (failures : List String) : IO UInt32 := do
  IO.println (Json.compress <| Json.mkObj
    [("accepted", toJson accepted), ("failures", toJson failures)])
  pure (if accepted then 0 else 1)

def main : List String → IO UInt32
  | ["gate", m, r] => do
    let manifest ← decodeAll decodeCase (← load m "cases")
    let run ← decodeAll decodeRow (← load r "rows")
    report (gate manifest run) (gateFailures manifest run)
  | ["improves", o, n] => do
    let old ← decodeAll decodeCase (← load o "cases")
    let new ← decodeAll decodeCase (← load n "cases")
    let bad := new.filter fun c' =>
      !c'.pin.isAgree && !old.any (fun c => c.id == c'.id && c.pin == c'.pin)
    let lost := old.filter fun c =>
      !new.any (fun c' => c'.id == c.id && (c'.pin == c.pin || c'.pin.isAgree))
    report (improves old new)
      (bad.map (s!"{·.id}: new or changed known mismatch") ++
       lost.map (s!"{·.id}: dropped or worsened"))
  | _ => do
    IO.eprintln "usage: Check.lean gate MANIFEST RUN | improves OLD NEW"
    pure 2
