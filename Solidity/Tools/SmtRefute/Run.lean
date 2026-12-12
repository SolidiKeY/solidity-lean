import Solidity.Tools.SmtRefute.Replay

/-!
# The optional SMT refuter

`refute` runs the direct check (`DirectRuntime.checkWithGoals`); for each
function it leaves `pending`, the walk's open leaves are sent to one
persistent `z3 -in` process (`Tools/SmtRefute/Leaf.lean`). A `sat` answer's
model is replayed on the interpreter (`Tools/SmtRefute/Replay.lean`); the row
becomes `refuted` only when the replay evaluates the obligation to `ff`.
Every other outcome (`unsat`, `unknown`, an error, a solver that fails or
exits, a replay that does not fail, no solver at all) leaves the row as the
direct check reported it: the
solver never proves anything and never changes a `proved` row.

Tools only: nothing in the core or the browser build imports this module.
The executable is `scripts/smt-refute/Driver.lean`.
-/

open Lean

namespace Solidity.Tools.SmtRefute

/-- The solver process: `z3 -in`, its answers on stdout. -/
abbrev Solver := IO.Process.Child ⟨.piped, .piped, .null⟩

/-- Start the solver; `none` where it cannot be started. -/
def Solver.start (cmd : String := "z3") (timeoutMs : Nat := 10000) : IO (Option Solver) := do
  try
    let spawn : IO.Process.SpawnArgs :=
      { cmd := cmd, args := #["-in", "-smt2"], stdin := .piped, stdout := .piped, stderr := .null }
    let z ← IO.Process.spawn spawn
    z.stdin.putStr s!"(set-option :timeout {timeoutMs})\n(set-option :produce-models true)\n"
    z.stdin.flush
    return some z
  catch _ => return none

/-- The answer to a `check-sat`: `sat`, `unsat`, `unknown`, or `error …`. -/
partial def Solver.checkAnswer (z : Solver) (errs : String := "") : IO String := do
  let raw ← z.stdout.getLine
  if raw == "" then return "error solver exited"
  let l := raw.trim
  if l == "sat" || l == "unsat" || l == "unknown" then
    return if errs.isEmpty then l else s!"error {errs.take 200}"
  Solver.checkAnswer z (errs ++ l)

/-- Parenthesis depth change of a line (quoted strings skipped). -/
def depth (s : String) : Int := Id.run do
  let mut d : Int := 0
  let mut inStr := false
  for c in s.toList do
    if c == quote then inStr := !inStr
    else if !inStr then
      if c == '(' then d := d + 1 else if c == ')' then d := d - 1
  return d

/-- One balanced S-expression answer (possibly over several lines). -/
partial def Solver.sexpAnswer (z : Solver) (acc : String := "") (d : Int := 0) : IO String := do
  let raw ← z.stdout.getLine
  if raw == "" then return acc
  let acc := acc ++ raw
  let d := d + depth raw
  if d ≤ 0 && !acc.trim.isEmpty then return acc.trim else Solver.sexpAnswer z acc d

/-- Send commands and flush. -/
def Solver.send (z : Solver) (cmds : String) : IO Unit := do
  z.stdin.putStr cmds
  z.stdin.flush

/-- What happened to one leaf. -/
inductive LeafOutcome where
  | modal | noReduction | unsat | unknown | error
  /-- `sat`, the model replayed, the obligation not refuted by it. -/
  | satNotReplayed
  /-- `sat`, and the replay evaluated the obligation to `ff`. -/
  | refuted (witness : Json)

def LeafOutcome.key : LeafOutcome → String
  | .modal => "modal" | .noReduction => "noReduction" | .unsat => "unsat"
  | .unknown => "unknown" | .error => "error" | .satNotReplayed => "satNotReplayed"
  | .refuted _ => "refuted"

/-- One leaf: its query, and where `sat`, the model replayed on `φ`. -/
def refuteLeaf {C : Contract} (z : Solver) (φ : Fml C []) (l : Seq.SLeaf C) :
    IO LeafOutcome := do
  match leafKind l with
  | .modal => return .modal
  | .noReduction => return .noReduction
  | .smt q leaf =>
    z.send ("(push 1)\n" ++ q.text ++ "(check-sat)\n")
    let r ← z.checkAnswer
    let out ← if r == "sat" then do
        let values ← match q.getValue with
          | none => pure (some [])
          | some cmd => do
            z.send (cmd ++ "\n")
            pure (getValues (← z.sexpAnswer))
        match values.bind (assignment? leaf q) with
        | none => pure LeafOutcome.error
        | some a => if a.replay φ == .ff then pure (.refuted a.json) else pure .satNotReplayed
      else if r == "unsat" then pure .unsat
      else if r == "unknown" then pure .unknown
      else pure .error
    z.send "(pop 1)\n"
    return out

/-- The leaves of a captured goal, refuted until one replay fails. Returns the
witness (if any) and the outcome counts. -/
def refuteGoal (z : Solver) (g : DirectRuntime.RequestGoalCapture) :
    IO (Option Json × List (String × Nat)) := do
  if Fml.callsBack false g.formula then return (none, [("callback", 1)])
  let some leaves := pendingLeaves g.formula | return (none, [("walkFailed", 1)])
  let mut counts : List (String × Nat) := []
  for l in leaves do
    let o ← refuteLeaf z g.formula l
    let k := o.key
    counts := match counts.lookup k with
      | some n => (k, n + 1) :: counts.filter (·.1 != k)
      | none => (k, 1) :: counts
    if let .refuted w := o then return (some w, counts)
  return (none, counts)

/-- The goals of the row's function tried until one replay fails: the
witness, if any, and the outcome counts per goal. -/
def refuteRow (z : Solver) (goals : Array DirectRuntime.RequestGoalCapture) (row : Json) :
    IO (Option Json × Json) := do
  let mut witness : Option Json := none
  let mut stats : Array Json := #[]
  for g in goals do
    -- the row's own function: by name and declaration id (overloads share a name)
    if some g.functionName != (row.getObjValAs? String "function").toOption ||
      some g.sourceId != (row.getObjValAs? Int "sourceId").toOption || witness.isSome then continue
    let (w, counts) ← try refuteGoal z g catch _ => pure (none, [("solverFailed", 1)])
    stats := stats.push (Json.mkObj ([("retry", toJson g.retry)] ++ counts.map fun (k, n) => (k, toJson n)))
    witness := w
  return (witness, Json.arr stats)

/-- **The refuter on one direct-check request**: the direct check's rows, each
`pending` row tried against the solver and turned `refuted` only on a failing
replay. Without a solver every row is returned unchanged. With `probe` (off by
default; for the pins) every other row's leaves are tried too and the outcome
recorded under `smtProbe`, the row itself unchanged. -/
def refute (z : Option Solver) (request : Json) (probe : Bool := false) : IO (Except String Json) := do
  match DirectRuntime.checkWithGoals request with
  | .error e => return .error e
  | .ok (rows, goals) =>
    let some z := z | return .ok rows
    let .ok rows := rows.getArr? | return .ok rows
    let mut out : Array Json := #[]
    for row in rows do
      if (row.getObjValAs? String "status").toOption != some "pending" then
        if probe then
          let (w, stats) ← refuteRow z goals row
          out := out.push (row.setObjVal! "smtProbe" (Json.mkObj [("stats", stats), ("witness", toJson w)]))
        else out := out.push row
        continue
      let (witness, stats) ← refuteRow z goals row
      let row := row.setObjVal! "smt" stats
      out := out.push <| match witness with
        | none => row
        | some w => row.setObjVal! "status" (toJson "refuted")
            |>.setObjVal! "reason" (toJson "z3 model replayed on the interpreter")
            |>.setObjVal! "counterexample" w
    return .ok (Json.arr out)

/-- Usage: `smtrefute [--z3 CMD] [--timeout MS] [--probe] FILE…`. A file holds one
request (`{contract, function?}`) or `{trials: [{name, request}]}`; one JSON
line is printed per request: `{name, results}` or `{name, gap}`. -/
def main (args : List String) : IO UInt32 := do
  let rec opts (cmd : String) (ms : Nat) (probe : Bool) : List String → String × Nat × Bool × List String
    | "--z3" :: c :: rest => opts c ms probe rest
    | "--timeout" :: t :: rest => opts cmd (t.toNat?.getD ms) probe rest
    | "--probe" :: rest => opts cmd ms true rest
    | rest => (cmd, ms, probe, rest)
  let (cmd, ms, probe, files) := opts "z3" 10000 false args
  let z ← Solver.start cmd ms
  if z.isNone then IO.eprintln s!"smtrefute: {cmd} unavailable; rows stay as the direct check reports them"
  for f in files do
    let .ok j := Json.parse (← IO.FS.readFile f) | IO.eprintln s!"{f}: not JSON"; return 2
    let trials : Array (String × Json) := match j.getObjValAs? (Array Json) "trials" with
      | .ok ts => ts.map fun t => ((t.getObjValAs? String "name").toOption.getD "",
          (t.getObjVal? "request").toOption.getD .null)
      | .error _ => #[(f, j)]
    for (name, req) in trials do
      let r ← refute z req probe
      IO.println <| (match r with
        | .ok rows => Json.mkObj [("name", toJson name), ("results", rows)]
        | .error e => Json.mkObj [("name", toJson name), ("gap", toJson e)]).compress
      (← IO.getStdout).flush
  if let some z := z then z.kill
  return 0

end Solidity.Tools.SmtRefute
