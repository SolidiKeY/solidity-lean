import Solidity.Calculus.LeafExport.Div

/-!
# Measuring the export on a specification's leaves

`#sol_export_measure φ` runs `sol_prove` on `⊢ φ` and, on each leaf it
leaves, `sol_export` followed by `omega`, `grind`, `bv_decide` and
`sol_plain` (the goal split into its conjuncts, each by `omega` or `grind`)
and `sol_div_plain` (`sol_plain` after truncated divisions are read through
their division facts, `Calculus/LeafExport/Div.lean`),
one at a time.  It prints one line per leaf (`closed by omega`, `exported, open`,
`not exported: …`) and adds no declaration: a measurement, never a proof.
Each leaf runs under its own heartbeat budget (`withCurrHeartbeats`, at
the current `maxHeartbeats`), so one slow leaf does not hide the others;
nothing raises the limit.  Every step runs without error recovery, and a
proof that still contains `sorry` (a goal recovery admitted) counts as not
closed.
-/
namespace Solidity.LeafExport

open Lean Meta Elab Tactic Command

register_option sol_export_measure.show : Bool := {
  defValue := false
  descr := "print the exported goal of each leaf no closer closes"
}

/-- A message on one line, at most `n` characters; a heartbeat timeout as
`heartbeats`, wherever it is nested. -/
def firstLine (m : MessageData) (n : Nat := 160) : IO String := do
  let s ← m.toString
  if (s.splitOn "maximum number of heartbeats").length > 1 then return "heartbeats"
  let l := " ".intercalate ((s.splitOn "\n").map String.trim |>.filter (· != ""))
  return if l.length > n then (l.take n) ++ "…" else l

/-- What happened to one leaf. -/
def measureLeaf (g : MVarId) : TermElabM String := do
  let closers : List (String × TSyntax `tactic) :=
    [("omega", ← `(tactic| omega)), ("grind", ← `(tactic| grind)),
     ("bv_decide", ← `(tactic| bv_decide)), ("sol_plain", ← `(tactic| sol_plain)),
     ("sol_div_plain", ← `(tactic| sol_div_plain))]
  let exported ← tryCatchRuntimeEx
    (withCurrHeartbeats do
      let dropped ← IO.mkRef 0
      let gs ← Tactic.run g (Tactic.withoutRecover do dropped.set (← run true))
      pure (Except.ok (gs, ← dropped.get)))
    (fun e => do pure (Except.error (← firstLine e.toMessageData)))
  match exported with
  | .error msg => return s!"not exported: {msg}"
  | .ok (gs, dropped) =>
    if gs.isEmpty then return "closed by the evaluation"
    let mut how : Array String := #[]
    for (name, tac) in closers do
      let s ← saveState
      let ok ← tryCatchRuntimeEx
        (withCurrHeartbeats do
          let mut rest := #[]
          for eg in gs do
            rest := rest ++ (← Tactic.run eg (Tactic.withoutRecover (evalTactic tac))).toArray
          -- a goal error recovery admitted is not closed
          let admitted ← gs.anyM fun eg => do
            return (← instantiateMVars (mkMVar eg)).hasSorry
          pure (rest.isEmpty && !admitted))
        (fun _ => pure false)
      s.restore
      if ok then how := how.push name
    let lost := if dropped == 0 then "" else s!", {dropped} state premise{if dropped == 1 then "" else "s"} dropped"
    if how.isEmpty then
      let mut shown := ""
      if ← getBoolOption `sol_export_measure.show then
        for eg in gs do shown := shown ++ "\n" ++ toString (← ppGoal eg)
      return s!"exported, open ({gs.length} goal{if gs.length == 1 then "" else "s"}{lost}){shown}"
    return s!"closed by {" | ".intercalate how.toList}{lost}"

/-- `#sol_export_measure φ`: `sol_prove` on `⊢ φ`, then each leaf measured. -/
elab "#sol_export_measure " φ:term : command => liftTermElabM do
  let ty ← Term.elabTerm (← `(Proves _ RuleSet.all [] Hyps.nil $φ)) (some (.sort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let g ← mkFreshExprMVar ty
  let leaves ← tryCatchRuntimeEx
    (withCurrHeartbeats do
      let leaves ← Tactic.run g.mvarId! (Tactic.withoutRecover (evalTactic (← `(tactic| sol_prove))))
      if (← instantiateMVars g).hasSorry then throwError "sol_prove admitted a goal"
      pure (Except.ok leaves))
    (fun e => do pure (Except.error (← firstLine e.toMessageData)))
  match leaves with
  | .error msg => logInfo m!"{φ}: sol_prove failed: {msg}"
  | .ok leaves =>
    let mut lines := #[]
    let mut i := 1
    for l in leaves do
      lines := lines.push s!"  leaf {i}: {← measureLeaf l}"
      i := i + 1
    logInfo m!"{φ}: {leaves.length} leaves\n{"\n".intercalate lines.toList}"

end Solidity.LeafExport
