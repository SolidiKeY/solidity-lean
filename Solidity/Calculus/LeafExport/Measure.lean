import Solidity.Calculus.LeafExport.Tactic

/-!
# Measuring the export on a specification's leaves

`#sol_export_measure φ` runs `sol_prove` on `⊢ φ` and, on each leaf it
leaves, `sol_export` followed by `omega`, `grind` and `bv_decide`, one at a
time.  It prints one line per leaf (`closed by omega`, `exported, open`,
`not exported: …`) and adds no declaration: a measurement, never a proof.
Each leaf runs under its own heartbeat budget at the default limit, so one
slow leaf does not hide the others; nothing raises the limit.
-/
namespace Solidity.LeafExport

open Lean Meta Elab Tactic Command

/-- The first line of a message, at most `n` characters. -/
def firstLine (m : MessageData) (n : Nat := 160) : IO String := do
  let s ← m.toString
  let l := (s.splitOn "\n").headD ""
  return if l.length > n then (l.take n) ++ "…" else l

/-- What happened to one leaf. -/
def measureLeaf (g : MVarId) : TermElabM String := do
  let closers : List (String × TSyntax `tactic) :=
    [("omega", ← `(tactic| omega)), ("grind", ← `(tactic| grind)),
     ("bv_decide", ← `(tactic| bv_decide))]
  let exported ← tryCatchRuntimeEx
    (withCurrHeartbeats do
      let gs ← Tactic.run g (evalTactic (← `(tactic| sol_export)))
      pure (Except.ok gs))
    (fun e => do pure (Except.error (← firstLine e.toMessageData)))
  match exported with
  | .error msg => return s!"not exported: {msg}"
  | .ok gs =>
    if gs.isEmpty then return "closed by the evaluation"
    let mut how : Array String := #[]
    for (name, tac) in closers do
      let s ← saveState
      let ok ← tryCatchRuntimeEx
        (withCurrHeartbeats do
          let mut rest := #[]
          for eg in gs do rest := rest ++ (← Tactic.run eg (evalTactic tac)).toArray
          pure rest.isEmpty)
        (fun _ => pure false)
      s.restore
      if ok then how := how.push name
    if how.isEmpty then
      return s!"exported, open ({gs.length} goal{if gs.length == 1 then "" else "s"})"
    return s!"closed by {" | ".intercalate how.toList}"

/-- `#sol_export_measure φ`: `sol_prove` on `⊢ φ`, then each leaf measured. -/
elab "#sol_export_measure " φ:term : command => liftTermElabM do
  let ty ← Term.elabTerm (← `(Proves _ RuleSet.all [] Hyps.nil $φ)) (some (.sort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let g ← mkFreshExprMVar ty
  let leaves ← tryCatchRuntimeEx
    (withCurrHeartbeats do
      pure (Except.ok (← Tactic.run g.mvarId! (evalTactic (← `(tactic| sol_prove))))))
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
