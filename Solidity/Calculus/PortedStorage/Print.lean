import Solidity.Calculus.PortedStorage
import Solidity.Calculus.DelabRules

/-!
# Printing the ported storage rules

`PortedStorage.StorageTaclet C k m F p` at schema variables prints as the solkey line
it was written as, `dl{ ⟨[ s; ]⟩ ⇝ p }`, the variables under their own names
and the call as `fc`.  The line is for reading: it names neither the judgement
nor the discard's side conditions.  A rule at concrete parts is left to the
default printer.
-/

namespace Solidity
namespace PortedStorage

open Lean PrettyPrinter Delaborator SubExpr Meta

/-- The name of a schema variable. -/
def schemaName? (e : Expr) : MetaM (Option String) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isFVar then return some (← e.fvarId!.getUserName).eraseMacroScopes.toString
  return none

/-- The find and the premise of a rule, as text, where its form's parts are
schema variables and its premise is the form's own (`prog` over the same
parts). -/
def ruleText? (F p : Expr) : MetaM (Option (String × String)) := do
  let F := (← instantiateMVars F).consumeMData
  let p := (← instantiateMVars p).consumeMData
  unless p.isAppOfArity ``Premise.unfold 6 do return none
  let P := (p.getArg! 4).consumeMData
  let a := F.getAppArgs
  let var (i : Nat) : MetaM (Option String) := schemaName? a[i]!
  let same (prog : Lean.Name) (from_ : Nat) : Bool :=
    P.isAppOf prog && (a.extract from_ a.size).all P.getAppArgs.contains
  let call (i : Nat) : MetaM Bool := do
    return (← (a.extract i (i + 4)).allM fun x => return (← schemaName? x).isSome)
  match F.getAppFn.constName? with
  | some ``Find.assignValue =>
    let (some v, some sp, some e) := (← var 3, ← var 4, ← var 5) | return none
    unless same ``assignValueProg 3 do return none
    return some (s!"{v} = ({sp} = {e})", s!"⟨[ pvType pv = {e}; {sp} = pv; {v} = pv; ]⟩")
  | some ``Find.popRef =>
    let some b ← var 3 | return none
    if P.isAppOf ``Prog.nil then return some (s!"{b}.pop", "⟨[ ]⟩")
    unless same ``popRefUnfoldProg 3 do return none
    return some (s!"{b}.pop", s!"⟨[ aliasType storage sp = {b}; sp.pop; ]⟩")
  | some ``Find.callPopRef =>
    unless (← call 5) && same ``callPopRefUnfoldProg 5 do return none
    return some ("fc.pop", "⟨[ aliasType storage sp = fc; sp.pop; ]⟩")
  | some ``Find.callFieldRead =>
    let (some lhs, some fld) := (← var 6, ← var 11) | return none
    unless (← call 7) && same ``callFieldReadProg 6 do return none
    return some (s!"{lhs} = fc.{fld}", s!"⟨[ aliasType storage sp = fc; {lhs} = sp.{fld}; ]⟩")
  | some ``Find.callIndexRead =>
    let (some lhs, some ie) := (← var 7, ← var 13) | return none
    unless (← call 9) && same ``callIndexReadProg 7 do return none
    return some (s!"{lhs} = fc[{ie}]", s!"⟨[ aliasType storage sp = fc; {lhs} = sp[{ie}]; ]⟩")
  | some ``Find.callPush =>
    let some lsv ← var 5 | return none
    unless (← call 6) && same ``callPushProg 5 do return none
    return some (s!"{lsv} = fc.push()", s!"⟨[ aliasType storage sp = fc; {lsv} = sp.push(); ]⟩")
  | _ => return none

/-- `StorageTaclet C k m F p`: `dl{ ⟨[ s; ]⟩ ⇝ p }`, solkey's line. -/
@[delab app.Solidity.PortedStorage.StorageTaclet]
def delabStorageTaclet : Delab := do
  unless ← ppOn do failure
  let e ← getExpr
  guard (e.getAppNumArgs == 6)
  let some (s, p) ← ruleText? (e.getArg! 4) (e.getArg! 5) | failure
  let m ← whnfR (e.getArg! 2)
  let line := match m.constName? with
    | some ``Modality.box => s!"dl\{ [ {s}; ] ⇝ {p} }"
    | some ``Modality.diamond => s!"dl\{ ⟨ {s}; ⟩ ⇝ {p} }"
    | _ => s!"dl\{ ⟨[ {s}; ]⟩ ⇝ {p} }"
  match Parser.runParserCategory (← getEnv) `term line with
  | .ok stx => return ⟨stx⟩
  | .error _ => failure

end PortedStorage
end Solidity
