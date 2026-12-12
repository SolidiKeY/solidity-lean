import Solidity.Tools.SourceCounterexample

/-!
# Falsifying a residual obligation by small concrete instances

A certified row stays `pending` when the calculus leaves open branches and the
certified search (`refuteSource?`) finds no witness: that search draws its
values from pools without the specification's own literals. The free variables
of a residual sequent are the obligation's leading binders (the arguments) and
the prestate it reads (storage, sender, value, time, funds). This tool
instantiates exactly those with small concrete values and evaluates the typed
run of the whole original obligation (`Fml.eval3Peel`), not the residual leaf:
a leaf instance alone says nothing about the obligation.

The search is bounded (`budget`, at most 4096 candidates, then the existing
64-round shrink) and deterministic (fixed seed `1212`). It tries every
combination of pooled arguments at the all-default storage first, then random
storages and transactions drawn by `genCandidate`, every pool widened by the
specification's literals (`SpecProblem.lits`) and their neighbours.

A found instance is never reported on the search alone. It is turned into the
same proof shape as `refuteSource?` (`Fml.not_valid_of_eval3Peel` at the exact
goal), kernel-checked, and then accepted only if the existing companion
`sourceCounterexampleCandidateV1?` re-validates that proof against the exact
goal. The fragment is `refuteSource?`'s: primitive storage, named primitive
argument binders, an empty external-response table.
-/

namespace Solidity.Tools

open Lean Elab Term Meta

/-- The fixed seed of the residual search: reruns propose the same instances. -/
def residualSeed : Nat := 1212

/-- The candidate ceiling, whatever budget a caller asks for. -/
def residualCap : Nat := 4096

/-- Only binders over primitive values lead the formula (`refuteSource?`'s
fragment): every leading binder is an argument the report can name. -/
def residualPrimitivePrefix {C : Contract} : {Γ : Ctx} → Fml C Γ → Bool
  | _, .all _ _ body => residualPrimitivePrefix body
  | _, .bind _ _ (.val _) body => residualPrimitivePrefix body
  | _, .bind .. => false
  | _, _ => true

/-- The bounded search over the residual's free variables. `lits` widens every
pool; the result is a candidate on which the original obligation evaluates to
`ff`, shrunk, or `none`. This is a proposal, never a verdict. -/
def residualSearch (C : Contract) (φ : Fml C []) (lits : List Int) (budget : Nat) :
    Option (Cand C) := Id.run do
  let budget := min budget residualCap
  let ps := (Fml.params φ).filterMap fun (x, p) => match x with
    | .user n => some (n, p)
    | .fresh .. => none
  let refutes (c : Cand C) : Bool :=
    Fml.eval3Peel (poolDom (c.argInts ++ lits)) c.vals (c.tstate C) φ = .ff
  let combos := productsWithin (budget / 2) (ps.map fun (_, p) => poolVals lits p)
  let mut tried := 0
  let mut found : Option (Cand C) := none
  for vs in combos do
    tried := tried + 1
    let c : Cand C := { st := Storage.init C, args := ps.map (·.1) |>.zip vs }
    if refutes c then found := some c; break
  if found.isNone then
    let mut g := mkStdGen residualSeed
    for _ in [0:budget - tried] do
      let (c, g') := (genCandidate C lits ps true).run g
      g := g'
      if refutes c then found := some c; break
  return found.map (·.shrink refutes 64)

/-- The literals of `f`'s clauses, or none when `f` is not a function of `C`. -/
def residualLits (C : Contract) (f : Option String) : List Int :=
  match f with
  | none => []
  | some f => match SpecProblem.of C f with
    | .ok P => P.lits
    | .error _ => []

/-- Search the residual's free variables, then certify through the existing
path. `none` unless a proof of the exact goal's negation is kernel-checked and
re-validated by `sourceCounterexampleCandidateV1?`. Budget zero does no search. -/
def residualFalsify? (goalTy : Expr) (function : Option String := none) (budget : Nat := 2048) :
    TermElabM (Option SourceCounterexample) := do
  if budget == 0 then return none
  let saved ← Term.saveState
  let messages ← Core.getMessageLog
  let result ← withCurrHeartbeats <| tryCatchRuntimeEx (do
    let goalTy ← instantiateMVars goalTy
    if goalTy.hasMVar || goalTy.hasFVar || goalTy.hasSorry then return none
    let (``Fml.Valid, #[cE, φE]) := goalTy.consumeMData.getAppFnArgs | return none
    unless cE.isConst do return none
    unless ← isProp goalTy do return none
    unless ← isDefEq (← inferType cE) (mkConst ``Contract) do return none
    let (``Fml, #[formulaC, Γ]) := (← whnf (← inferType φE)).getAppFnArgs | return none
    unless ← isDefEq formulaC cE do return none
    unless (← whnf Γ).isAppOf ``List.nil do return none
    let C ← unsafe evalExpr Contract (mkConst ``Contract) cE
    unless C.vars.all (fun (_, type) => type.isPrimitive) do return none
    let φ ← unsafe evalExpr (Fml C []) (← inferType φE) (← Symex.evaluable φE)
    unless residualPrimitivePrefix φ do return none
    let ps := Fml.params φ
    let names := ps.filterMap fun
      | (.user name, _) => some name
      | _ => none
    unless names.length == ps.length && names.eraseDups.length == names.length &&
        names.all (fun name => !name.isEmpty) do return none
    let lits := residualLits C function
    let some c := residualSearch C φ lits budget | return none
    unless c.tx.ext.isEmpty do return none
    -- The certificate's domain is the candidate's own (`poolDom c.argInts`), as
    -- `sourceCounterexampleCandidateV1?` requires: re-check the instance there.
    unless Fml.eval3Peel (poolDom c.argInts) c.vals (c.tstate C) φ = .ff do return none
    let domE := mkApp (mkConst ``poolDom) (toExpr c.argInts)
    let stateE := mkApp2 (mkConst ``Cand.tstate) cE (c.quote cE)
    let valsE := toExpr c.vals
    let evaluated ← mkAppM ``Fml.eval3Peel #[domE, valsE, stateE, φE]
    let failure ← mkDecideProof (← mkEq evaluated (mkConst ``Tri.ff))
    let proof ← instantiateMVars (← mkAppM ``Fml.not_valid_of_eval3Peel #[valsE, stateE, failure])
    if proof.hasMVar || proof.hasFVar || proof.hasSorry then return none
    unless ← isDefEq (← inferType proof) (mkNot goalTy) do return none
    let ⟨_, σ, ψ⟩ := Fml.peel c.vals (c.tstate C) φ
    let witness : Witness C :=
      { cand := c, failing := [], outcome := Fml.outcome (poolDom c.argInts) σ ψ }
    let original : SourceCounterexample := {proof, report := sourceWitnessJson C witness}
    -- The existing companion kernel-checks the proof at the exact goal and
    -- recovers the same candidate; anything else is no refutation.
    let some _ ← sourceCounterexampleCandidateV1? goalTy original | return none
    return some original)
    fun _ => pure none
  if result.isNone then saved.restore
  else Core.setMessageLog messages
  return result

/-- The report of a retained residual refutation, in the shape of the frontend's
certified rows: the name of the retained theorem and its axioms. The caller
must have added that theorem at the exact negated goal. -/
def residualReport (original : SourceCounterexample) (declaration : Lean.Name) (axioms : Array Lean.Name) : Json :=
  original.report
    |>.setObjVal! "certified" (toJson true)
    |>.setObjVal! "goalKind" (toJson "fmlValid")
    |>.setObjVal! "search" (toJson "residual")
    |>.setObjVal! "seed" (toJson residualSeed)
    |>.setObjVal! "certificateDeclaration" (toJson declaration.toString)
    |>.setObjVal! "axioms" (toJson (axioms.map Lean.Name.toString))

end Solidity.Tools
