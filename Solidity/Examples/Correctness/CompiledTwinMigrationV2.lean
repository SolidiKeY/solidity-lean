import Lean
import Solidity.TrustSurface.CompiledTwinMigrationV2
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.DeclarationFacts
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.RewriteSyntax
import Solidity.Calculus.RuleShapes
import Solidity.Calculus.RuleSyntax.Print
import Solidity.Calculus.Symex
import Solidity.Evm.Machine
import Solidity.Semantics.Run
import Solidity.Syntax.Elab.Context
import Solidity.Syntax.Elab.Values
import Solidity.Syntax.Quote
import Solidity.Syntax.Splice
import Solidity.Tools.Common
import Solidity.Tools.Counterexample

/-!
# Checks of the compiled-twin migration protocol, version 2

Against the owning modules: each of the 28 exact pairs names an existing
logical declaration whose `implemented_by` target is exactly its compiled
twin, the names print as the frozen CIFIX inventory, and each replacement is
safe and carries no compiler override. Controls: evidence for another pair, a
forged route and a v1-equality claim are refused; interpreter pairs stay open.
-/

namespace Solidity.Examples.CompiledTwinMigrationV2

open Lean Elab Command
open Solidity.TrustSurface.CompiledTwinMigrationV2

/-! ## Exact coverage -/

example : interpreterOpen.length = 21 := by decide
example : memoFrame.length = 5 := by decide
example : loops.length = 2 := by decide
example : pairs.length = 28 := by decide
example : pairs.Nodup := by decide
example : (inventory.filter (·.2.isSome)).length = 7 := by decide
example : ∀ r ∈ routes, routeOf r.pair = some r := by decide
example : ∀ p ∈ interpreterOpen, routeOf p = none := by decide
example : ∀ p ∈ interpreterOpen, family p = some .interpreter := by decide
example : ∀ r ∈ memoFrame, family r.pair = some .memoFrame := by decide
example : ∀ r ∈ loops, family r.pair = some .loop := by decide

/-- The frozen inventory's pairs (`b3a3a92b887d`'s
`trust-implemented-by-baseline.json`, the 28 rows without links). -/
def frozen : List (String × String) := [
  ("_private.Solidity.Calculus.RuleShapes.0.Solidity.evalNames",
    "_private.Solidity.Calculus.RuleShapes.0.Solidity.evalNamesImpl"),
  ("Solidity.CallMemo.body?", "Solidity.CallMemo.bodyImpl?"),
  ("Solidity.CallMemo.setBody", "Solidity.CallMemo.setBodyImpl"),
  ("Solidity.Decide.evalCore.unsafe_impl_3", "Solidity.Decide.evalCore.unsafe_1"),
  ("Solidity.Decide.reduceExpr.unsafe_impl_3", "Solidity.Decide.reduceExpr.unsafe_1"),
  ("Solidity.DeclarationFacts.elabDeclarationFacts.unsafe_impl_3",
    "Solidity.DeclarationFacts.elabDeclarationFacts.unsafe_1"),
  ("Solidity.elabAgainstWith.unsafe_impl_3", "Solidity.elabAgainstWith.unsafe_1"),
  ("Solidity.Evm.loopRun", "Solidity.Evm.loopImpl"),
  ("Solidity.freshName.unsafe_impl_3", "Solidity.freshName.unsafe_1"),
  ("Solidity.intOf?.unsafe_impl_3", "Solidity.intOf?.unsafe_1"),
  ("Solidity.natOf?.unsafe_impl_5", "Solidity.natOf?.unsafe_3"),
  ("Solidity.QMemo.add", "Solidity.QMemo.addImpl"),
  ("Solidity.QMemo.find", "Solidity.QMemo.findImpl"),
  ("Solidity.RecThunk.get", "_private.Solidity.Syntax.Elab.Context.0.Solidity.RecThunk.getImpl"),
  ("Solidity.Seq.goalFits.unsafe_impl_3", "Solidity.Seq.goalFits.unsafe_1"),
  ("Solidity.Seq.prove.unsafe_impl_23", "Solidity.Seq.prove.unsafe_21"),
  ("Solidity.Symex.normValid.unsafe_impl_3", "Solidity.Symex.normValid.unsafe_1"),
  ("Solidity.Symex.normValid.unsafe_impl_6", "Solidity.Symex.normValid.unsafe_4"),
  ("Solidity.TLoop.run", "Solidity.TLoop.runImpl'"),
  ("Solidity.Tools.certifyLong.unsafe_impl_3", "Solidity.Tools.certifyLong.unsafe_1"),
  ("Solidity.Tools.elabCounterexample.unsafe_impl_10", "Solidity.Tools.elabCounterexample.unsafe_8"),
  ("Solidity.Tools.elabCounterexample.unsafe_impl_7", "Solidity.Tools.elabCounterexample.unsafe_5"),
  ("Solidity.Tools.evalLines.unsafe_impl_3", "Solidity.Tools.evalLines.unsafe_1"),
  ("Solidity.Tools.evalSolRefute.unsafe_impl_5", "Solidity.Tools.evalSolRefute.unsafe_3"),
  ("Solidity.Tools.evalSolRefute.unsafe_impl_8", "Solidity.Tools.evalSolRefute.unsafe_6"),
  ("Solidity.Tools.resolveTarget?.unsafe_impl_3", "Solidity.Tools.resolveTarget?.unsafe_1"),
  ("Solidity.Tools.resolveTarget?.unsafe_impl_6", "Solidity.Tools.resolveTarget?.unsafe_4"),
  ("Solidity.Walk.evalQuoteOpt", "Solidity.Walk.evalQuoteOptImpl")]

-- The protocol's pairs print exactly as the frozen inventory, as a set.
#guard pairs.length == frozen.length &&
  pairs.all fun p => frozen.contains (p.logical.toString, p.compiled.toString)

/-- A compiler-generated bridge name `<f>.unsafe_impl_<k>`. -/
def generated (n : Lean.Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "unsafe_impl_"
  | _ => false

-- The 19 compiler-generated pairs are the interpreter sites other than the
-- explicit `evalNames` and `evalQuoteOpt` calls.
#guard (pairs.filter (generated ·.logical)).length == 19
#guard pairs.all fun p => !generated p.logical || interpreterOpen.contains p

-- Every explicit pair (all seven routed ones, `evalNames`, `evalQuoteOpt`) is
-- bound exactly: both declarations exist and the logical one's `implemented_by`
-- target is the compiled twin. Lean numbers generated bridges per elaboration
-- (this build may number them differently from the frozen inventory), so a
-- generated pair is checked by its stems: its declaration's namespace holds a
-- generated bridge implemented by a generated twin in the compiled namespace.
-- Its exact numbering is bound by the audit's fresh trust extraction.
-- Every replacement exists, is safe and has no compiler override.
run_cmd liftTermElabM do
  let env ← getEnv
  for p in pairs do
    if generated p.logical then
      let bound := env.constants.toList.any fun (n, _) =>
        generated n && n.getPrefix == p.logical.getPrefix &&
          (Compiler.getImplementedBy? env n).any (·.getPrefix == p.compiled.getPrefix)
      unless bound do throwError "no generated bridge for {p.logical} / {p.compiled}"
    else
      unless env.contains p.logical && env.contains p.compiled do
        throwError "missing declaration in pair {p.logical} / {p.compiled}"
      unless Compiler.getImplementedBy? env p.logical == some p.compiled do
        throwError "{p.logical} is not implemented by {p.compiled}"
  for r in routes do
    for n in [r.replacement.logical, r.replacement.compiled] do
      let some info := env.find? n | throwError "missing replacement {n}"
      if info.isUnsafe || info.isPartial || (Compiler.getImplementedBy? env n).isSome then
        throwError "replacement {n} is unsafe, partial or overridden"

-- The published exports use only the standard axioms.
run_cmd liftTermElabM do
  for n in [``produce, ``inventory, ``consume, ``consume_sound, ``no_upgrade,
      ``consume_wrong_pair, ``consume_produce, ``produce_eq_none_iff, ``Route.proof] do
    for a in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "nonstandard axiom in {n}: {a}"

/-! ## Controls -/

/-- Each route's own evidence is accepted for its own pair and refused for
every other pair, and for every other route. -/
example : ∀ r ∈ routes, ∀ r' ∈ routes,
    ((produce r.pair).map fun e => consume r'.pair (.migration r') e) =
      some (r == r') := by decide

/-- Forged route: a valid `bodyRead` proof filed under `QMemo.find`'s pair. -/
example : consume Route.quoteRead.pair (.migration .bodyRead)
    ⟨Route.quoteRead.pair, .migration .bodyRead, Route.proof .bodyRead⟩ = false := by decide

/-- Wrong-pair evidence: `QMemo.find`'s entry, relabelled with `QMemo.add`'s
route, is refused for `QMemo.add`. -/
example : consume Route.quoteWrite.pair (.migration .quoteWrite)
    ⟨Route.quoteRead.pair, .migration .quoteWrite, Route.proof .quoteWrite⟩ = false :=
  consume_wrong_pair (by decide)

/-- Unsupported v1 equality: no evidence is accepted as an original claim,
and none can even be built. -/
example (p : Pair) (e : Entry) : consume p .original e = false := no_upgrade p e
example (p : Pair) : ¬ ∃ e : Entry, e.pair = p ∧ e.claim = .original :=
  fun ⟨e, _, h⟩ => e.claim_ne_original h

/-- Unsupported pairs stay open; every frozen pair outside the routes is one. -/
example : ∀ p ∈ interpreterOpen, (produce p).isNone = true := by decide
example : ∀ p ∈ pairs, (produce p).isNone = true ↔ p ∈ interpreterOpen := by decide

/-- A consumer that accepted `TLoop.run`'s evidence may read the loop's
logical outcome from a fuel-bounded run, and nothing about `runImpl'`. -/
example {α : Type} (e : Entry) (h : consume Route.typedLoop.pair (.migration .typedLoop) e = true)
    (body : α → TRes α) (c : α → TRes Bool) (n : Nat) (σ : α) (r : TRes α)
    (hn : TLoop.iterN body c n σ = .inr r) : TLoop.run body c σ = r := by
  obtain ⟨-, -, r', hr', -, hg⟩ := consume_sound h
  cases hr'
  exact hg α body c n σ r hn

-- The audit's replay (`scripts/trust/cifix-twin-migration-audit.mjs`)
-- elaborates against this interface: all 28 rows, open rows exactly the
-- interpreter sites, every migration accepted and never upgraded.
run_cmd liftTermElabM do
  let mut rows := 0
  let mut migrations := 0
  for (p, entry) in inventory do
    rows := rows + 1
    match entry with
    | none => unless interpreterOpen.contains p do throwError "unexpected open pair"
    | some e =>
      let .migration r := e.claim | throwError "unexpected original claim"
      unless consume p (.migration r) e && !consume p .original e do
        throwError "migration refusal or original upgrade"
      unless memoFrame.contains r || loops.contains r do throwError "unknown route"
      migrations := migrations + 1
  unless rows == 28 && migrations == 7 do throwError "inventory is not 28 rows with 7 migrations"

end Solidity.Examples.CompiledTwinMigrationV2
