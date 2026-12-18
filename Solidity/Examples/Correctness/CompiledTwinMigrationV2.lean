import Lean
import Solidity.TrustSurface.CompiledTwinMigrationV2
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.DeclarationFacts
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.RewriteSyntax
import Solidity.Calculus.RuleShapes
import Solidity.Calculus.RuleSyntax.Print
import Solidity.Calculus.Symex
import Solidity.Syntax.Elab.Context
import Solidity.Syntax.Elab.Values
import Solidity.Syntax.Quote
import Solidity.Syntax.Splice
import Solidity.Tools.Common
import Solidity.Tools.Counterexample

/-! # Checks of the compiled-twin migration protocol, version 2

The 28 pairs print as the trust baseline's unlinked rows. Each of the nine
explicit pairs is bound exactly in the owning modules; the 19 compiler-generated
pairs only by namespace stems and counts (see below). Replacements are safe.
Controls refuse wrong-pair and forged-route evidence; refusal of v1 equality
is enforced by the types (`Claim.Holds .original := False`). -/

namespace Solidity.Examples.CompiledTwinMigrationV2

open Lean Elab Command
open Solidity.TrustSurface.CompiledTwinMigrationV2

example : interpreterOpen.length = 21 ∧ memoFrame.length = 5 ∧ loops.length = 2 := by decide
example : pairs.length = 28 ∧ pairs.Nodup := by decide
example : (inventory.filter (·.2.isSome)).length = 7 := by decide
example : ∀ r ∈ routes, routeOf r.pair = some r ∧ family r.pair = some r.family := by decide
example : ∀ p ∈ interpreterOpen, family p = some .interpreter := by decide
example : memoFrame.all (·.family == .memoFrame) && loops.all (·.family == .loop) := by decide
#guard [Family.interpreter, .memoFrame, .loop].map Family.label == ["interpreter", "memo/frame", "loop"]
#guard routes.all fun r => !(Route.parentObligation r).isEmpty

/-- A compiler-generated bridge name `<f>.unsafe_impl_<k>`. -/
def generated : Lean.Name → Bool
  | .str _ s => s.startsWith "unsafe_impl_"
  | _ => false

#guard (pairs.filter (generated ·.logical)).length == 19 && pairs.all fun p => !generated p.logical || interpreterOpen.contains p

-- Names: the 28 pairs are exactly the unlinked rows of the trust baseline.
-- Bindings: an explicit pair's logical declaration is `implemented_by` exactly
-- its twin. Lean numbers generated bridges per elaboration (Lake's build may
-- differ from the baseline's), so for each declaration stem this build must
-- hold at least as many generated bridges into the twin's stem as the
-- inventory lists; exact numbers are bound by the audit's trust extraction.
run_cmd liftTermElabM do
  let json ← IO.ofExcept <| Json.parse
    (← IO.FS.readFile "scripts/trust/trust-implemented-by-baseline.json")
  let rows ← IO.ofExcept <| json.getObjValAs? (Array Json) "rows"
  let mut frozen := #[]
  for row in rows do
    if (row.getObjValAs? (Array String) "links").toOption == some #[] then
      frozen := frozen.push (← IO.ofExcept <| row.getObjValAs? String "declaration",
        ← IO.ofExcept <| row.getObjValAs? String "implementation")
  unless frozen.size == 28 && pairs.all fun p => frozen.contains (p.logical.toString, p.compiled.toString) do
    throwError "the protocol's pairs differ from the frozen unlinked rows"
  let env ← getEnv
  let bridges := env.constants.toList.filterMap fun (n, _) =>
    if generated n then (Compiler.getImplementedBy? env n).map (n.getPrefix, ·.getPrefix) else none
  for p in pairs do
    if generated p.logical then
      let stems := (p.logical.getPrefix, p.compiled.getPrefix)
      unless (pairs.filter fun q => generated q.logical &&
          (q.logical.getPrefix, q.compiled.getPrefix) == stems).length ≤ bridges.count stems do
        throwError "too few generated bridges for {p.logical} / {p.compiled}"
    else unless env.contains p.compiled &&
        Compiler.getImplementedBy? env p.logical == some p.compiled do
      throwError "{p.logical} is not implemented by {p.compiled}"
  for r in routes do
    for n in [(Route.replacement r).logical, (Route.replacement r).compiled] do
      let some info := env.find? n | throwError "missing replacement {n}"
      if info.isUnsafe || info.isPartial || (Compiler.getImplementedBy? env n).isSome then
        throwError "replacement {n} is not a plain safe definition"

-- The exports depend only on propext, Classical.choice and Quot.sound.
run_cmd liftTermElabM do
  for n in [``produce, ``inventory, ``consume, ``consume_sound, ``no_upgrade,
      ``consume_wrong_pair, ``consume_produce, ``produce_eq_none_iff, ``Route.proof,
      ``Entry.claim_ne_original] do
    for a in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "nonstandard dependency of {n}: {a}"

/-- Each route's evidence is accepted for its own pair and route only. -/
example : ∀ r ∈ routes, ∀ r' ∈ routes,
    ((produce r.pair).map fun e => consume r'.pair (.migration r') e) = some (r == r') := by decide

/-- Forged route: a valid `bodyRead` proof filed under `QMemo.find`'s pair. -/
example : consume Route.quoteRead.pair (.migration .bodyRead)
    ⟨Route.quoteRead.pair, .migration .bodyRead, Route.proof .bodyRead⟩ = false := by decide

/-- Wrong pair: evidence for `QMemo.find` presented for `QMemo.add`'s claim. -/
example : consume Route.quoteWrite.pair (.migration .quoteWrite)
    ⟨Route.quoteRead.pair, .migration .quoteWrite, Route.proof .quoteWrite⟩ = false :=
  consume_wrong_pair (by decide)

/-- Unsupported pairs stay open, and only they. -/
example : ∀ p ∈ pairs, (produce p).isNone = true ↔ p ∈ interpreterOpen := by decide

/-- An accepted `TLoop.run` migration gives the loop's logical outcome from a
fuel-bounded run, and nothing about `runImpl'`. -/
example {α : Type} (e : Entry) (h : consume Route.typedLoop.pair (.migration .typedLoop) e = true)
    (body : α → TRes α) (c : α → TRes Bool) (n : Nat) (σ : α) (r : TRes α)
    (hn : TLoop.iterN body c n σ = .inr r) : TLoop.run body c σ = r := by
  obtain ⟨-, -, r', hr', -, hg⟩ := consume_sound h
  cases hr'
  exact hg α body c n σ r hn

-- The audit replay's shape: open rows are exactly interpreter sites; every
-- migration is accepted and never upgraded.
run_cmd liftTermElabM do
  for (p, entry) in inventory do
    match entry with
    | none => unless interpreterOpen.contains p do throwError "unexpected open pair"
    | some e =>
      let .migration r := e.claim | throwError "unexpected original claim"
      unless consume p (.migration r) e && !consume p .original e &&
          (memoFrame.contains r || loops.contains r) do
        throwError "migration refusal, original upgrade or unknown route"

end Solidity.Examples.CompiledTwinMigrationV2
