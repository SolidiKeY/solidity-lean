import Lean

/-!
# The source trust lint does not catch programmatic declaration injection

Claim: a Lean module can introduce an unchecked logical dependency — an
injected `.axiomDecl`, or a declaration added through the kernel's
unchecked entry point — from ordinary **safe** elaboration code, without any
finding from `scripts/check-trust.mjs` (`findings`, the forbidden-token scan)
and therefore without failing the lane gate (`scripts/ci/checks-fast.sh:25`
runs only that lint, never the transitive audit).

The culprit is the forbidden-token regex at `scripts/check-trust.mjs:77`:
`\b(?:sorry|sorryAx|native_decide|axiom|ofReduceBool)\b|…`. Its `\baxiom\b`
alternative matches the *keyword* `axiom`, but the metaprogramming that
injects one spells it `Declaration.axiomDecl` / `.axiomDecl` — the trailing
`Decl` removes the word boundary after `axiom`, so the token is not matched.
`addDecl`, `addDeclWithoutChecking` and `mkAxiomValEx` are not listed at all.
The companion test `axiom-injection-lint.test.mjs` exercises the real
`findings` on an injection fixture and asserts it reports nothing, then builds
the fixture to confirm the injected dependency is real and that
`#print axioms` is what surfaces it.

This is a checker-coverage witness, not a proof of a false proposition: the
transitive audit (`scripts/AxiomAudit.lean`, and `collectAxioms` as used by
`Examples/RedTeam/Trust/HeadlineAxioms.lean`) does catch the injected
dependency on every declaration that reaches it, and on an in-scope free
constant directly. The gap is that this stronger audit runs only in the full
build jobs (`.github/workflows/lean.yml:125`, `trust.yml:59`), not in the fast
`checks`/`gate.sh` path that lanes merge against. The present module installs
no injected declaration; it is library-safe and audits clean.

Suggested fix: extend the forbidden-token scan at `scripts/check-trust.mjs:77`
to the injection surface (`axiomDecl`, `addDeclWithoutChecking`,
`addDeclCore`, `mkAxiomValEx`, and `\baddDecl\b` outside the inventoried
elaborator sites), or run the transitive `scripts/AxiomAudit.lean` from a
build-free gate entry so the fast `checks` path enforces the axiom boundary it
currently defers to the full build.
-/
namespace Solidity.Examples.RedTeam.Trust.AxiomInjectionLint

open Lean Elab Command

-- The escape surface the forbidden-token scan does not inventory is real and
-- reachable from safe `CommandElabM`: each name resolves in the environment.
-- This references the API without installing anything.
run_elab do
  for n in [``Lean.addDecl, ``Lean.Declaration.axiomDecl, ``Lean.mkAxiomValEx] do
    unless (← getEnv).contains n do
      throwError "expected injection-surface constant to exist: {n}"

/-- Positive control (`True`): the transitive dependency query is the real
guard. A library-safe declaration that installs nothing has an empty axiom
closure, so this witness module introduces no logical dependency of its own. -/
theorem clean : True := trivial

-- The transitive query is the compile-time assertion; an empty closure here
-- means this witness module introduces no logical dependency of its own.
run_elab do
  let dependencies ← collectAxioms ``clean
  unless dependencies.isEmpty do
    throwError "unexpected logical dependencies: {dependencies}"

#print axioms clean

end Solidity.Examples.RedTeam.Trust.AxiomInjectionLint
