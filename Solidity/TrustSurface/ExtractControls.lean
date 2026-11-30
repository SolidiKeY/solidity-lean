import Solidity.TrustSurface.Extract
open Lean Meta Elab Command
private opaque hidden : Nat := 7
private opaque opaqueWrapper : Nat := hidden
private def executable : Nat := hidden
private def implementation : Nat := hidden
private def logical : Nat := 7
private inductive ConstructorControl where
  | node : Fin hidden → ConstructorControl
private theorem proofOnly : True := (fun _ : Nat => True.intro) hidden
private theorem choiceUsed : Nonempty Nat := ⟨Classical.choice (show Nonempty Nat from ⟨7⟩)⟩
run_elab do
  let env ← match Lean.Compiler.setImplementedBy (← getEnv) ``logical ``implementation with
    | .ok env => pure env
    | .error err => throwError "invalid control override: {err}"
  withEnv env do
    for root in [``opaqueWrapper, ``executable, ``logical, ``ConstructorControl] do
      let names ← Solidity.TrustSurface.collectTrustedSurface [root]
      unless names.contains (``hidden).toString do throwError "executable dependency omitted: {root}"
    let names ← Solidity.TrustSurface.collectTrustedSurface [``logical]
    unless names.contains (``implementation).toString do throwError "implementation target omitted"
    let proofNames ← Solidity.TrustSurface.collectTrustedSurface [``proofOnly]
    if proofNames.contains (``hidden).toString then throwError "proof body entered executable closure"
    let axiomNames ← Solidity.TrustSurface.collectTrustedSurface [``choiceUsed]
    unless axiomNames.contains "Classical.choice" do throwError "root proof axiom omitted"
    let rejected ← try
      let _ ← Solidity.TrustSurface.collectTrustedSurface [`TS1MissingDeclaration]
      pure false
    catch _ => pure true
    unless rejected do throwError "missing declaration accepted"
    let actual ← Solidity.TrustSurface.readMainTrustedSurface
    unless ← isDefEq (toExpr actual) (mkConst ``Solidity.TrustSurface.mainTrustedSurfaceNames) do
      throwError "reflected surface differs from actual traversal"
    logInfo "extraction controls PASS: opaque body, executable body, recursive implementation, proof-body convention, root axioms, missing declaration, constructor closure, exact reflection."
