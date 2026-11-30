import Solidity.Goals.TrustedSurfaceClosed

namespace Solidity.TrustSurface

open Lean Meta Elab Tactic

private def expandPin (xs : Expr) : MetaM Expr := do
  if let .const n _ := xs then
    if [``Solidity.TrustSurface.pinnedAllowedNamesV2,
        ``Solidity.TrustSurface.pinnedAllowedNames,
        ``Solidity.TrustSurface.pinnedDeclarationNames,
        ``Solidity.TrustSurface.pinnedImplementationTargetNames,
        ``Solidity.TrustSurface.pinnedAxiomNames,
        ``Solidity.TrustSurface.pinnedTraversalNames].contains n then
      let .defnInfo v ← getConstInfo n | throwError "missing pin definition"
      return v.value
  return xs
private def leafContains (xs : Expr) (name : String) : Bool := Id.run do
  let mut rest := xs
  while rest.isAppOf ``List.cons do
    let args := rest.getAppArgs
    if args[1]! == mkStrLit name then return true
    rest := args[2]!
  return false
private def memberProof : Nat → Expr → String → MetaM (Option Expr)
  | 0, _, _ => throwError "pin certificate structural fuel exhausted"
  | fuel + 1, xs, name => do
    let expanded ← expandPin xs
    if expanded != xs then return ← memberProof fuel expanded name
    if xs.isAppOf ``List.append || xs.isAppOf ``HAppend.hAppend then
      let args := xs.getAppArgs
      let left := args[args.size - 2]!
      let right := args[args.size - 1]!
      if let some hp ← memberProof fuel right name then
        return some (← mkAppM ``List.mem_append_right #[left, hp])
      if let some hp ← memberProof fuel left name then
        return some (← mkAppM ``List.mem_append_left #[right, hp])
      return none
    if leafContains xs name then
      let ty ← mkAppM ``Membership.mem #[xs, mkStrLit name]
      return some (← mkDecideProof ty)
    return none
private def subsetProof : Nat → Expr → Expr → MetaM Expr
  | 0, _, _ => throwError "surface certificate structural fuel exhausted"
  | fuel + 1, xs, allowed => do
    if xs.isAppOf ``List.nil then return ← mkAppM ``List.nil_subset #[allowed]
    unless xs.isAppOf ``List.cons do throwError "surface must be a literal list"
    let args := xs.getAppArgs
    let .lit (.strVal name) := args[1]! | throwError "surface identity is not a string literal"
    let some hp ← memberProof 32 allowed name | throwError "unallowed surface identity {name}"
    let tail ← subsetProof fuel args[2]! allowed
    let both ← mkAppM ``And.intro #[hp, tail]
    let iff := mkAppN (mkConst ``List.cons_subset [.zero])
      #[mkConst ``String, args[1]!, args[2]!, allowed]
    mkAppM ``Iff.mpr #[iff, both]
elab "certify_trusted_surface" : tactic => do
  let .defnInfo xs ← getConstInfo ``Solidity.TrustSurface.mainTrustedSurfaceNames
    | throwError "missing reflected surface"
  let proof ← subsetProof 128 xs.value (mkConst ``Solidity.TrustSurface.pinnedAllowedNamesV2)
  (← getMainGoal).assign proof
  replaceMainGoal []

end Solidity.TrustSurface

namespace Solidity.Main

theorem trusted_surface_closed : Solidity.Goals.trustedSurfaceClosedV2 := by
  certify_trusted_surface

end Solidity.Main
