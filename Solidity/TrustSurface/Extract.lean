import Solidity.Theorems
import Solidity.TrustSurface.Pins

namespace Solidity.TrustSurface

open Lean Meta Elab Term

private def dependencies (c : ConstantInfo) : MetaM (List Lean.Name) := do
  let proofValue ← isProp c.type
  let mut out := c.type.getUsedConstants.toList
  match c with
  | .thmInfo _ => pure ()
  | .defnInfo v => unless proofValue do out := v.value.getUsedConstants.toList ++ out
  | .opaqueInfo v => unless proofValue do out := v.value.getUsedConstants.toList ++ out
  | .inductInfo v => out := v.all ++ v.ctors ++ out
  | .ctorInfo v => out := v.induct :: out
  | .recInfo v =>
    out := v.all ++ out
    for rule in v.rules do out := rule.rhs.getUsedConstants.toList ++ out
  | _ => pure ()
  return out

def collectTrustedSurface (roots : List Lean.Name) : MetaM (List String) := do
  let env ← getEnv
  let mut pending := roots
  for root in roots do pending := (← collectAxioms root).toList ++ pending
  let mut seen : NameSet := {}
  let mut surface : NameSet := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError "missing trust closure declaration {n}"
    if (info matches .axiomInfo _) || (info matches .opaqueInfo _) then
      surface := surface.insert n
    let mut next ← dependencies info
    if let some target := Lean.Compiler.getImplementedBy? env n then
      surface := surface.insert target
      next := target :: next
    pending := next ++ pending
  return (surface.toList.map Lean.Name.toString).mergeSort (· ≤ ·)

def readMainTrustedSurface : MetaM (List String) := do
  let env ← getEnv
  let roots := env.constants.toList.filterMap fun (n, c) =>
    let owner := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    if owner == some `Solidity.Theorems && (c matches .thmInfo _) then some n else none
  let rootNames := (roots.map Lean.Name.toString).mergeSort (· ≤ ·)
  unless ← isDefEq (toExpr rootNames) (mkConst ``pinnedRootNames) do
    throwError "main theorem roots differ from the pinned inventory"
  collectTrustedSurface roots

elab "main_trusted_surface%" : term => do
  return toExpr (← readMainTrustedSurface)

noncomputable def mainTrustedSurfaceNames : List String := main_trusted_surface%

end Solidity.TrustSurface
