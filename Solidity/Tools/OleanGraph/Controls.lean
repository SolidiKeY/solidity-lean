import Solidity.Tools.OleanGraph.Export

/-! What the exporter reads off an expression: projections, quoted names, triggers and tokens. -/

namespace Solidity.OleanGraph.Controls

open Lean

structure Box where
  item : Nat

def quoted : Name := ``Box.item
def viaProjection : Box → Nat | ⟨n⟩ => n
theorem rewrites (b : Box) : b.item + 0 = b.item := rfl
instance boxInhabited : Inhabited Box := ⟨⟨0⟩⟩
syntax "box_control " (" from " term)? term : term

unsafe def value (n : Name) : MetaM Expr := do
  let some v := (← getConstInfo n).value? | throwError "no value: {n}"
  return v

unsafe def check : MetaM Unit := do
  let expect (what : String) (ok : Bool) := unless ok do throwError "olean graph control failed: {what}"
  expect "quoted name" (nameLit? (← value ``quoted) == some ``Box.item)
  expect "quoted name is a use" ((usesOf (← getConstInfo ``quoted)).contains ``Box.item)
  let proj := Expr.lam `b (.const ``Nat []) (.proj ``Box 0 (.bvar 0)) .default
  expect "projection uses its structure" (((visit proj).run {}).2.names.contains ``Box)
  expect "a definition uses its type" ((usesOf (← getConstInfo ``viaProjection)).contains ``Box)
  expect "an equation fires on its left side" ((triggerOf (← getConstInfo ``rewrites).type).contains ``Box.item)
  expect "an instance fires on its class and type"
    ([``Inhabited, ``Box].all (triggerOf (← getConstInfo ``boxInhabited).type).contains)
  expect "optional tokens are not mandatory" (atoms (← value `Solidity.OleanGraph.Controls.termBox_controlFrom__) == #["box_control"])
  expect "an unknown extension is not guessed" (registrations {} `unknownExt #[] |>.isNone)
  expect "usage error" ((← run []) == 2)

#guard_msgs (drop info) in
#eval check

end Solidity.OleanGraph.Controls
