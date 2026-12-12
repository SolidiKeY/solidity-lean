import Solidity.Calculus.TacletShapes.Derive

/-!
# The shapes of the Lean rules

`leanShapes` is the shape of every constructor a row of the origin tables
names (`RuleShapes.tacletOrigins`, `callbackOrigins`, `storageOrigins`,
`memoryOrigins`), computed from its type by `ruleShape` when this module is
elaborated: a rule that changes changes its shape here.
-/

namespace Solidity.TacletShapes

/-- The rows that claim a solkey taclet: a rule's constructor and the taclets
it transcribes. -/
def rows : List (Lean.Name × KeyOrigin) :=
  RuleShapes.tacletOrigins ++ RuleShapes.callbackOrigins ++ RuleShapes.storageOrigins ++
    RuleShapes.memoryOrigins

#derive_lean_shapes leanShapes := rows.map Prod.fst

/-- The shape of the Lean rule `r`, a row's constructor. -/
def leanShape? (r : Lean.Name) : Option Shape :=
  (leanShapes.find? (·.1 == r)).map (·.2)

end Solidity.TacletShapes
