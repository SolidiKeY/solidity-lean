import Solidity.Calculus.TacletShapes.Derive

/-!
# The shapes of the Lean rules

At elaboration, `ruleShape` computes `leanShapes` from the constructor types
named by `RuleShapes.tacletOrigins`, `callbackOrigins`, `storageOrigins` and
`memoryOrigins`; rule changes therefore change these shapes.
-/

namespace Solidity.TacletShapes

/-- Rule constructors paired with the solkey taclets they transcribe. -/
def rows : List (Lean.Name × KeyOrigin) :=
  RuleShapes.tacletOrigins ++ RuleShapes.callbackOrigins ++ RuleShapes.storageOrigins ++
    RuleShapes.memoryOrigins

#derive_lean_shapes leanShapes := rows.map Prod.fst

/-- The shape of the Lean rule `r`, a row's constructor. -/
def leanShape? (r : Lean.Name) : Option Shape :=
  (leanShapes.find? (·.1 == r)).map (·.2)

end Solidity.TacletShapes
