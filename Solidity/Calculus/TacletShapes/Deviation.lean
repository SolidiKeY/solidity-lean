import Solidity.Calculus.TacletShapes.Lean

/-!
# Declared deviations: the vocabulary

A deviation is a list of edits to a taclet's shape, for one Lean rule and the
taclets it lists, with the reason the rule differs.  The edits are applied to
the taclet's shape before it is compared with the rule's
(`Calculus/TacletShapes/Agree.lean`), so a deviation says exactly what
differs and nothing more is excused.  The list itself is
`Calculus/TacletShapes/Deviations.lean`.
-/

namespace Solidity.TacletShapes

/-- One edit to a taclet's shape. -/
inductive Edit where
  /-- The token `a` (a schema variable, an operator) is written `b`, everywhere. -/
  | rename (a b : String)
  /-- The `\find` is this one. -/
  | find (tokens : List String)
  /-- The goals are these. -/
  | goals (goals : List Goal)
  /-- The schema variable `x` has the sort `sort`. -/
  | sort (x sort : String)
  /-- The schema variable `x` of sort `sort` is added. -/
  | addVar (x sort : String)
  /-- The schema variable `x` is dropped. -/
  | dropVar (x : String)
  /-- The `\varcond` item is added. -/
  | addVarcond (item : List String)
  /-- The `\varcond` item is dropped. -/
  | dropVarcond (item : List String)
  /-- The `\find`'s modal operator is `m`. -/
  | modality (m : String)
  /-- The flag is dropped. -/
  | dropFlag (flag : String)
  /-- The goals `"inBounds": 0 <= i & i < len -> p` and `"outOfBounds": … -> ⟨[ revert(); ]⟩`
  are the one goal `p`: the Lean path checks its own bounds and reverts. -/
  | boundsCheck
  deriving DecidableEq, Repr

/-- The tokens after the first `->` outside parentheses. -/
def afterImplication : Nat → List String → List String
  | _, [] => []
  | 0, "->" :: rest => rest
  | d, "(" :: rest => afterImplication (d + 1) rest
  | d, ")" :: rest => afterImplication (d - 1) rest
  | d, _ :: rest => afterImplication d rest

/-- The edit applied. -/
def Edit.apply (e : Edit) (s : Shape) : Shape :=
  match e with
  | .rename a b =>
    let re (ts : List String) := ts.map fun t => if t == a then b else t
    { s with
      find := re s.find
      goals := s.goals.map fun g =>
        { g with replacewith := re g.replacewith, add := re g.add, progvars := re g.progvars }
      varconds := s.varconds.map re
      schemaVars := s.schemaVars.map fun (x, k) => (if x == a then b else x, k) }
  | .find tokens => { s with find := tokens }
  | .goals gs => { s with goals := gs }
  | .sort x k => { s with schemaVars := s.schemaVars.map fun (y, old) =>
      (y, if y == x then k else old) }
  | .addVar x k => { s with schemaVars := s.schemaVars ++ [(x, k)] }
  | .dropVar x => { s with schemaVars := s.schemaVars.filter (·.1 != x) }
  | .addVarcond item => { s with varconds := s.varconds ++ [item] }
  | .dropVarcond item => { s with varconds := s.varconds.filter (· != item) }
  | .modality m => { s with modality := m }
  | .dropFlag flag => { s with flags := s.flags.filter (· != flag) }
  | .boundsCheck =>
    match s.goals with
    | [g, o] =>
      if g.label == "inBounds" && o.label == "outOfBounds" then
        { s with
          goals := [{ g with label := "", replacewith := afterImplication 0 g.replacewith }] }
      else s
    | _ => s

/-- A declared difference between the Lean rule `rule` and each of `taclets`. -/
structure Deviation where
  rule : Lean.Name
  taclets : List KeyTaclet
  edits : List Edit
  reason : String

end Solidity.TacletShapes
