import Solidity.Calculus.KeyTaclets

/-!
# The shape of a taclet

What "Lean rule `r` is solkey's taclet `t`" compares, as token lists in solkey's
spelling: the `\find` (its modal operator apart, a program modality written
`⟨[ P ]⟩`), each goal, the `\varcond` items, the schema variables with their
sorts and the flags.  `Key.lean` (generated) holds the shapes parsed from the
`.key` text, `Derive.lean` computes a Lean rule's, `Agree.lean` compares them.
-/

namespace Solidity.TacletShapes

/-- A goal: its label (`""` if none), `\replacewith`, `\add` and `\addprogvars`. -/
structure Goal where
  label : String := ""
  replacewith : List String := []
  add : List String := []
  progvars : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- A taclet's shape; `\newTypeOf(pv, e)` is the item `["\\newTypeOf", "pv", "e"]`,
a schema variable `(name, "\\program Path[storage,simple]")`. -/
structure Shape where
  modality : String
  find : List String
  varconds : List (List String) := []
  goals : List Goal
  schemaVars : List (String × String) := []
  flags : List String := []
  deriving DecidableEq, Repr, Inhabited

end Solidity.TacletShapes
