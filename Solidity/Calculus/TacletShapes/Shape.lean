import Solidity.Calculus.KeyTaclets

/-!
# The shape of a taclet

What "Lean rule `r` is solkey's taclet `t`" compares: the `\find`, each goal's
`\replacewith` and `\add`, the `\varcond` items and the schema variables with
their sorts, as token lists in solkey's spelling.  `Key.lean` (generated) holds
the shape parsed from each taclet's `.key` text; `Derive.lean` computes the
shape of a Lean rule from its `dl{ … }` line; `Deviation.lean` is the declared
list of differences, and `Solidity.Goals.tacletShapesAgree` the statement.

A program modality is written `⟨[ P ]⟩`, the `\find`'s operator kept apart
(`Shape.modality`); a program schema variable is its bare name.
-/

namespace Solidity.TacletShapes

/-- One goal of a taclet: its branch label (`""` when it has none), its
`\replacewith`, its `\add` and its `\addprogvars`. -/
structure Goal where
  label : String := ""
  replacewith : List String := []
  add : List String := []
  progvars : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- A taclet's shape.  `modality` is the `\find`'s modal operator (`#mod`,
`#box`, `#diamond`, `#allmodal`); `schemaVars` pairs a name with its sort as
solkey declares it (`\program Path[storage,simple]`); `flags` are the bare
keywords (`\sameUpdateLevel`); a `\varcond` item `\newTypeOf(pv, e)` is
`["\\newTypeOf", "pv", "e"]`. -/
structure Shape where
  modality : String
  find : List String
  varconds : List (List String) := []
  goals : List Goal
  schemaVars : List (String × String) := []
  flags : List String := []
  deriving DecidableEq, Repr, Inhabited

end Solidity.TacletShapes
