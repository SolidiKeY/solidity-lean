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
  /-- solkey's bounds split, `"inBounds": 0 <= i & i < len -> p` and
  `"outOfBounds": !(…) -> ⟨[ revert(); ]⟩` (or the guard in `\add`), is the one
  goal `p`: the Lean path checks its own bounds and reverts (`boundsGoal?`).
  Goals of any other form are left as they are. -/
  | boundsCheck
  deriving DecidableEq, Repr

/-- The tokens before and after the first `->` outside parentheses (`none`
without one). -/
def splitImplication : Nat → List String → Option (List String × List String)
  | _, [] => none
  | 0, "->" :: rest => some ([], rest)
  | d, t :: rest =>
    let d' := if t == "(" then d + 1 else if t == ")" then d - 1 else d
    (splitImplication d' rest).map fun (a, b) => (t :: a, b)

/-- A revert, solkey's `outOfBounds` premise. -/
def revertPremise : List String := ["⟨[", "revert", "(", ")", ";", "]⟩"]

/-- A bounds guard `0 <= i & i < …`. -/
def isBoundsGuard : List String → Bool
  | "0" :: "<=" :: i :: "&" :: j :: "<" :: _ :: _ => i == j
  | _ => false

/-- solkey's bounds split, `inBounds` and `outOfBounds`, as the one goal of
the in-bounds premise, or `none` where the goals are not exactly that split:
a guard `0 <= i & i < len`, in the `\replacewith` (`g -> p`, storage) or in
the `\add` (`g ==>`, memory), and the negated guard leading to a revert. -/
def boundsGoal? : List Goal → Option Goal
  | [g, o] =>
    if g.label != "inBounds" || o.label != "outOfBounds" then none else
    match splitImplication 0 g.replacewith with
    | some (guard, p) =>
      if isBoundsGuard guard && g.add.isEmpty && o.add.isEmpty &&
          o.replacewith == ["!", "("] ++ guard ++ [")", "->"] ++ revertPremise then
        some { label := "", replacewith := p, progvars := g.progvars }
      else none
    | none =>
      let guard := g.add.dropLast
      if isBoundsGuard guard && g.add.getLast? == some "==>" &&
          o.replacewith == revertPremise && o.add == "==>" :: guard then
        some { label := "", replacewith := g.replacewith, progvars := g.progvars }
      else none
  | _ => none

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
    match boundsGoal? s.goals with
    | some g => { s with goals := [g] }
    | none => s

/-- A declared difference between the Lean rule `rule` and each of `taclets`. -/
structure Deviation where
  rule : Lean.Name
  taclets : List KeyTaclet
  edits : List Edit
  reason : String

end Solidity.TacletShapes
