import Solidity.Calculus.TacletShapes.Key
import Solidity.Calculus.TacletShapes.Deviations

/-!
# Agreement of a Lean rule with the taclet it claims

`agreesAt r t` compares the shape parsed from the taclet `t`'s `.key` text
(`keyShape`) with the shape computed from the Lean rule `r` (`leanShape?`).
The taclet's shape is first read in the rule notation's conventions
(`Shape.normKey`), then edited by the deviations declared for the pair
(`deviations`); both are read up to the names of their schema variables
(`Shape.canonical`), and an expression sort up to `[primitive]`: an expression
of the typed syntax is a primitive value (`Val`, `Simple`: a reference is a
path, `SPath`, `MPath`) or a target (`SHole`, `VHole`), so solkey's
unqualified `Expression`, `SimpleExpression`, `NonSimpleExpression` read
`[primitive]` on both sides; where one side has a path, they still disagree.
What is left must be the rule's shape: the same modality,
`\find`, goals in order and flags, the same `\varcond` items and the same
schema variables with the same sorts, in any order.

`normKey` is where the two notations differ by design and not per rule:
solkey's `\program Type` schema variables are the anonymous `T` (a Lean rule's
types are indices, not variables), and `\newTypeOf(x, e)` says only that `x`
is new (`["\\new", x]`): that it has `e`'s type is the typing of the Lean
rule's declaration.
-/

namespace Solidity.TacletShapes

/-- The taclet's `\program Type` schema variables. -/
def Shape.typeVars (s : Shape) : List String :=
  (s.schemaVars.filter (·.2 == "\\program Type")).map (·.1)

/-- solkey's expression sorts that do not say what they range over. -/
def expressionSorts : List String :=
  ["\\program Expression", "\\program SimpleExpression", "\\program NonSimpleExpression"]

/-- A taclet's shape in the rule notation's conventions. -/
def Shape.normKey (s : Shape) : Shape :=
  let tys := s.typeVars
  let anon (ts : List String) := ts.map fun t => if tys.contains t then "T" else t
  { s with
    find := anon s.find
    goals := s.goals.map fun g => { g with replacewith := anon g.replacewith, add := anon g.add }
    varconds := s.varconds.filterMap fun v =>
      match v with
      | ["\\newTypeOf", x, _] => if tys.contains x then none else some ["\\new", x]
      | v => some v
    schemaVars := s.schemaVars.filter (·.2 != "\\program Type") }

/-- `,reference` dropped from a sort, structurally (the kernel evaluates it). -/
def dropReference : List Char → List Char
  | ',' :: 'r' :: 'e' :: 'f' :: 'e' :: 'r' :: 'e' :: 'n' :: 'c' :: 'e' :: rest => dropReference rest
  | c :: rest => c :: dropReference rest
  | [] => []

/-- The schema variables of a shape in order of first occurrence in the
`\find`, then the goals. -/
def Shape.occurrence (s : Shape) : List String :=
  let names := s.schemaVars.map (·.1)
  ((s.find ++ s.goals.flatMap fun g => g.replacewith ++ g.add ++ g.progvars).filter
    names.contains).eraseDups

/-- A schema variable is a binder: its name does not matter, its position
does.  Each variable that occurs is renamed `$i`, by first occurrence;
`post` and the others keep their names. -/
def Shape.canonical (s : Shape) : Shape :=
  let order := s.occurrence
  let ren (t : String) : String :=
    match order.idxOf? t with
    | some i => s!"${i}"
    | none => t
  let re (ts : List String) := ts.map ren
  -- a path followed by a selector (`sp.fld`, `sp[ie]`) is a reference by it:
  -- `reference` in its sort says nothing more
  let selected := (s.find.zip (s.find.drop 1)).filterMap fun (a, b) =>
    if b == "." || b == "[" then some a else none
  let implied (x k : String) : String :=
    if selected.contains x then String.mk (dropReference k.toList) else k
  { s with
    find := re s.find
    goals := s.goals.map fun g =>
      { g with replacewith := re g.replacewith, add := re g.add, progvars := re g.progvars }
    varconds := s.varconds.map re
    schemaVars := s.schemaVars.map fun (x, k) =>
      (ren x, implied x (if expressionSorts.contains k then k ++ "[primitive]" else k)) }

/-- The same elements, in any order. -/
def sameElems {α : Type} [BEq α] (a b : List α) : Bool :=
  a.length == b.length && a.all b.contains && b.all a.contains

/-- Equality of shapes up to the order of `\varcond` items and schema variables. -/
def Shape.agrees (a b : Shape) : Bool :=
  a.modality == b.modality && a.find == b.find && a.goals == b.goals && a.flags == b.flags &&
    sameElems a.varconds b.varconds && sameElems a.schemaVars b.schemaVars

/-- The taclet `t`'s shape as the rule `r` is declared to read it. -/
def declaredShape (r : Lean.Name) (t : KeyTaclet) : Shape :=
  ((deviations.filter fun d => d.rule == r && d.taclets.contains t).foldl
    (fun s d => d.edits.foldl (fun s e => e.apply s) s) (keyShape t).normKey).canonical

/-- **The Lean rule `r` has the shape of the taclet `t`**, up to the declared
deviations. -/
def agreesAt (r : Lean.Name) (t : KeyTaclet) : Bool :=
  match leanShape? r with
  | some l => (declaredShape r t).agrees l.canonical
  | none => false

/-- How the rule `r` differs from the taclet `t` after the declared deviations:
one line per component, empty when they agree. -/
def disagreement (r : Lean.Name) (t : KeyTaclet) : List String :=
  match leanShape? r with
  | none => ["no shape"]
  | some l =>
    let l := l.canonical
    let k := declaredShape r t
    let only {α : Type} [BEq α] (a b : List α) := a.filter (!b.contains ·)
    let part (name : String) (differs : Bool) (key lean : String) : List String :=
      if differs then [s!"{name}: key {key} | lean {lean}"] else []
    part "modality" (k.modality != l.modality) k.modality l.modality ++
    part "find" (k.find != l.find) (" ".intercalate k.find) (" ".intercalate l.find) ++
    part "goals" (k.goals != l.goals)
      (" ;; ".intercalate (k.goals.map fun g =>
        s!"{g.label}: {" ".intercalate g.replacewith} \\add {" ".intercalate g.add} \\addprogvars {g.progvars}"))
      (" ;; ".intercalate (l.goals.map fun g =>
        s!"{g.label}: {" ".intercalate g.replacewith} \\add {" ".intercalate g.add} \\addprogvars {g.progvars}")) ++
    part "varconds" (!sameElems k.varconds l.varconds)
      (toString (only k.varconds l.varconds)) (toString (only l.varconds k.varconds)) ++
    part "schemaVars" (!sameElems k.schemaVars l.schemaVars)
      (toString (only k.schemaVars l.schemaVars)) (toString (only l.schemaVars k.schemaVars)) ++
    part "flags" (k.flags != l.flags) (toString k.flags) (toString l.flags)

/-- A declared deviation is needed: each edit changes the taclet's shape, and
its pair is a row's. -/
def Deviation.needed (d : Deviation) : Bool :=
  d.taclets.all fun t =>
    (rows.any fun r => r.1 == d.rule && r.2.taclets.contains t) &&
    (d.edits.foldl (fun (acc : Shape × Bool) e =>
      let s' := e.apply acc.1
      (s', acc.2 && s' != acc.1)) ((keyShape t).normKey, true)).2

/-- Every pair of a rule and a taclet it claims whose shapes disagree, with
how: the report of what `Solidity.Goals.tacletShapesAgree` still lacks. -/
def disagreements : List (Lean.Name × KeyTaclet × List String) :=
  rows.flatMap fun (r, o) => o.taclets.filterMap fun t =>
    if agreesAt r t then none else some (r, t, disagreement r t)

end Solidity.TacletShapes
