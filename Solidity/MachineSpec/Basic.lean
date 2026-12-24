import Solidity.Syntax.Raw

/-!
# State-machine clauses, as data

A machine names an enum-typed state variable, facts of its states and the
transitions of its external functions. `Machine.translate` checks the data
against a contract and adds the clauses it stands for, as existing `SpecExpr`s:

```
always                       invariant VAR \in(all states)
in S1, S2: P                 invariant VAR \in(S1, S2) -> P
S1, S2 -> T   (of f)         ensures (\old(VAR) \in(S1, S2) && VAR == T) || …
no line       (f external)   ensures VAR == \old(VAR)
constructor                  ensures VAR \in(initial states)
```

A contract reads an enum variable as a `uint` and keeps no visibility, so the
enum's name and the external functions are inputs, read off the source declaration.
-/

namespace Solidity.MachineSpec

open Semantics

/-- `in S1, S2: P`: the fact `P` holds in each of the states. -/
structure Fact where
  states : List Name
  holds : SpecExpr
  deriving Repr, Inhabited

/-- `S1, S2 -> T`: a transition from any of the sources to the target. -/
structure Line where
  sources : List Name
  target : Name
  deriving Repr, DecidableEq, Inhabited

/-- The clauses of one machine. -/
structure Machine where
  var : Name
  /-- The enum `var` is declared at in the source. -/
  enum : Name
  /-- The public and external functions of the contract. -/
  external : List Name
  /-- The states the constructor may leave the contract in. -/
  initial : List Name
  facts : List Fact := []
  /-- The transition lines, each with its function, in source order. -/
  lines : List (Name × Line) := []
  deriving Repr, Inhabited

namespace Machine

variable (m : Machine) (C : Contract)

/-- The transition lines of `f`. -/
def linesOf (f : Name) : List Line := (m.lines.filter (·.1 == f)).map (·.2)

/-- The states of the machine: its enum's members. -/
def states : List Name := (lookupBy m.enum C.enums).getD []

/-- A state no transition leaves. -/
def final (S : Name) : Bool := !m.lines.any (·.2.sources.contains S)

/-! ## The clauses -/

/-- `VAR`. -/
def here : SpecExpr := .name m.var

/-- `E.S`. -/
def state (S : Name) : SpecExpr := .field (.name m.enum) S

/-- `e \in(S1, S2)`. -/
def isIn (e : SpecExpr) (Ss : List Name) : SpecExpr := .member .uint e (Ss.map m.state)

/-- `VAR \in(all states)`: Solidity stores no other value in an enum, but a
contract reads the variable as a `uint`, so the obligations have to say it. -/
def rangeClause : SpecExpr := m.isIn m.here (m.states C)

/-- `VAR \in(S1, S2) -> P`. -/
def factClause (a : Fact) : SpecExpr := .imp (m.isIn m.here a.states) a.holds

/-- `\old(VAR) \in(S1, S2) && VAR == T`. -/
def lineClause (l : Line) : SpecExpr :=
  .binop .and (m.isIn (.old m.here) l.sources) (.binop .eqB m.here (m.state l.target))

/-- The disjunction of `f`'s lines; `VAR == \old(VAR)` without one. -/
def callClause (f : Name) : SpecExpr :=
  match m.linesOf f with
  | [] => .binop .eqB m.here (.old m.here)
  | l :: ls => ls.foldl (fun e l => .binop .or e (m.lineClause l)) (m.lineClause l)

/-- `VAR \in(initial states)`. -/
def initialClause : SpecExpr := m.isIn m.here m.initial

/-- `d` with one more `ensures`. -/
def ensure (e : SpecExpr) (d : FunDecl) : FunDecl :=
  { d with spec := { d.spec with ensures := d.spec.ensures ++ [e] } }

/-- The contract with the machine's clauses. An implicit constructor is written
out as `constructor() {}`, since only a declared one has an obligation. -/
def annotate : Contract :=
  { C with
    inv := C.inv ++ m.rangeClause C :: m.facts.map m.factClause
    funs := C.funs.map fun (f, d) =>
      (f, if m.external.contains f then ensure (m.callClause f) d else d)
    ctor := some (ensure m.initialClause (C.ctor.getD { params := [], body := [] })) }

/-! ## The checks -/

/-- Every state the clauses name, with where they name it. -/
def mentions : List (String × Name) :=
  m.initial.map ("the constructor", ·) ++
    m.facts.flatMap (fun a => a.states.map ("a state fact", ·)) ++
    m.lines.flatMap fun (f, l) => (l.sources ++ [l.target]).map (s!"a transition of {f}", ·)

/-- `VAR` is a persistent state variable of an enum type, and the named enum is
declared. The contract marks an enum variable by the width row `VAR#enum`;
which enum it is, only the source says. -/
abbrev EnumVar : Prop :=
  C.rootType m.var = some (.prim .uint) ∧ (lookupBy (m.var ++ "#enum") C.widths).isSome ∧
    (lookupBy m.enum C.enums).isSome ∧ m.var ∉ C.transientRoots

/-- The source declares `f` public or external, and the contract has it. -/
abbrev Callable (f : Name) : Prop :=
  f ∈ m.external ∧ (lookupBy f C.funs).isSome ∧ f ≠ "constructor"

/-- The constructor or a transition with a source ends in `S`. -/
abbrev Reached (S : Name) : Prop :=
  S ∈ m.initial ∨ ∃ l ∈ m.lines, l.2.target = S ∧ l.2.sources ≠ []

/-- No parameter or return hides `VAR` in a clause of `d`, no parameter the enum. -/
abbrev Visible (d : FunDecl) : Prop :=
  (∀ x ∈ d.params ++ d.rets, x.1 ≠ m.var) ∧ ∀ x ∈ d.params, x.1 ≠ m.enum

/-- In a clause `E.S` is no state variable's member and no environment value. -/
abbrev Free : Prop := C.rootType m.enum = none ∧ m.enum ∉ ["msg", "block", "this"]

/-- The functions that get a clause, with their names. -/
def annotated : List (Name × FunDecl) :=
  C.funs.filter (m.external.contains ·.1) ++ C.ctor.toList.map ("constructor", ·)

/-- The clauses the front end accepts. -/
structure Accepted : Prop where
  enumVar : m.EnumVar C
  known : ∀ p ∈ m.mentions, p.2 ∈ m.states C
  callable : ∀ l ∈ m.lines, m.Callable C l.1
  reached : ∀ S ∈ m.states C, m.Reached S
  declared : ∀ f ∈ m.external, m.Callable C f
  visible : ∀ p ∈ m.annotated C, m.Visible p.2
  free : m.Free C

/-- What is wrong with the clauses, for the reader; nothing when they are accepted. -/
def errors : List String :=
  (if m.EnumVar C then [] else
    [s!"machine {m.var}: {m.var} is not a state variable of the enum {m.enum}"]) ++
  (m.mentions.filter (·.2 ∉ m.states C)).map (fun (w, S) =>
    s!"unknown state {S} in {w}: the states of {m.enum} are {", ".intercalate (m.states C)}") ++
  (m.lines.filter (¬m.Callable C ·.1)).map (fun (f, l) =>
    s!"transition {", ".intercalate l.sources} -> {l.target} of {f}: {f} is not a public or external function") ++
  ((m.states C).filter (¬m.Reached ·)).map (fun S =>
    s!"state {S} is never reached: no transition or constructor ends in it") ++
  (m.external.filter (¬m.Callable C ·)).map (fun f =>
    s!"{f} is listed as external, but the contract declares no such function") ++
  ((m.annotated C).filter (¬m.Visible ·.2)).map (fun (f, _) =>
    s!"{f}: a parameter or return named {m.var} or {m.enum} hides the machine's") ++
  if m.Free C then [] else [s!"the enum name {m.enum} already names something else in a clause"]

/-- The contract with the machine's clauses, or the first error. -/
def translate : Except String Contract :=
  match m.errors C with
  | [] => .ok (m.annotate C)
  | e :: _ => .error e

end Machine

end Solidity.MachineSpec
