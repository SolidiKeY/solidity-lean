import Solidity.Tools.Goal
import Solidity.Tools.RefuteFirst.Gen

/-!
# Refute-first: the tester of a goal, read off its statement

```
#refute_first Solidity.Goals.docLintClean
#refute_first Solidity.Goals.elabKernelTotal (cases := 500) (seed := 7)
```

The command splits the statement into its conjuncts, builds a `Tester` for each
(`buildTester`), runs it, and logs one report per goal: a **verdict**, its **evidence**,
the counterexample, and the **gaps**, the parts it could not test.

| verdict | meaning |
|---|---|
| `statement-false` | an instance is false: fix the statement before a lane starts |
| `false-until-data` | false on the committed data its step is to change (`DataGoal`) |
| `no-counterexample` | the whole statement was tested, no gaps, and nothing failed |
| `partly-tested` | nothing failed, but `gaps` names parts not tested, or compared only as printed |
| `untested` | nothing could be tested; the statement may still be false |

| evidence | meaning |
|---|---|
| `certified` | a hook's search found an instance, and the kernel accepted its refutation |
| `evaluated` | the statement's own instance, decided by compiled code (`Res.refuted`) |
| `modelled` | an executable model of the statement (`ModelProbe`) |

A tester is found in this order: a `Probe` instance; the two sides of `∧`, `∨`; the
statement's `Decidable` instance; `∀` with a generator (`Arb`), alone or with its premise;
a decidable premise; an equation of printable values, or of functions at a drawn argument;
the statement one definition unfolded. `∃` is not tested: no finite search refutes it. An
equation compared by what its sides print always leaves a gap, as different values can print
the same.
-/

namespace Solidity.Tools.RefuteFirst

open Lean Meta Elab

/-- A goal about committed data that its own step is to change: false today is expected. -/
class DataGoal (p : Prop) where
  /-- What must be committed first. -/
  data : String
  /-- Whether it is still missing. Once it is there, a counterexample is `statement-false`. -/
  missing : Bool := true

/-- A proposition a hook tests as one, so it is not split into its conjuncts. -/
class Whole (p : Prop) : Prop

/-- How hard to look. -/
structure Budget where
  seed : Nat := 1
  cases : Nat := 300
  size : Nat := 6
  /-- Only this conjunct, counted from 0. -/
  part : Option Nat := none
  deriving Inhabited

/-- What testing one conjunct showed. -/
structure Part where
  statement : String
  evidence : String := "evaluated"
  tally : Tally := {}
  gaps : Array String := #[]
  deriving Inhabited

/-- A search a statement needs that is not a tester: it reads the conjunct's expression, and
answers `none` for the conjuncts it does not know. -/
abbrev Hook := Expr → Budget → MetaM (Option Part)

/-- The declarations tagged `@[refute_hook]`, each a `Hook`. -/
initialize hookExt : SimplePersistentEnvExtension Lean.Name (Array Lean.Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

initialize registerBuiltinAttribute {
  name := `refute_hook
  descr := "a refute-first search for the conjuncts of one shape"
  applicationTime := .afterCompilation
  add := fun decl _ kind => do
    unless kind == .global do throwError "refute_hook: global attribute only"
    unless (← getConstInfo decl).type.isConstOf ``Hook do
      throwError "refute_hook: {decl} must have type {``Hook}"
    modifyEnv (hookExt.addEntry · decl)
}

/-- A proposition on one short line. -/
def short (e : Expr) (width : Nat := 160) : MetaM String := do
  let s := (← withOptions (·.setBool `pp.proofs false) (ppExpr e)).pretty 1000
  let s := " ".intercalate (s.split Char.isWhitespace |>.filter (· ≠ ""))
  return if s.length ≤ width then s else s.take width ++ " …"

/-- The value of the closed expression `e : ty`, by its compiled code. `α` must be what `ty`
denotes. Every evaluation of the tester goes through here.

**Tester-only, never used in a proof**: a wrong evaluation can give a wrong report, not a wrong
theorem. The trust inventory records this site and the one in `testPart`. -/
def evalAs (α : Type) (ty e : Expr) : MetaM α := unsafe evalExpr α ty e

/-- The value of a closed list of strings. -/
def evalStrings (e : Expr) : MetaM (List String) := do
  evalAs (List String) (← mkAppM ``List #[mkConst ``String]) e

/-- An instance of the class `c` at `args`, if there is one. -/
def instance? (c : Lean.Name) (args : Array Expr) : MetaM (Option Expr) := do
  try synthInstance? (← mkAppM c args) catch _ => return none

/-- A tester with the parts of the statement it leaves out. -/
abbrev Built := Option Expr × Array String

/-- Unfold the head of a proposition: its definition, a `let`, a projection. -/
def unfoldHead? (e : Expr) : MetaM (Option Expr) := do
  let e' ← whnfCore e
  if e' != e then return some e'
  if let some e' ← unfoldDefinition? e then return some e'.headBeta
  return none

/-- A conjunction: the sides that have a tester. -/
def andBuilt (p q : Expr) (s t : Built) : Built :=
  let e := mkApp2 (mkConst ``And) p q
  let side (r proj x : Expr) := mkApp4 (mkConst ``Tester.mono) r e (mkApp2 proj p q) x
  let tester := match s.1, t.1 with
    | some s, some t => some (mkApp4 (mkConst ``Tester.and) p q s t)
    | some s, none => some (side p (mkConst ``And.left) s)
    | none, some t => some (side q (mkConst ``And.right) t)
    | none, none => none
  (tester, s.2 ++ t.2)

/-- A disjunction: both sides or none. -/
def orBuilt (p q : Expr) (s t : Built) : Built :=
  let tester := do return mkApp4 (mkConst ``Tester.or) p q (← s.1) (← t.1)
  (tester, s.2 ++ t.2)

mutual

/-- **The tester of `e`**: an expression of type `Tester e`, or none, and the gaps. -/
partial def buildTester (e : Expr) (fuel : Nat := 64) : MetaM Built := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let gap (why : String) : MetaM Built := return (none, #[s!"{why}: {← short e}"])
  let .succ fuel := fuel | return ← gap "statement too deep"
  if let some i ← instance? ``Probe #[e] then
    -- an instance under a binder cannot be evaluated here: its gaps go unnamed
    let gaps ← evalStrings (mkApp2 (mkConst ``Probe.gaps) e i) <|> pure ["the gaps of a probe under a binder"]
    return (some (mkApp2 (mkConst ``Probe.test) e i), gaps.toArray)
  if let (``And, #[p, q]) := e.getAppFnArgs then
    return andBuilt p q (← buildTester p fuel) (← buildTester q fuel)
  if let (``Or, #[p, q]) := e.getAppFnArgs then
    return orBuilt p q (← buildTester p fuel) (← buildTester q fuel)
  if let some i ← instance? ``Decidable #[e] then
    if let .forallE _ d _ _ := e then
      -- an implication is split even when it is decidable, so that a false premise is discarded
      if ← isProp d then
        if let (some t, gs) ← buildAll e fuel then return (some t, gs)
      if let (some t, _) ← buildAll e fuel then
        return (some (mkApp3 (mkConst ``Tester.leafAll) e i t), #[])
    return (some (mkApp2 (mkConst ``Tester.leaf) e i), #[])
  if e.isForall then return ← buildAll e fuel
  if e.isAppOf ``Exists then return ← gap "existential"
  if let (``Eq, #[α, a, b]) := e.getAppFnArgs then
    if let some i ← instance? ``Obs #[α] then
      return (some (← mkAppOptM ``Tester.eqObs #[α, i, a, b]),
        #[s!"equal prints do not show equality: {← short e}"])
    let .forallE n d β _ ← whnf α | return ← gap "values not printable"
    let some i ← instance? ``Arb #[d] | return ← gap s!"no generator for the argument `{← short d 60}`"
    return ← withLocalDeclD n d fun x => do
      let eq ← mkAppOptM ``Eq #[β.instantiate1 x, (mkApp a x).headBeta, (mkApp b x).headBeta]
      let (t, gs) ← buildTester eq fuel
      let some t := t | return (none, gs)
      return (some (← mkAppOptM ``Tester.eqFun
        #[d, i, ← mkLambdaFVars #[x] (β.instantiate1 x), a, b, ← mkLambdaFVars #[x] t]), gs)
  let some e' ← unfoldHead? e | return ← gap "no decision procedure"
  let (t, gs) ← buildTester e' fuel
  -- a tester of the unfolding is one of `e`, by definition
  let t := t.map (mkApp4 (mkConst ``Tester.mono) e' e (.lam `h e (.bvar 0) .default) ·)
  return (t, gs)

/-- The tester of a universal or an implication. -/
partial def buildAll (e : Expr) (fuel : Nat) : MetaM Built := do
  let gap (why : String) : MetaM Built := return (none, #[s!"{why}: {← short e}"])
  if let .forallE n d b bi := e then
    if ← isProp d then
      let some i ← instance? ``Decidable #[d] | return ← gap s!"premise `{n}` is not decidable"
      return ← withLocalDecl n bi d fun h => do
        let (t, gs) ← buildTester (b.instantiate1 h) fuel
        let some t := t | return (none, gs)
        return (some (← mkAppOptM ``Tester.imp
          #[d, i, ← mkLambdaFVars #[h] (b.instantiate1 h), ← mkLambdaFVars #[h] t]), gs)
    -- a premise no procedure decides, but a generator satisfies
    let constrained ← withLocalDecl n bi d fun x => do
      let .forallE m P body _ := b.instantiate1 x | return none
      unless ← isProp P do return none
      if (← instance? ``Decidable #[P]).isSome then return none
      let Pf ← mkLambdaFVars #[x] P
      let some i ← instance? ``Arb #[← mkAppM ``Subtype #[Pf]] | return none
      withLocalDeclD m P fun h => do
        let (t, gs) ← buildTester (body.instantiate1 h) fuel
        let some t := t | return some ((none, gs) : Built)
        return some (some (← mkAppOptM ``Tester.allSub
          #[d, Pf, i, ← mkLambdaFVars #[x, h] (body.instantiate1 h), ← mkLambdaFVars #[x, h] t]), gs)
    if let some r := constrained then return r
    let some i ← instance? ``Arb #[d] | return ← gap s!"no generator for `{n} : {← short d 60}`"
    return ← withLocalDecl n bi d fun x => do
      let (t, gs) ← buildTester (b.instantiate1 x) fuel
      let some t := t | return (none, gs)
      return (some (← mkAppOptM ``Tester.all
        #[d, i, ← mkLambdaFVars #[x] (b.instantiate1 x), ← mkLambdaFVars #[x] t]), gs)
  gap "not a universal"

end

/-- Evaluate a closed `f : (seed cases size : Nat) → Tally`. -/
def runTally (f : Expr) (b : Budget) : MetaM Tally := do
  let nat := mkConst ``Nat
  let ty ← mkArrow nat (← mkArrow nat (← mkArrow nat (mkConst ``Tally)))
  return (← evalAs (Nat → Nat → Nat → Tally) ty f) b.seed b.cases b.size

/-- What the tagged searches, a model and the tester of one conjunct show. -/
def testPart (e : Expr) (b : Budget) : MetaM (Array Part) := do
  for h in hookExt.getState (← getEnv) do
    -- tester-only, never used in a proof: it runs a search and returns its report
    if let some p ← (← unsafe evalConst Hook h) e b then return #[p]
  let mut out := #[]
  if let some i ← instance? ``ModelProbe #[e] then
    let run := mkApp2 (mkConst ``ModelProbe.run) e i
    let gaps ← evalStrings (mkApp2 (mkConst ``ModelProbe.gaps) e i)
    let t ← runTally (mkApp (mkConst ``tally) run) b
    out := out.push { statement := ← short e, evidence := "modelled", tally := t, gaps := gaps.toArray }
  let (t, gaps) ← buildTester e
  let part : Part := { statement := ← short e, gaps }
  let part ← match t with
    | none => pure part
    | some t =>
      try pure { part with tally := ← runTally (mkApp2 (mkConst ``Tester.check) e t) b }
      catch err => pure { part with gaps := gaps.push s!"not executable: {(← err.toMessageData.toString).take 300}" }
  return out.push part

/-- The conjuncts of a statement, definitions unfolded to reach them. A `Whole` proposition, and
one with a probe, is kept whole. -/
partial def conjuncts (e : Expr) (fuel : Nat := 16) : MetaM (Array Expr) := do
  let e := e.consumeMData.headBeta
  if (← instance? ``Probe #[e]).isSome || (← instance? ``Whole #[e]).isSome then return #[e]
  if let (``And, #[p, q]) := e.getAppFnArgs then
    return (← conjuncts p fuel) ++ (← conjuncts q fuel)
  let .succ fuel := fuel | return #[e]
  if e.isForall || e.isAppOf ``Exists || e.isAppOf ``Eq then return #[e]
  let some e' ← unfoldHead? e | return #[e]
  let ps ← conjuncts e' fuel
  if ps.size > 1 then
    -- keep a model of the whole beside the parts
    return if (← instance? ``ModelProbe #[e]).isSome then #[e] ++ ps else ps
  return #[e]

/-- The report of one goal. -/
structure Report where
  goal : Lean.Name
  parts : Array Part
  data : Option String := none
  deriving Inhabited

def Part.tested (p : Part) : Bool := p.tally.discarded < p.tally.tried

/-- Tested, and with nothing left out. -/
def Part.whole (p : Part) : Bool := p.tested && p.gaps.isEmpty

def Report.verdict (r : Report) : String :=
  if r.parts.any (·.tally.witness.isSome) then
    if r.data.isSome then "false-until-data" else "statement-false"
  else if r.parts.all Part.whole then "no-counterexample"
  else if r.parts.any Part.tested then "partly-tested"
  else "untested"

def Report.json (r : Report) : Json :=
  Json.mkObj [("goal", toJson r.goal.toString), ("verdict", r.verdict), ("data", toJson r.data),
    ("parts", .arr <| r.parts.map fun p => Json.mkObj [
      ("statement", p.statement), ("evidence", p.evidence), ("tried", p.tally.tried),
      ("discarded", p.tally.discarded), ("witness", toJson p.tally.witness),
      ("gaps", toJson p.gaps)])]

def Report.lines (r : Report) : List String :=
  s!"{r.verdict} {r.goal}{(r.data.map (s!" ({·})")).getD ""}" ::
  r.parts.toList.flatMap fun p =>
    let t := p.tally
    let head := match t.witness with
      | some _ => s!"  FALSE ({p.evidence}): {p.statement}"
      | none => if p.tested then
          s!"  ok ({p.evidence}, {t.tried - t.discarded} of {t.tried} cases): {p.statement}"
        else s!"  untested: {p.statement}"
    head :: ((t.witness.getD []).map ("      " ++ ·) ++ p.gaps.toList.map ("    gap: " ++ ·))

/-- **Test the proposition `decl`**, a definition of type `Prop`. -/
def refuteFirst (decl : Lean.Name) (b : Budget) : MetaM Report := do
  let ci ← getConstInfo decl
  unless ci.type == .sort .zero do throwError "#refute_first: {decl} is not a definition of type `Prop`"
  let e := mkConst decl
  let data ← (← instance? ``DataGoal #[e]).bindM fun i => do
    unless ← evalAs Bool (mkConst ``Bool) (mkApp2 (mkConst ``DataGoal.missing) e i) do return none
    return some (← evalAs String (mkConst ``String) (mkApp2 (mkConst ``DataGoal.data) e i))
  if let some (.defnInfo d) := (← getEnv).find? decl then
    if d.value.isConstOf ``Solidity.Goal.Unstated then
      return { goal := decl, data, parts := #[{ statement := "Unstated", gaps := #["the goal has no statement yet"] }] }
  let es ← conjuncts e
  let es ← match b.part with
    | none => pure es
    | some k => match es[k]? with
      | some x => pure #[x]
      | none => throwError "#refute_first: {decl} has {es.size} conjuncts, no number {k}"
  -- each conjunct has the default heartbeats of its own
  let parts ← es.flatMapM fun x => withCurrHeartbeats (testPart x b)
  return { goal := decl, data, parts }

/-- An option of `#refute_first`: `(cases := 500)`, `(seed := 7)`, `(size := 4)`, or
`(part := 0)`, only the first conjunct. -/
syntax refuteOption := " (" ident " := " num ")"

open Command in
/-- `#refute_parts g`: the number of conjuncts of `g`, for `(part := k)`. -/
elab "#refute_parts " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  logInfo m!"parts {(← liftTermElabM (conjuncts (mkConst n))).size}"

open Command in
/-- `#refute_first g₁ … gₙ (cases := c) (seed := s) (size := k)`: test each named proposition;
`#refute_first json …` logs one JSON object a line instead. -/
elab "#refute_first " j:(&"json ")? ids:ident+ os:refuteOption* : command => do
  let mut b : Budget := {}
  for o in os do
    let k := o.raw[3].isNatLit?.getD 0
    match o.raw[1].getId with
    | `cases => b := { b with cases := k }
    | `seed => b := { b with seed := k }
    | `size => b := { b with size := k }
    | `part => b := { b with part := some k }
    | x => throwErrorAt o "#refute_first: no option {x}; there are cases, seed, size and part"
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let r ← liftTermElabM (refuteFirst n b)
    if j.isSome then logInfo r.json.compress else logInfo ("\n".intercalate r.lines)

end Solidity.Tools.RefuteFirst
