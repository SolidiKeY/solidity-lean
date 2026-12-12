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
rule's declaration.  A `\varcond` that only says a sort is the Lean rule's
typing (`sortVarconds`), and a rule rewrites the succedent, so a leading
`==>` is dropped.  Every premise is read under the context's updates, so
`\sameUpdateLevel` says nothing more; memory has no mappings, so an indexed
memory path is an array.
-/

namespace Solidity.TacletShapes

/-- The taclet's `\program Type` schema variables. -/
def Shape.typeVars (s : Shape) : List String :=
  (s.schemaVars.filter (·.2 == "\\program Type")).map (·.1)

/-- solkey's expression sorts that do not say what they range over. -/
def expressionSorts : List String :=
  ["\\program Expression", "\\program SimpleExpression", "\\program NonSimpleExpression"]

/-- The `\varcond`s that only say a sort (`\hasFieldSort(fld, \sort(alphaPrim))`):
the typed syntax states them as typing (a schema variable's Lean type),
which `solkeycheck` compares with the `.key` text. -/
def sortVarconds : List String :=
  ["\\hasSort", "\\hasFieldSort", "\\hasElementSort", "\\hasMemoryFieldSort",
    "\\hasMemoryElementSort"]

/-- A taclet's shape in the rule notation's conventions. -/
def Shape.normKey (s : Shape) : Shape :=
  let tys := s.typeVars
  -- a rule rewrites the succedent: the sequent arrow before it says nothing
  let succ (ts : List String) := match ts with | "==>" :: rest => rest | _ => ts
  let anon (ts : List String) := ts.map fun t => if List.contains tys t then "T" else t
  { s with
    find := succ (anon s.find)
    goals := s.goals.map fun g =>
      { g with replacewith := succ (anon g.replacewith), add := anon g.add }
    varconds := s.varconds.filterMap fun v =>
      match v with
      | ["\\newTypeOf", x, _] => if tys.contains x then none else some ["\\new", x]
      | v => if v.head?.any (List.contains sortVarconds) then none else some v
    schemaVars := s.schemaVars.filter (·.2 != "\\program Type")
    -- every premise is read under the context's updates (`Hyps.upd`): the level is the find's
    flags := s.flags.filter (· != "\\sameUpdateLevel") }

/-- A sort's characters split at `,` and `]`, the separators kept. -/
def sortItems : List Char → List Char → List (List Char)
  | cur, [] => [cur.reverse]
  | cur, c :: rest =>
    if c == ',' || c == ']' then cur.reverse :: [c] :: sortItems [] rest
    else sortItems (c :: cur) rest

/-- The item `reference` and its `,` dropped from a sort (`Path[storage,reference]`
is `Path[storage]`); `referenceElement` stays.  Structural: the kernel
evaluates it. -/
def dropReference (k : List Char) : List Char :=
  let rec go : List (List Char) → List (List Char)
    | [','] :: ['r', 'e', 'f', 'e', 'r', 'e', 'n', 'c', 'e'] :: rest => go rest
    | x :: rest => x :: go rest
    | [] => []
  (go (sortItems [] k)).flatten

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
  -- memory has no mappings: an indexed memory path is an array
  let indexed := (s.find.zip (s.find.drop 1)).filterMap fun (a, b) =>
    if b == "[" then some a else none
  let implied (x k : String) : String :=
    let k := if selected.contains x then String.mk (dropReference k.toList) else k
    if indexed.contains x && k == "\\program Path[memory,simple]" then
      "\\program Path[memory,simple,array]" else k
  { s with
    find := re s.find
    goals := s.goals.map fun g =>
      { g with replacewith := re g.replacewith, add := re g.add, progvars := re g.progvars }
    varconds := s.varconds.map re
    schemaVars := s.schemaVars.map fun (x, k) =>
      (ren x, implied x (if List.contains expressionSorts k then k ++ "[primitive]" else k)) }

/-- The same elements, each as often, in any order. -/
def sameElems {α : Type} [BEq α] (a b : List α) : Bool :=
  a.length == b.length && a.all fun x => a.count x == b.count x

/-- Equality of shapes up to the order of `\varcond` items and schema variables. -/
def Shape.agrees (a b : Shape) : Bool :=
  a.modality == b.modality && a.find == b.find && a.goals == b.goals && a.flags == b.flags &&
    sameElems a.varconds b.varconds && sameElems a.schemaVars b.schemaVars

/-! ## A merged row at one of its taclets

A row whose rule has an operator schema variable (`⊕`, `⊖`, `⊕⊕`) claims one
taclet per operator (`RuleShapes.operatorOrder`); at a taclet the rule is read
with the variable instantiated at that taclet's operator, in solkey's
spelling.  That is the rule's own instance, not a deviation. -/

/-- The operator of the row `c` at its taclet `t`. -/
def operatorAt (c : Lean.Name) (t : KeyTaclet) : Option Lean.Name := do
  let ops ← RuleShapes.operatorOrder.lookup c
  let .merged ts ← RuleShapes.tacletOrigins.lookup c | none
  ((ts.zip ops).find? (·.1 == t)).map (·.2)

/-- solkey's spelling of an operator. -/
def operatorToken (op : Lean.Name) : Option String :=
  [(``BinOp.add, "+"), (``BinOp.sub, "-"), (``BinOp.mul, "*"), (``BinOp.pow, "**"),
    (``BinOp.div, "/"), (``BinOp.mod, "%"), (``BinOp.lt, "<"), (``BinOp.gt, ">"),
    (``BinOp.le, "<="), (``BinOp.ge, ">="), (``BinOp.eqB, "=="), (``BinOp.neB, "!="),
    (``BinOp.and, "&&"), (``BinOp.or, "||"), (``BinOp.band, "&"), (``BinOp.shl, "<<"),
    (``BinOp.shr, ">>"), (``UnOp.neg, "-"), (``UnOp.not, "!"),
    (``IncDec.preInc, "++"), (``IncDec.postInc, "++"),
    (``IncDec.preDec, "--"), (``IncDec.postDec, "--")].lookup op

/-- Where a statement or an expression a prefix operator stands before begins. -/
def operandStart : List String := ["⟨[", ";", "=", ":=", "||", "{", "("]

/-- `o` put before the operand that ends the reversed tokens `acc`. -/
def prefixOp (o : String) : List String → List String
  | [] => [o]
  | t :: rest => if List.contains operandStart t then o :: t :: rest else t :: prefixOp o rest

/-- Tokens with the operator schema variables at the operator `op`, the
output reversed onto `acc`: `⊕ =` is the compound assignment `+=`,
`l ⊕ ⊕` the increment `++l` or `l++`, `±` the increment's arithmetic. -/
def instOpRev (op : Lean.Name) (o : String) : List String → List String → List String
  | acc, "⊕" :: "=" :: rest => instOpRev op o ((o ++ "=") :: acc) rest
  | acc, "⊕" :: "⊕" :: rest =>
    if op == ``IncDec.preInc || op == ``IncDec.preDec then instOpRev op o (prefixOp o acc) rest
    else instOpRev op o (o :: acc) rest
  | acc, "±" :: rest => instOpRev op o ((if o == "++" then "+" else "-") :: acc) rest
  | acc, "⊕" :: rest => instOpRev op o (o :: acc) rest
  | acc, "⊖" :: rest => instOpRev op o (o :: acc) rest
  | acc, t :: rest => instOpRev op o (t :: acc) rest
  | acc, [] => acc

/-- Tokens with the operator schema variables at the operator `op`. -/
def instOp (op : Lean.Name) (o : String) (ts : List String) : List String :=
  (instOpRev op o [] ts).reverse

/-- The rule `r`'s shape at its taclet `t`. -/
def leanShapeAt? (r : Lean.Name) (t : KeyTaclet) : Option Shape := do
  let l ← leanShape? r
  match operatorAt r t >>= fun op => (operatorToken op).map (op, ·) with
  | some (op, o) =>
    let f := instOp op o
    some { l with
      find := f l.find
      goals := l.goals.map fun g => { g with replacewith := f g.replacewith, add := f g.add } }
  | none => some l

/-- The taclet `t`'s shape as the rule `r` is declared to read it. -/
def declaredShape (r : Lean.Name) (t : KeyTaclet) : Shape :=
  ((List.filter (fun d => d.rule == r && d.taclets.contains t) deviations).foldl
    (fun s d => d.edits.foldl (fun s e => e.apply s) s) (keyShape t).normKey).canonical

/-- **The Lean rule `r` has the shape of the taclet `t`**, up to the declared
deviations. -/
def agreesAt (r : Lean.Name) (t : KeyTaclet) : Bool :=
  match leanShapeAt? r t with
  | some l => (declaredShape r t).agrees l.canonical
  | none => false

/-- How the rule `r` differs from the taclet `t` after the declared deviations:
one line per component, empty when they agree. -/
def disagreement (r : Lean.Name) (t : KeyTaclet) : List String :=
  match leanShapeAt? r t with
  | none => ["no shape"]
  | some l =>
    let l := l.canonical
    let k := declaredShape r t
    let only {α : Type} [BEq α] (a b : List α) := a.filter (!b.contains ·)
    let part (name : String) (differs : Bool) (key lean : String) : List String :=
      if differs then [s!"{name}: key {key} | lean {lean}"] else []
    part "modality" (k.modality != l.modality) k.modality l.modality ++
    part "find" (k.find != l.find) (" ".intercalate k.find) (" ".intercalate l.find) ++
    let goal (g : Goal) : String :=
      s!"{g.label}: {" ".intercalate g.replacewith} \\add {" ".intercalate g.add} \
        \\addprogvars {g.progvars}"
    part "goals" (k.goals != l.goals)
      (" ;; ".intercalate (k.goals.map goal)) (" ;; ".intercalate (l.goals.map goal)) ++
    part "varconds" (!sameElems k.varconds l.varconds)
      (toString (only k.varconds l.varconds)) (toString (only l.varconds k.varconds)) ++
    part "schemaVars" (!sameElems k.schemaVars l.schemaVars)
      (toString (only k.schemaVars l.schemaVars)) (toString (only l.schemaVars k.schemaVars)) ++
    part "flags" (k.flags != l.flags) (toString k.flags) (toString l.flags)

/-- A declared deviation is needed: it names a reason and at least one of a
row's pairs; each of its edits changes the taclet's shape as compared (after
`Shape.canonical`); and without the deviation the pair disagrees. -/
def Deviation.needed (d : Deviation) : Bool :=
  !d.reason.isEmpty && !d.taclets.isEmpty && !d.edits.isEmpty &&
  d.taclets.all fun t =>
    (rows.any fun r => r.1 == d.rule && r.2.taclets.contains t) &&
    (d.edits.foldl (fun (acc : Shape × Bool) e =>
      let s' := e.apply acc.1
      (s', acc.2 && s'.canonical != acc.1.canonical)) ((keyShape t).normKey, true)).2 &&
    match leanShapeAt? d.rule t with
    | some l => !((keyShape t).normKey.canonical.agrees l.canonical)
    | none => false

/-- Every pair of a rule and a taclet it claims whose shapes disagree, with
how: the report of what `Solidity.Goals.tacletShapesAgree` still lacks. -/
def disagreements : List (Lean.Name × KeyTaclet × List String) :=
  rows.flatMap fun (r, o) => o.taclets.filterMap fun t =>
    if agreesAt r t then none else some (r, t, disagreement r t)

end Solidity.TacletShapes
