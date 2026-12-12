import Solidity.Calculus.TacletShapes.Shape
import Solidity.Tools.Taclet
import Solidity.Calculus.PortedStorage.Print
import Solidity.Calculus.PortedMemory.Delab

/-!
# The shape of a Lean rule

`ruleShape n` computes the `Shape` of the constructor `n` of a rule family
(`Taclet`, `CallbackTaclet`, `PortedStorage.StorageTaclet`,
`PortedMemoryTaclet`) from its type: the binders are its schema variables, the
hidden hypotheses its side conditions, and the conclusion its `dl{ … }` line,
printed by the rule printers in KeY's long forms and read back as tokens in
solkey's spelling.  `#derive_lean_shapes` writes the shapes of a table's rows
as a definition the kernel can evaluate.

What the reading fixes, each a convention of the notation and not of one rule:

* a subscript is a digit (`mv₁` is `mv1`); `‖`, `⟹`, `∧`, `¬`, `→` are `||`,
  `==>`, `&`, `!`, `->`; outside a program `true`/`false` are `TRUE`/`FALSE`;
* the `\find`'s bracket gives `Shape.modality`, and every program modality is
  `⟨[ P ]⟩`;
* a goal `h ⟹ p` is `\add(h ==>)` with `\replacewith(p)`;
* a statement schema variable and a block carry their own end, so the `;`
  after one is dropped; the call parts print as `fc`, `fbs`, `ic`
  (`callVars`); a memory local is `Path[memory,simple]`;
* the postcondition is the schema variable `post`; a local a `\replacewith`
  declares is a fresh variable (`["\\new", x]`), its declared type, concrete
  (`bool`) or not, the anonymous type variable `T`;
* a binder's sort is read off its Lean type and its side conditions
  (`sortOf`): a hole a read lands in is an `Expression`; a type with no solkey
  sort is `lean:` and its head.

A rule stated by hand whose `\find` is a block of its premise's program
(`PortedMemoryTaclet.memoryIndexWriteStorageRefRhsCapture`) is read as that
block.
-/

namespace Solidity.TacletShapes

open Lean Meta Elab Command

/-! ## Tokens -/

private def subscript? (c : Char) : Option Char :=
  if '₀' ≤ c ∧ c ≤ '₉' then some (Char.ofNat (c.toNat - '₀'.toNat + '0'.toNat))
  else none

private def identChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || (subscript? c).isSome

/-- The operators of more than one character, longest first. -/
private def operators : List String :=
  ["<<=", ">>=", "==>", "<->", "⟨[", "]⟩", "->", ":=", "||", "&&", "**", "<<", ">>", "<=", ">=",
    "==", "!=", "++", "--", "+=", "-=", "*=", "/=", "%="]

/-- A printed line as tokens: strings, names (subscripts as digits),
operators, single characters. -/
partial def lex (s : String) : List String :=
  go s.toList []
where
  go : List Char → List String → List String
    | [], acc => acc.reverse
    | '"' :: cs, acc =>
      let body := cs.takeWhile (· != '"')
      go (cs.drop (body.length + 1)) (String.mk ('"' :: body ++ ['"']) :: acc)
    | c :: cs, acc =>
      if c.isWhitespace then go cs acc
      else if identChar c then
        let word := (c :: cs).takeWhile identChar
        go ((c :: cs).drop word.length) (String.mk (word.map fun c => (subscript? c).getD c) :: acc)
      else match List.find? (·.toList.isPrefixOf (c :: cs)) operators with
        | some op => go ((c :: cs).drop op.length) (op :: acc)
        | none => go cs (c.toString :: acc)

/-- solkey's spelling of the logic's symbols; `TRUE`/`FALSE` outside programs. -/
def keySpelling (ts : List String) : List String :=
  go 0 ts
where
  go (depth : Nat) : List String → List String
    | [] => []
    | t :: ts =>
      let depth' := if t == "⟨[" then depth + 1 else if t == "]⟩" then depth - 1 else depth
      let t' := match t with
        | "‖" => "||" | "⟹" => "==>" | "∧" => "&" | "¬" => "!" | "→" => "->"
        | "true" => if depth == 0 then "TRUE" else t
        | "false" => if depth == 0 then "FALSE" else t
        | _ => t
      t' :: go depth' ts

private def opens : List String := ["⟨[", "(", "{", "["]
private def closes : List String := ["]⟩", ")", "}", "]"]

/-- Split at the separator `sep` outside every bracket. -/
def splitTop (sep : String) (ts : List String) : List (List String) :=
  let (parts, last, _) := ts.foldl (init := (([] : List (List String)), ([] : List String), 0))
    fun (parts, cur, depth) t =>
      if t == sep && depth == 0 then (cur.reverse :: parts, [], depth)
      else
        let depth := if List.contains opens t then depth + 1
          else if List.contains closes t then depth - 1 else depth
        (parts, t :: cur, depth)
  (last.reverse :: parts).reverse

/-- A printed premise as goals. -/
def goalsOf (premise : List String) : List Goal :=
  (splitTop ";" premise).filterMap fun g =>
    if g.isEmpty then none else
    let (label, body) := match g with
      | l :: ":" :: rest => if l.startsWith "\"" then ((l.drop 1).dropRight 1, rest) else ("", g)
      | _ => ("", g)
    match splitTop "==>" body with
    | [h, p] => some { label, replacewith := p, add := h ++ ["==>"] }
    | _ => some { label, replacewith := body }

/-! ## Declared locals -/

private def isName (t : String) : Bool :=
  match t.toList with
  | c :: _ => c.isAlpha || c == '_'
  | [] => false

/-- The locals a program declares, with their sorts, and its tokens with a
declared type variable written `T`: `A x = …`, `A storage x = …`,
`A memory x = …` at the start of a statement. -/
partial def declared (ts : List String) : List (String × String) × List String :=
  go true ts
where
  go (start : Bool) : List String → List (String × String) × List String
    | [] => ([], [])
    | a :: rest =>
      -- a declared type is typing, not shape: `T` as solkey's `\program Type`
      let ty := "T"
      let decl? : Option (String × String × List String) :=
        if !(start && isName a) then none else
        match rest with
        | "storage" :: x :: "=" :: more =>
          some (x, "\\program Variable[storage]", "storage" :: x :: "=" :: more)
        | "memory" :: x :: "=" :: more =>
          some (x, "\\program Variable[memory]", "memory" :: x :: "=" :: more)
        | x :: "=" :: more =>
          if isName x then some (x, "\\program Variable", x :: "=" :: more) else none
        | _ => none
      match decl? with
      | some (x, sort, rest') =>
        let (ds, out) := go false rest'
        ((x, sort) :: ds, ty :: out)
      | none =>
        let (ds, out) := go (a == ";" || a == "⟨[" || a == "{" || a == "}") rest
        (ds, a :: out)

/-! ## Sorts -/

/-- Whether a side condition says the variable is simple: `f x = b` for a
function named `isSimple`. -/
private def simpleSide? (t : Expr) : Option (FVarId × Bool) := do
  let t := if t.isAppOfArity ``autoParam 2 then t.getArg! 0 else t
  let (_, l, r) ← t.eq?
  let .const f _ := l.getAppFn | none
  guard (f.getString! == "isSimple")
  let x := l.appArg!
  guard x.isFVar
  if r.isConstOf ``Bool.true then some (x.fvarId!, true)
  else if r.isConstOf ``Bool.false then some (x.fvarId!, false)
  else none

/-- What a path's Lean type says of what it leads to. -/
private def kindOf (T : Expr) : List String :=
  let T := T.consumeMData
  if T.isAppOf ``Ty.prim then ["primitive"]
  else if T.isAppOf ``Ty.array || T.isAppOf ``RefTy.array then ["array"]
  else if T.isAppOf ``Ty.mapping || T.isAppOf ``RefTy.mapping then ["mapping"]
  else if T.isAppOf ``Ty.ref then
    let R := T.appArg!.consumeMData
    if R.isAppOf ``RefTy.array then ["array"]
    else if R.isAppOf ``RefTy.mapping then ["mapping"]
    else if R.isAppOf ``RefTy.struct then [] else ["reference"]
  else []

private def path (space : String) (simple? : Option Bool) (T : Expr) : String :=
  let parts := [space] ++
    (match simple? with | some true => ["simple"] | some false => ["complex"] | none => []) ++
    kindOf T
  "\\program Path[" ++ ",".intercalate parts ++ "]"

/-- The solkey sort of a binder of type `ty`: `simple?` is its `isSimple`
side condition, `afterDot` whether the line names it after a `.`. -/
def sortOf (ty : Expr) (simple? : Option Bool) (afterDot : Bool) : MetaM String := do
  let ty ← whnfR ty
  let args := ty.getAppArgs
  match ty.getAppFn.constName? with
  | some ``Idx =>
    let t := args[1]!.consumeMData
    if t.isAppOf ``LTy.alias then return "\\program Variable[storage]"
    -- a memory local is a simple memory path (`nmp`, not a local, is a complex one)
    else if t.isAppOf ``LTy.mem then return "\\program Path[memory,simple]"
    else return "\\program Variable"
  | some ``Simple => return "\\program SimpleExpression[primitive]"
  | some ``Val =>
    return if simple? == some false then "\\program NonSimpleExpression[primitive]"
      else "\\program Expression[primitive]"
  | some ``SPath => return path "storage" simple? args[2]!
  | some ``Loc => return path "storage" simple? args[2]!
  | some ``MPath => return path "memory" simple? args[2]!
  | some ``MLoc => return path "memory" simple? args[2]!
  | some ``SHole | some ``MHole | some ``VHole => return "\\program Expression"
  | some ``Prog => return "\\program Statement"
  | some ``String =>
    return if afterDot then "\\program Field" else "\\program Path[storage,simple,global]"
  | some c => return s!"lean:{c.eraseMacroScopes}"
  | none => return "lean:?"

/-- The names the printer writes for a call's parts (`fc` for `f(args)`, KeY's
`FunctionBody` `fbs`, `InternalCall` `ic`), and their solkey sorts. -/
def callVars : List (String × String) :=
  [("fc", "\\program InternalCallExpression"), ("fbs", "\\program FunctionBody"),
    ("ic", "\\program InternalCall")]

/-- The sorts of a schema variable that stands for a whole statement. -/
def statementSorts : List String :=
  ["\\program Statement", "\\program FunctionBody", "\\program InternalCall"]

/-- A statement schema variable or a block carries its own end in solkey's text
(`if (se) thenStm else elseStm`, `{ body while (cond) body }`): the `;` the
printer writes after one is dropped. -/
def dropStatementSemis (stmts : List String) : List String → List String
  | a :: ";" :: rest =>
    if stmts.contains a || a == "}" then dropStatementSemis stmts (a :: rest)
    else a :: dropStatementSemis stmts (";" :: rest)
  | a :: rest => a :: dropStatementSemis stmts rest
  | [] => []

/-- What a schema variable's name says of the path it stands for
(`Calculus/RuleSyntax.lean`: `map`/`arr` fix how it is indexed, `parr`,
`rarr`, `marr`, `darr`, `pmv`, `rmv` its element), as solkey's path
qualifiers. -/
def stemKinds (name : String) : List String :=
  match String.mk (name.toList.filter (!·.isDigit)) with
  | "map" => ["mapping"]
  | "arr" => ["array"]
  | "parr" | "pmv" => ["array", "primitiveElement"]
  | "rarr" | "rmv" => ["array", "referenceElement", "nonMappingElement"]
  | "marr" => ["array", "mappingElement"]
  | "darr" => ["array", "nonMappingElement"]
  | _ => []

/-- A path sort with the qualifiers its variable's name gives added, once. -/
def stemSort (name sort : String) : String :=
  let ks := stemKinds name
  if ks.isEmpty || !sort.endsWith "]" || !sort.startsWith "\\program Path[" then sort else
  let parts := ((sort.drop "\\program Path[".length).dropRight 1).splitOn ","
  let parts := parts.filter (· != "reference") ++ ks.filter (!parts.contains ·)
  "\\program Path[" ++ ",".intercalate parts ++ "]"

/-! ## A rule's shape -/

private def families : List Lean.Name :=
  [``Taclet, ``LeanTaclet, `Solidity.CallbackTaclet, ``PortedStorage.StorageTaclet,
    ``PortedMemoryTaclet]

/-- The text between `dl{`/`dl[J]{` and the closing `}` of a printed line. -/
private def lineBody? (s : String) : Option String := do
  guard (s.startsWith "dl")
  let rest := s.drop 2
  let rest ← if rest.startsWith "{" then some (rest.drop 1)
    else if rest.startsWith "[" then
      match rest.splitOn "]{" with
      | _ :: tl@(_ :: _) => some ("]{".intercalate tl)
      | _ => none
    else none
  let rest := rest.trimRight
  guard (rest.endsWith "}")
  some (rest.dropRight 1)

/-- The `\find` and the premise of a rule's conclusion `e`, as tokens. -/
def lineOf (e : Expr) : MetaM (List String × List String) := do
  let pp (e : Expr) : MetaM String := do
    return ((← Solidity.Tools.withKeyForms (ppExpr e) |>.run').pretty 1000000)
  let s ← pp e
  if let some body := lineBody? s then
    match body.splitOn "⇝" with
    | [l, r] =>
      let find := lex l
      return (["⟨["] ++ (find.drop 1).dropLast ++ ["]⟩"], lex r)
    | _ => throwError "not a rule line: {s}"
  -- stated by hand: the `\find` a block of the premise's own program
  let stmt ← whnfR (e.getArg! (e.getAppNumArgs - 2))
  let prem ← whnfR e.appArg!
  if stmt.isAppOf ``Stmt.block && prem.isAppOf ``Premise.unfold &&
      stmt.appArg! == prem.getArg! 4 then
    if let some body := lineBody? (← pp prem) then
      let p := lex body
      return (["⟨[", "{"] ++ (p.drop 1).dropLast ++ ["}", ";", "]⟩"], p)
  throwError "not a rule line: {s}"

/-- **The shape of the Lean rule `n`**, a constructor of a rule family. -/
def ruleShape (n : Lean.Name) : MetaM Shape := do
  let info ← getConstInfo n
  forallTelescope info.type fun xs concl => do
    unless List.any families concl.isAppOf do throwError "{n} is not a rule"
    let m ← whnfR (concl.getArg! 2)
    let modality := if m.isConstOf ``Modality.box then "#box"
      else if m.isConstOf ``Modality.diamond then "#diamond" else "#mod"
    let (find, premise) ← lineOf concl
    let find := keySpelling find
    let (fresh, premise) := declared (keySpelling premise)
    let goals := goalsOf premise
    let tokens := find ++ premise
    -- the binders the line names, in binder order
    let mut simple : List (FVarId × Bool) := []
    for x in xs do
      if let some s := simpleSide? (← inferType x) then simple := s :: simple
    let mut vars : List (String × String) := [("post", "\\formula")]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let name := String.mk (d.userName.eraseMacroScopes.toString.toList.map
        fun c => (subscript? c).getD c)
      unless tokens.contains name do continue
      if ← isProp d.type then continue
      let afterDot := (tokens.zip (tokens.drop 1)).any fun (a, b) => a == "." && b == name
      vars := vars ++ [(name, stemSort name (← sortOf d.type (simple.lookup x.fvarId!) afterDot))]
    -- the call schema variables the printer writes for a call's parts
    for (x, sort) in callVars do
      if tokens.contains x && !vars.any (·.1 == x) then vars := vars ++ [(x, sort)]
    let fresh := fresh.eraseDups.filter fun (x, _) => !vars.any (·.1 == x)
    let stmts := (vars.filter fun (_, k) => List.contains statementSorts k).map (·.1)
    let trim := dropStatementSemis stmts
    return { modality, find := trim find
             goals := goals.map fun g =>
               { g with replacewith := trim g.replacewith, add := trim g.add }
             varconds := fresh.map fun (x, _) => ["\\new", x]
             schemaVars := vars ++ fresh }

/-! ## The shapes as a definition -/

instance : Quote Goal where
  quote g := Syntax.mkCApp ``Goal.mk
    #[quote g.label, quote g.replacewith, quote g.add, quote g.progvars]

instance : Quote Shape where
  quote s := Syntax.mkCApp ``Shape.mk #[quote s.modality, quote s.find, quote s.varconds,
    quote s.goals, quote s.schemaVars, quote s.flags]

/-- The elements of a term of type `List Lean.Name`, by reduction (`whnf` and
`Lean.Meta.reduceEval`), with no evaluator. -/
partial def reduceNames (e : Expr) : MetaM (List Lean.Name) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return []
  if e.isAppOfArity ``List.cons 3 then
    return (← reduceEval (e.getArg! 1)) :: (← reduceNames (e.getArg! 2))
  throwError "not a list of names: {e}"

/-- `#derive_lean_shapes d := names` defines `d : List (Lean.Name × Shape)`,
the shape of each constructor in the list `names` (a `List Lean.Name`,
evaluated), in order. -/
elab "#derive_lean_shapes " d:ident " := " tbl:term : command => do
  let (names, shapes) ← liftTermElabM do
    let ty := mkApp (mkConst ``List [levelZero]) (mkConst ``Lean.Name)
    let e ← Term.elabTermEnsuringType tbl ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let names ← reduceNames (← instantiateMVars e)
    return (names, ← names.mapM fun n => do
      try ruleShape n catch ex => throwError "{n}: {ex.toMessageData}")
  let rows ← (names.zip shapes).toArray.mapM fun (n, s) =>
    `(($(quote n), $(quote s)))
  elabCommand (← `(def $d : List (Lean.Name × Shape) := [$rows,*]))

end Solidity.TacletShapes
