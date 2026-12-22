import Lean

/-!
# Compiled constants of built modules, one JSON line per module

`run MODULES OUT` reads each `.olean` listed in `MODULES` (`module<TAB>path`) with
`readModuleData` and writes what its constants use. Nothing is elaborated and no merged
environment is built, so modules that declare the same name are all kept apart.
`olean_reach.py` compiles this file, runs it on shards and turns the rows into the
declaration graph. It is not a library module: reading untyped entries needs `unsafeCast`.

A constant uses every constant in its type and value, the structure of every projection
node, its `inductive` block, constructors and recursor rules, and every declaration named
by a quoted `Name` (syntax kinds, preresolved identifiers and names in macros and tactics).
Registrations come from the extension entries; an entry list of an extension that is
neither decoded nor in `inert` is reported under `undecoded`, and the census keeps its module.
-/

open Lean

namespace OleanGraph

/-- The value of a closed `Name` expression built by quotation. -/
partial def nameLit? (e : Expr) : Option Name :=
  match e.getAppFn with
  | .const c _ =>
    let args := e.getAppArgs
    if c == ``Name.anonymous && args.isEmpty then some .anonymous
    else if (c == ``Name.str || c == ``Name.mkStr) && args.size == 2 then do
      let .lit (.strVal s) := args[1]! | none
      return .str (← nameLit? args[0]!) s
    else if (c == ``Name.num || c == ``Name.mkNum) && args.size == 2 then do
      return .num (← nameLit? args[0]!) (← args[1]!.nat? <|> args[1]!.rawNatLit?)
    else if (c == ``Name.mkSimple || (``Name).isPrefixOf c && c.getString!.startsWith "mkStr") && !args.isEmpty then
      args.foldlM (init := .anonymous) fun n a =>
        match a with
        | .lit (.strVal s) => some (.str n s)
        | _ => none
    else none
  | _ => none

structure Uses where
  seen : Std.HashSet USize := {}
  names : NameSet := {}

/-- Every constant, projected structure and quoted name of `e`, shared subterms once. -/
unsafe def visit (e : Expr) : StateM Uses Unit := do
  if e.isApp || e.isBinding || e.isLet || e.isMData || e.isProj then
    let p := ptrAddrUnsafe e
    if (← get).seen.contains p then return
    modify fun s => { s with seen := s.seen.insert p }
  match e with
  | .const n _ => add n
  | .app f a =>
    if let some n := nameLit? e then add n
    visit f; visit a
  | .lam _ t b _ | .forallE _ t b _ => visit t; visit b
  | .letE _ t v b _ => visit t; visit v; visit b
  | .mdata _ b => visit b
  | .proj s _ b => add s; visit b
  | _ => pure ()
where add (n : Name) : StateM Uses Unit := modify fun s => { s with names := s.names.insert n }

unsafe def usesOf (ci : ConstantInfo) : NameSet :=
  let go : StateM Uses Unit := do
    visit ci.type
    if let some v := ci.value? (allowOpaque := true) then visit v
    let add ns := modify fun s : Uses => { s with names := ns.foldl .insert s.names }
    match ci with
    | .inductInfo v => add v.all; add v.ctors
    | .ctorInfo v => add [v.induct]
    | .recInfo v => add v.all; for r in v.rules do add [r.ctor]; visit r.rhs
    | .defnInfo v => add v.all
    | .thmInfo v => add v.all
    | .opaqueInfo v => add v.all
    | _ => pure ()
  (go.run {}).2.names

/-- Output parameters of every class: an instance may fire before anything mentions them. -/
abbrev OutParams := NameMap (Array Nat)

/-- What a term must mention before an instance or rewrite rule of this type can fire: the
constants of the conclusion, or of its left side (right side when `inv`) when it is an equation.
A conjunction gives several rules, so it demands nothing. -/
unsafe def triggerOf (outs : OutParams) (type : Expr) (inv := false) : NameSet :=
  let c := type.getForallBody.consumeMData
  if c.isAppOfArity ``And 2 then {} else
  let side (l r : Expr) := #[if inv then r else l]
  let args := c.getAppArgs
  let parts := if c.isAppOfArity ``Eq 3 then side args[1]! args[2]!
    else if c.isAppOfArity ``Iff 2 then side args[0]! args[1]!
    else if c.isAppOfArity ``HEq 4 then side args[1]! args[3]!
    else match c.getAppFn with
      | .const n _ =>
        let out := (outs.find? n).getD #[]
        #[c.getAppFn] ++ (args.mapIdx fun i a => (i, a)).filterMap fun (i, a) => if out.contains i then none else some a
      | _ => #[c]
  (((parts.forM visit)).run {}).2.names

/-- Literal tokens that every source text parsed by a `ParserDescr` contains. -/
partial def atoms (e : Expr) : Array String :=
  let args := e.getAppArgs
  match e.getAppFn with
  | .const c _ =>
    if c == ``ParserDescr.symbol || c == ``ParserDescr.nonReservedSymbol then
      match args[0]? with | some (Expr.lit (.strVal s)) => #[s.trim] | _ => #[]
    else if c == ``ParserDescr.unary then
      let transparent := [`many1, `group, `atomic, `withPosition, `ppIndent, `ppGroup, `ppDedent,
        `ppDedentIfGrouped, `ppRealFill, `ppRealGroup, `ppAllowUngrouped]
      if ((args[0]?.bind nameLit?).map transparent.contains).getD false then atoms args[1]! else #[]
    else if c == ``ParserDescr.binary then
      if args[0]?.bind nameLit? == some `andthen then atoms args[1]! ++ atoms args[2]! else #[]
    else if c == ``ParserDescr.node || c == ``ParserDescr.nodeWithAntiquot then atoms args[2]!
    else if c == ``ParserDescr.trailingNode then atoms args[3]!
    else if c == ``ParserDescr.sepBy1 then atoms args[0]!
    else #[]
  | _ => #[]

/-- Extensions whose entries only describe their own declaration, or are compiler, documentation,
completion or cache data: they make no other declaration necessary. -/
def inert : List Name := [
  `Lean.IR.declMapExt, `Lean.Compiler.LCNF.monoExt, `Lean.IR.UnreachableBranches.functionSummariesExt,
  `Lean.declRangeExt, `Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt,
  `Lean.Compiler.LCNF.baseExt, `Lean.docStringExt, `Lean.Compiler.inlineAttrs, `Lean.defeqAttr,
  `reducibilityCore, `Lean.namespacesExt, `Lean.Meta.Match.Extension.extension, `Lean.protectedExt,
  `Lean.auxRecExt, `Lean.Meta.completionBlackListExt, `Lean.projectionFnInfoExt, `recExt,
  `Lean.Compiler.LCNF.Specialize.specCacheExt, `Lean.Elab.Term.elabAsElim,
  `Lean.Meta.globalInstanceExtension, `Lean.Elab.Structural.eqnInfoExt, `Lean.noConfusionExt,
  `Lean.metaExt, `Lean.aliasExtension, `Lean.Meta.congrKindsExt, `Lean.noncomputableExt,
  `Lean.Linter.deprecatedAttr, `Lean.Compiler.LCNF.specExtension, `Lean.Elab.WF.eqnInfoExt,
  `Lean.attributeExtension, `Lean.Meta.funIndInfoExt, `Lean.matchPatternAttr,
  `Lean.Compiler.specializeAttr, `Lean.Compiler.nospecializeAttr, `Lean.classExtension,
  `Lean.exportAttr, `Lean.Elab.PartialFixpoint.eqnInfoExt, `Lean.Meta.Simp.simprocDeclExt,
  `Lean.Meta.coeExt, `Solidity.GoalPins.pinExt,
  `Solidity.Seq.MemoryReplay.rigidFunctions]

/-- Last components of private extension names treated like `inert`. -/
def inertPrivate : List String := ["structureExt", "moduleDocExt", "inheritDocStringExt"]

/-- `KeyedDeclsAttribute` extensions. The entries are untyped, so a new one is added here by name. -/
def keyedAttributes : List Name := [
  `Lean.Elab.macroAttribute, `Lean.Elab.Tactic.tacticElabAttribute, `Lean.Elab.Command.commandElabAttribute,
  `Lean.Elab.Term.termElabAttribute, `Lean.PrettyPrinter.Delaborator.delabAttribute,
  `Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute, `Lean.PrettyPrinter.categoryParenthesizerAttribute,
  `LatexPrinter.latexPPAttribute, `LatexPrinter.latexPPAppAttribute]

/-- Parser combinators and the declaration that prints them: entries are name pairs. -/
def combinators : List Name := [
  `Lean.PrettyPrinter.mkCombinatorFormatterAttribute, `Lean.PrettyPrinter.mkCombinatorParenthesizerAttribute]

/-- The entry layout of `Solidity/Tools/Goal.lean`, repeated so that this module imports only `Lean`. -/
structure GoalEntry where
  decl : Name
  proof : Name
  deps : Array Name
  plan : Option String

/-- A registration: `kind`, the declaration it makes available, and the names that must all be
in use before it can act (`none`: unknown here, so it acts wherever it is imported). -/
structure Registration where
  kind : String
  decl : Name
  trigger : Option NameSet

def unscoped {α} : ScopedEnvExtension.Entry α → α
  | .global a => a
  | .scoped _ a => a

unsafe def registrations (outs : OutParams) (types : NameMap Expr) (ext : Name) (es : Array EnvExtensionEntry) :
    Option (Array Registration) :=
  let typed (n : Name) := (types.find? n).map (triggerOf outs)
  let one (n : Name) := some (({} : NameSet).insert n)
  let keyed (kind : String) := (unsafeCast es : Array (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry)).map
    fun e => let e := unscoped e; { kind, decl := e.declName, trigger := one e.key }
  let pairs := (unsafeCast es : Array (Name × Name))
  if ext == `Lean.Meta.instanceExtension then
    some <| (unsafeCast es : Array (ScopedEnvExtension.Entry Meta.InstanceEntry)).filterMap fun e =>
      (unscoped e).globalName?.map fun n => { kind := "instance", decl := n, trigger := typed n }
  else if ext == `Lean.Parser.parserExtension then
    some <| (unsafeCast es : Array (ScopedEnvExtension.Entry Parser.ParserExtension.OLeanEntry)).filterMap fun e =>
      match unscoped e with
      | .parser _ d _ => some { kind := "parser", decl := d, trigger := none }
      | _ => none
  else if ext == `Lean.Meta.Ext.extExtension then
    some <| (unsafeCast es : Array (ScopedEnvExtension.Entry Meta.Ext.ExtTheorem)).map fun e =>
      { kind := "ext", decl := (unscoped e).declName, trigger := typed (unscoped e).declName }
  else if ext == `Lean.Compiler.CSimp.ext then
    some <| (unsafeCast es : Array (ScopedEnvExtension.Entry Compiler.CSimp.Entry)).map fun e =>
      { kind := "csimp", decl := (unscoped e).thmName, trigger := one (unscoped e).fromDeclName }
  else if ext == `Lean.Compiler.implementedByAttr then
    some <| pairs.map fun (d, impl) => { kind := "implemented_by", decl := impl, trigger := one d }
  else if ext == `Lean.regularInitAttr then
    some <| pairs.flatMap fun (d, init) =>  -- an anonymous parameter: `d` runs itself
      let self : Registration := { kind := "init", decl := d, trigger := none }
      if init.isAnonymous then #[self] else #[self, { kind := "init", decl := init, trigger := one d }]
  else if ext == `Solidity.Goal.goalExt then
    some <| (unsafeCast es : Array GoalEntry).flatMap fun g =>
      (#[g.proof] ++ g.deps).map fun n => { kind := "goal", decl := n, trigger := one g.decl }
  else if inert.contains ext || inertPrivate.contains ext.getString! then
    some #[]
  else if ext == `Solidity.eqnsAttr then
    some <| (unsafeCast es : Array (Name × Array Name)).flatMap fun (d, eqs) =>
      eqs.map fun q => { kind := "eqns", decl := q, trigger := one d }
  else if combinators.contains ext then
    some <| pairs.map fun (d, impl) => { kind := "combinator", decl := impl, trigger := one d }
  else if keyedAttributes.contains ext then some (keyed ext.getString!)
  else none

/-- `simp` and `simproc` sets carry the user's attribute name, so they are recognised by the caller. -/
unsafe def simpRegistrations (outs : OutParams) (types : NameMap Expr) (es : Array EnvExtensionEntry) : Array Registration :=
  (unsafeCast es : Array (ScopedEnvExtension.Entry Meta.SimpEntry)).filterMap fun e =>
    match unscoped e with
    | .thm t =>
      match t.origin with
      | .decl n _ inv => some { kind := "simp", decl := n, trigger := (types.find? n).map (triggerOf outs · inv) }
      | _ => none
    | _ => none  -- unfolding `f` needs `f` in the goal already

unsafe def simprocRegistrations (es : Array EnvExtensionEntry) : Array Registration :=
  (unsafeCast es : Array (ScopedEnvExtension.Entry Meta.Simp.SimprocOLeanEntry)).map fun e =>
    { kind := "simproc", decl := (unscoped e).declName, trigger := none }

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

unsafe def moduleRow (outs : OutParams) (known : Std.HashSet Name) (simpSets : NameSet) (simprocSets : NameSet)
    (module : String) (data : ModuleData) : Json := Id.run do
  let show' (s : NameSet) := toJson (s.toArray.filter known.contains |>.map (·.toString (escape := false)))
  let mut ranges : NameMap DeclarationRanges := {}
  for (ext, es) in data.entries do
    if ext == `Lean.declRangeExt then
      for (n, r) in (unsafeCast es : Array (Name × DeclarationRanges)) do ranges := ranges.insert n r
  let mut types : NameMap Expr := {}
  let mut constants := #[]
  for ci in data.constants do
    types := types.insert ci.name ci.type
    let range := match ranges.find? ci.name with
      | some r => toJson #[r.range.pos.line, r.range.endPos.line, r.selectionRange.pos.line]
      | none => Json.null
    let descr := match ci.type, ci.value? with
      | .const ``ParserDescr _, some v | .const ``TrailingParserDescr _, some v => toJson (atoms v)
      | _, _ => Json.null
    constants := constants.push <| Json.arr #[toJson (ci.name.toString (escape := false)),
      toJson (kindOf ci), range, show' ((usesOf ci).erase ci.name), descr]
  let mut regs := #[]
  let mut undecoded := #[]
  for (ext, es) in data.entries do
    if es.isEmpty then continue
    let rs? := if simpSets.contains ext then some (simpRegistrations outs types es)
      else if simprocSets.contains ext then some (simprocRegistrations es)
      else registrations outs types ext es
    match rs? with
    | some rs => regs := regs ++ rs
    | none => undecoded := undecoded.push (ext, es.size)
  return .mkObj [("module", toJson module), ("constants", .arr constants),
    ("registrations", .arr (regs.map fun r => Json.arr #[toJson r.kind, toJson (r.decl.toString (escape := false)),
      (r.trigger.map show').getD .null])),
    ("undecoded", toJson (undecoded.map fun (n, k) => (n.toString, k)))]

/-- A copy of `n` that does not point into the mapped file it was read from. -/
def copyName : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (copyName p) (s.foldl .push "")  -- `⟨s.data⟩` compiles to `s` itself
  | .num p k => .num (copyName p) k

/-- `xs.map f` in a new array; `map` returns an empty `xs` itself. -/
def copyArray {α β} (f : α → β) (xs : Array α) : Array β := xs.foldl (init := #[]) fun acc x => acc.push (f x)

/-- `f` on the module at `path`, whose file is unmapped afterwards: the result must be a copy.
Mapped files would otherwise add up, and a file read twice would be loaded into the heap. -/
@[noinline] unsafe def withModule {α} (path : System.FilePath) (f : ModuleData → α) : IO α := do
  let (a, region) ← load
  region.free
  return a
where
  @[noinline] load : IO (α × CompactedRegion) := do
    let (data, region) ← readModuleData path
    return (f data, region)

/-- `ALL SHARD OUT SIMPSET...`: names are kept when some module of `ALL` declares them; rows are
written for the modules of `SHARD`. -/
unsafe def run (args : List String) : IO UInt32 := do
  let all :: shard :: out :: sets := args
    | IO.eprintln "usage: export ALL SHARD OUT [SIMPSET...]"; return 2
  let entries (f : String) : IO (Array (String × String)) := do
    return (← IO.FS.lines f).filterMap fun l =>
      match l.splitOn "\t" with | [m, p] => some (m, p) | _ => none
  let mut known : Std.HashSet Name := {}
  let mut outs : OutParams := {}
  let classes (data : ModuleData) := data.entries.foldl (init := #[]) fun acc (ext, es) =>
    if ext == `Lean.classExtension then
      acc ++ (unsafeCast es : Array ClassEntry).map fun c => (copyName c.name, copyArray id c.outParams)
    else acc
  -- Classes of the toolchain have output parameters too (`GetElem`, `HAdd`, `MonadExcept`).
  for p in ← System.FilePath.walkDir ((← findSysroot) / "lib" / "lean") do
    if p.extension == some "olean" then
      for (c, out) in ← withModule p classes do outs := outs.insert c out
  for (_, p) in ← entries all do
    let (names, cs) ← withModule p fun data => (copyArray copyName data.constNames, classes data)
    known := known.insertMany names
    for (c, out) in cs do outs := outs.insert c out
  let simpSets : NameSet := sets.foldl (fun s n => s.insert n.toName) (NameSet.empty.insert `Lean.Meta.simpExtension)
  let simprocSets : NameSet := sets.foldl (fun s n => s.insert (n ++ "_proc").toName)
    (NameSet.empty.insert `Lean.Meta.Simp.simprocExtension)
  let h ← IO.FS.Handle.mk out .write
  for (m, p) in ← entries shard do
    h.putStrLn (← withModule p fun data => (moduleRow outs known simpSets simprocSets m data).compress)
  return 0

end OleanGraph
