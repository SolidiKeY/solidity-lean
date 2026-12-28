import Solidity.GhostSpec.Place
import Solidity.Syntax.Splice

/-!
# Ghost declarations translated to annotated programs

`GhostDecls.translate` checks the ghost code of a contract against it and
returns the program `elabProgAtS.go` elaborates for a block, with the block's
own ghost lines in it and those of every function it calls
(`GhostDecls.translateFun`: the block is one call of a function).

A ghost name is declared once in its function and is no runtime name of the
contract, nor of the function: so a runtime statement that mentions one reads
or writes a ghost variable, and is refused before anything is elaborated.
The contract's specifications (`requires`, `ensures`, `invariant`) are not
looked at; a loop's is, as the runtime code it stands in.
-/

namespace Solidity.GhostSpec

open Solidity.GhostState
open Semantics (lookupBy)

/-- An annotated program of `C` from the locals `Γ`, with its ghost fields. -/
structure Annotated (C : Contract) (Γ : Ctx) where
  fields : List (String × GTy)
  out : Ctx
  ghostOut : GCtx
  prog : GProg C (fields.map (·.2)) Γ [] out ghostOut

/-! ## Names -/

/-- The names a contract declares outside its functions. -/
def contractNames (C : Contract) : List String :=
  C.vars.map (·.1) ++ C.funs.map (·.1) ++ C.enums.map (·.1) ++ C.structs.map (·.1) ++
    C.errors.map (·.1) ++ (C.funs.map (·.2) ++ C.ctor.toList).flatMap (·.mods.map (·.name))

/-- The locals of a function, its modifiers' too. -/
def funLocals (d : FunDecl) : List String :=
  d.params.map (·.1) ++ d.rets.map (·.1) ++ RawStmt.declsList d.body ++
    d.mods.flatMap fun m => m.params.map (·.1) ++ RawStmt.declsList m.body

/-- A line of a function (or of the block), with what its site is. -/
structure Placing where
  fn : Option Name
  idx : Nat
  line : GhostLine
  names : GhostNames
  /-- The runtime names it could mean. -/
  runtime : List String

def Placing.site (p : Placing) : GhostSite := .line p.fn p.idx

def GhostLine.declares? (l : GhostLine) : Option String :=
  match l.cmd with
  | .decl _ x _ => some x
  | _ => none

/-- A line at `p`, the `i`th, is in the scope of a declaration at `q`, the
`j`th: in the declaration's block or in one inside it, after it. -/
def GhostPos.sees (p : GhostPos) (i : Nat) (q : GhostPos) (j : Nat) : Bool :=
  q.inside.isPrefixOf p.inside &&
    match p.inside.drop q.inside.length with
    | [] => q.before < p.before || (q.before == p.before && j < i)
    | (s, _) :: _ => q.before ≤ s

/-- The lines `ls` of `fn`, their ghost locals checked and scoped. -/
def placings (C : Contract) (fields runtime : List String) (fn : Option Name) (ls : List GhostLine) :
    Except GhostError (List Placing) := do
  let decls := ls.zipIdx.filterMap fun (l, i) => l.declares?.map ((·, l.pos, i))
  for (x, _, i) in decls do
    if fields.contains x || decls.any fun (y, _, j) => y == x && j < i then
      throw ⟨.line fn i, s!"the ghost name {x} is already declared"⟩
    if runtime.contains x || (C.structName? x).isSome then
      throw ⟨.line fn i, s!"the ghost name {x} shadows a runtime name"⟩
  return ls.zipIdx.map fun (l, i) =>
    let (vis, hid) := decls.partition fun (_, q, j) => l.pos.sees i q j
    ⟨fn, i, l, ⟨fields ++ vis.map (·.1), hid.map (·.1)⟩, runtime⟩

/-- A runtime statement among `ss` that mentions a ghost name. -/
def readsGhost (ghosts : List String) (fn : Option Name) (ss : List RawStmt) :
    Except GhostError Unit := do
  for (s, i) in ss.zipIdx do
    if let some x := (s.names ++ s.decls).find? ghosts.contains then
      throw ⟨.runtime fn i, s!"runtime code uses the name of the ghost variable {x}"⟩

/-! ## Lines -/

/-- Why a statement marked ghost is refused, by its name. -/
def refuseStmt : RawStmt → String
  | .call (.name f) _ => s!"ghost code cannot call: {f}(…)"
  | .call .. | .send .. | .tryCall .. => "ghost code cannot call"
  | .require _ | .requireMsg .. | .requireReason .. | .requireErr .. =>
    "ghost code cannot revert: require"
  | .assert _ => "ghost code cannot revert: assert"
  | .revert | .revertMsg _ | .revertReason _ | .revertRaw _ | .revertErr .. =>
    "ghost code cannot revert: revert"
  | .whileLoop .. | .loop .. => "ghost code cannot loop: while"
  | .forLoop .. => "ghost code cannot loop: for"
  | .doWhile .. => "ghost code cannot loop: do"
  | .ite .. => "a ghost `if` has no form in the core: assign a conditional expression"
  | .ret _ | .brk | .cont => "ghost code cannot jump"
  | _ => "ghost code is a ghost declaration or a ghost assignment only"

/-- A line with its names and types resolved, and its runtime reads. -/
def Placing.resolve (C : Contract) (p : Placing) : Except GhostError (ResCmd × List RawExpr) :=
  -- a read of a name the elaborator makes up is none of the source's
  let known (r : ResCmd × List RawExpr) : Except String (ResCmd × List RawExpr) :=
    match (r.2.flatMap RawExpr.names).find? (!p.runtime.contains ·) with
    | some x => throw s!"unknown name {x}"
    | none => pure r
  Except.mapError (GhostError.mk p.site) <| known =<< match p.line.cmd with
  | .decl T x init => do
    let T ← T.elab C
    let (e, rs) ← (init.mapM (GhostExpr.resolve p.names)).run []
    pure (.decl T x e, rs)
  | .assign x e => do
    unless p.names.visible.contains x do
      if p.runtime.contains x then throw s!"a ghost assignment to the runtime variable {x}"
      else if p.names.hidden.contains x then throw s!"the ghost variable {x} is not in scope here"
      else throw s!"unknown ghost variable {x}"
    let (e, rs) ← (e.resolve p.names).run []
    pure (.set x e, rs)
  | .stmt s => throw (refuseStmt s)

/-- A marker and where it goes: line `k` of the translation. -/
structure Mark where
  k : Nat
  at_ : Placing
  reads : List RawExpr

/-- The markers `ms` put into the body of `fn`, a deeper or later one first:
so none moves the place of another.  Line `k`'s has the number `base + k`. -/
def markBody (base : Nat) (fn : Option Name) (ms : List Mark) (ss : List RawStmt) :
    Except GhostError (List RawStmt) :=
  let key (m : Mark) := (m.at_.line.pos.inside.length, m.at_.line.pos.before, m.k)
  let after (a b : Mark) : Bool :=
    let ((d, i, k), (d', i', k')) := (key a, key b)
    d' < d || (d == d' && (i' < i || (i == i' && k' ≤ k)))
  ((ms.filter (·.at_.fn == fn)).mergeSort after).foldlM (init := ss) fun ss m =>
    (insertAt (marker (base + m.k) m.reads) m.at_.line.pos.before m.at_.line.pos.inside ss).mapError
      (⟨m.at_.site, ·⟩)

/-! ## The translation -/

variable [FreshNames]

/-- What the markers `ms` leave to be found in each function. -/
def GhostDecls.owed (G : GhostDecls) (C : Contract) (base count : Nat) (ms : List Mark) :
    Owed where
  base := base
  count := count
  lines := G.funs.map fun (f, _) => (f, (ms.filter (·.at_.fn == some f)).map (·.k))
  reach := C.funs.filterMap fun (f, _) =>
    let near := f :: reachableC C f
    (ms.find? fun m => m.at_.fn.any near.contains).map fun m => (f, m.k)

/-- The block `ss` with the markers `ms`, elaborated from `st` as
`elabProgAtS.go` does the block itself. -/
def marked (C : Contract) (ss : List RawStmt) (st : ECtx × Nat) (ms : List Mark)
    (base : Nat := 0) :
    Except GhostError (Blk C (ECtx.toNCtx st.1).ctx) := do
  let funs ← C.funs.mapM fun (f, d) =>
    return (f, { d with body := ← markBody base (some f) ms d.body })
  let ss ← markBody base none ms ss
  Except.mapError (GhostError.mk .contract) do
    let ss ← freshenBlocks (C.vars.map (·.1)) (st.1.map (·.1)) ss
    SProg.chain (ECtx.toNCtx st.1).names _ (← (elabStmtsP C ss).runFrom' { funs } st)

/-- The checks before elaboration: the ghost fields, and the lines resolved. -/
def GhostDecls.prepare (G : GhostDecls) (C : Contract) (ss : List RawStmt) (scope : List String)
    (own : List GhostLine) :
    Except GhostError (List (String × GTy) × List (Placing × ResCmd × List RawExpr)) := do
  let names := G.fields.map (·.1)
  let locals := (C.funs.map (·.2) ++ C.ctor.toList).flatMap funLocals ++ scope ++ RawStmt.declsList ss
  let fields ← G.fields.zipIdx.mapM fun ((x, T), i) => do
    if (names.take i).contains x then
      throw ⟨.field i, s!"the ghost name {x} is already declared"⟩
    if (contractNames C ++ locals).contains x || (C.structName? x).isSome then
      throw ⟨.field i, s!"the ghost name {x} shadows a runtime name"⟩
    pure (x, ← (T.elab C).mapError (⟨.field i, ·⟩))
  for ((f, _), i) in G.funs.zipIdx do
    if f == "constructor" then throw ⟨.code f, "a constructor cannot carry ghost code"⟩
    if (lookupBy f C.funs).isNone then
      throw ⟨.code f, s!"{f} is not a function of the contract"⟩
    if ((G.funs.take i).map (·.1)).contains f then
      throw ⟨.code f, s!"{f} is given ghost code twice"⟩
  let block := scope ++ RawStmt.declsList ss
  let ps ← G.funs.flatMapM fun (f, ls) =>
    placings C names (contractNames C ++ ((lookupBy f C.funs).map funLocals).getD []) (some f) ls
  let ps := ps ++ (← placings C names (contractNames C ++ block) none own)
  -- the runtime code: a function's body and the block against their own ghost locals too
  let ghosts (fn : Option Name) := names ++ (ps.filter (·.fn == fn)).filterMap (·.line.declares?)
  readsGhost (ghosts none) none ss
  for (f, d) in C.funs do readsGhost (ghosts (some f)) (some f) d.body
  let modCode (d : FunDecl) := d.mods.flatMap fun m => .eval m.args :: m.body
  for (f, d) in C.funs do
    (readsGhost (ghosts (some f)) none (modCode d)).mapError fun e =>
      ⟨.contract, s!"in a modifier of {f}, {e.msg}"⟩
  let rest := RawStmt.eval (C.inits.map (·.2)) :: (C.ctor.map fun d => modCode d ++ d.body).getD []
  (readsGhost names none rest).mapError fun e => ⟨.contract, e.msg⟩
  return (fields, ← ps.mapM fun p => return (p, ← p.resolve C))

/-- The markers of the lines `ls`, numbered. -/
def marksOf (ls : List (Placing × ResCmd × List RawExpr)) : List Mark :=
  ls.zipIdx.map fun ((p, _, rs), k) => ⟨k, p, rs⟩

/-- The translation of the block `ss` (`translate`), and the lines of functions
no call of which is left in its program.  `call`: the block is `callOf`'s, and
the `result` it declares is no name of the source, so no ghost name shadows it. -/
def GhostDecls.translateBlock (G : GhostDecls) (C : Contract) (ss : List RawStmt)
    (st : ECtx × Nat) (own : List GhostLine) (call : Bool) :
    Except GhostError (Annotated C (ECtx.toNCtx st.1).ctx × List Placing) := do
  let (fields, ls) ← G.prepare C (if call then [] else ss) (if call then [] else st.1.map (·.1)) own
  let ⟨out, P⟩ ← (elabProgAtS.go C 0 ss st).mapError fun (i, m) => ⟨.runtime none i, m⟩
  let marks := marksOf ls
  -- numbers no runtime `if (N == N)` has: each such statement excludes one candidate at most
  let some base := ((List.range ((outline {} P).size + 1)).map (· * marks.length)).find? fun b =>
      !(outline { base := b, count := marks.length } P).carries
    | throw ⟨.contract, "internal: no number is left for the markers"⟩
  let owed := G.owed C base marks.length
  let M ← match marked C ss st marks base with
    | .ok M => pure M
    | .error e =>
      -- the body elaborates without markers: the first line that fails alone
      throw <| (marks.findSome? fun m => match marked C ss st [m] base with
        | .error e => some ⟨m.at_.site, e.msg⟩
        | .ok _ => none).getD e
  let sk := outline (owed marks) M.2
  if let some m := marks.find? fun m => m.at_.fn.isNone && !sk.lines.contains m.k then
    throw ⟨m.at_.site, "the line was dropped with the code around it: it is unreachable"⟩
  let L : Lines := ⟨fields.map (·.1), ls.map (·.2.1)⟩
  match Prog.place L [] [] P sk with
  | .ok ⟨Δ, g, _⟩ =>
    unless sk.same (outline {} P) do
      throw ⟨.contract, "a call is elaborated in another way with the ghost lines in it"⟩
    return (⟨fields, out, Δ, g⟩, (marks.filter (!sk.lines.contains ·.k)).map (·.at_))
  | .error (k, msg) =>
    -- an error of the shape is the first line's that alone gives one
    let alone (m : Mark) : Bool := match marked C ss st [m] base with
      | .ok M => match Prog.place (F := fields.map (·.2)) L [] [] P (outline (owed [m]) M.2) with
        | .error (none, _) => true
        | _ => false
      | .error _ => false
    let k := k <|> (marks.find? alone).map (·.k)
    throw ⟨((k.bind (ls[·]?)).map (·.1.site)).getD .contract, msg⟩

/-- The locals and the block of `T result = f(x₁, …, xₙ);`, the call of `f` on
its own parameters, as the contract's obligation for `f` reads it
(`specObligation`), or with `result$` where the contract or `f` has a `result`. -/
def callOf (C : Contract) (f : Name) : Except GhostError ((ECtx × Nat) × List RawStmt) :=
  Except.mapError (GhostError.mk (.code f)) do
    let some d := lookupBy f C.funs | throw s!"{f} is not a function of the contract"
    let slot n := if d.rets.length == 1 then "result" else s!"result_{n}"
    let taken := C.vars.map (·.1) ++ d.params.map (·.1)
    let rets ← d.rets.mapM fun (n, T) => match T with
      | .prim p => pure (if taken.contains (slot n) then slot n ++ "$" else slot n, p)
      | .ref _ => throw s!"{f} returns a reference: translate a block that calls it"
    return ((← d.paramCtx, 1), rets.map (fun (x, p) => .decl (.named p.toStr) x none) ++
      [.tupleAssign (rets.map fun r => some (.name r.1))
        (.call f (d.params.map fun p => .name p.1))])

/-- **The translation** of the block `ss`, read from the locals `st`, with the
ghost lines `own` of its own: the program the elaborator gives for `ss`, with
its ghost code and that of the functions it calls.  A function's ghost lines
are checked in its own call too, so none is ignored for not being called here;
where it has no such call (`callOf`), the program must hold each of them.
`call` as for `translateBlock`. -/
def GhostDecls.translate (G : GhostDecls) (C : Contract) (ss : List RawStmt)
    (st : ECtx × Nat) (own : List GhostLine := []) (call : Bool := false) :
    Except GhostError (Annotated C (ECtx.toNCtx st.1).ctx) := do
  let (r, left) ← G.translateBlock C ss st own call
  for (f, _) in G.funs.filter (!·.2.isEmpty) do
    match callOf C f with
    | .ok (st, ss) => discard <| G.translateBlock C ss st [] true
    | .error e =>
      if let some p := left.find? (·.fn == some f) then
        throw ⟨p.site, s!"no call of {f} is left in the elaborated block, and {e.msg}"⟩
  return r

/-- **The translation of a function**: its call (`callOf`), its body annotated. -/
def GhostDecls.translateFun (G : GhostDecls) (C : Contract) (f : Name) :
    Except GhostError ((st : ECtx × Nat) × Annotated C (ECtx.toNCtx st.1).ctx) := do
  let (st, ss) ← callOf C f
  return ⟨st, ← G.translate C ss st (call := true)⟩

end Solidity.GhostSpec
