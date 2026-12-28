import Solidity.GhostSpec.Data
import Solidity.Calculus.GhostState.Syntax
import Solidity.Calculus.Lower
import Solidity.Syntax.Elab.Values

/-!
# Ghost expressions, resolved and typed

First the names (`GhostExpr.resolve`): each is a ghost variable or belongs to
a runtime read, a maximal runtime path such as `total` or `balances[a].x`,
which is left to the elaborator of the runtime language and only numbered
here.  What calls or writes is refused.  Then the types (`Res.elab`), against
the reads as that elaborator typed them.

Arithmetic and order of ghost code are at the mathematical `int`: a `uint` or an
`int256` is converted where an `int` is expected, and nothing converts back.
Inside a runtime read (`balances[a + 1]`) they are the runtime's, and a read
with no value there, or past an array's end, is the default (`Read.eval`).
-/

namespace Solidity.GhostSpec

open Solidity.GhostState

/-- A ghost expression, its names resolved: `read i` is the `i`th runtime read. -/
inductive Res where
  | num (n : Nat)
  | bool (b : Bool)
  | var (x : String)
  | read (i : Nat)
  | empty
  | app1 (f : GhostFn1) (a : Res)
  | app2 (f : GhostFn2) (a b : Res)
  | app3 (f : GhostFn3) (a b c : Res)
  deriving Repr, Inhabited

/-- The ghost variables a line can name, and those of its function that are
declared elsewhere. -/
structure GhostNames where
  visible : List String
  hidden : List String := []

def GhostNames.mem (g : GhostNames) (x : String) : Bool :=
  g.visible.contains x || g.hidden.contains x

abbrev ResolveM := StateT (List RawExpr) (Except String)

/-- What no ghost expression holds: a call, or an effect. -/
def effect? : RawExpr → Option String
  | .call f _ | .named f _ _ => some s!"ghost code cannot call: {f}(…)"
  | .newArr .. => some "ghost code cannot allocate: new"
  | .incDec .. | .assign .. | .opAssign .. =>
    some "ghost code cannot write inside an expression"
  | .tuple _ => some "a tuple has no ghost form: write a pair"
  | _ => none

private def addRead (g : GhostNames) (e : RawExpr) : ResolveM Res := do
  if e.any fun e => (effect? e).isSome then
    throw "ghost code cannot call or write inside a runtime read"
  if e.names.any g.mem then throw s!"{e.toStr}: a runtime path that depends on a ghost variable"
  let rs ← get
  set (rs ++ [e])
  pure (.read rs.length)

/-- A Solidity expression in ghost code. -/
def resolveRaw (g : GhostNames) : RawExpr → ResolveM Res
  | .num n => pure (.num n)
  | .bool b => pure (.bool b)
  | .name x =>
    if g.visible.contains x then pure (.var x)
    else if g.hidden.contains x then throw s!"the ghost variable {x} is not in scope here"
    else addRead g (.name x)
  | .binop op a b => do pure (.app2 (.bin op) (← resolveRaw g a) (← resolveRaw g b))
  | .unop .not a => do pure (.app3 .ite (← resolveRaw g a) (.bool false) (.bool true))
  | .unop .neg a => do pure (.app2 (.bin .sub) (.num 0) (← resolveRaw g a))
  | .unop op _ => throw s!"the operator {op.sym} has no ghost form"
  | .ternary c a b => do
    pure (.app3 .ite (← resolveRaw g c) (← resolveRaw g a) (← resolveRaw g b))
  | .index e k => do
    if e.names.any g.mem then pure (.app2 .at (← resolveRaw g e) (← resolveRaw g k))
    else addRead g (.index e k)
  | .field e f => do
    if e.names.any g.mem then
      if f == "length" then pure (.app1 .len (← resolveRaw g e))
      else throw s!"a ghost value has no member {f}"
    else addRead g (.field e f)
  | .env k => addRead g (.env k)
  | e => throw ((effect? e).getD "an expression with no ghost form")

def GhostExpr.resolve (g : GhostNames) : GhostExpr → ResolveM Res
  | .raw e => resolveRaw g e
  | .empty => pure .empty
  | .app1 f a => do pure (.app1 f (← a.resolve g))
  | .app2 f a b => do pure (.app2 f (← a.resolve g) (← b.resolve g))
  | .app3 f a b c => do pure (.app3 f (← a.resolve g) (← b.resolve g) (← c.resolve g))

/-! ## Types -/

def showTy : GTy → String
  | .val p => p.toStr
  | .int => "ghost int"
  | .seq T => s!"seq<{showTy T}>"
  | .map K T => s!"map<{K.toStr}, {showTy T}>"
  | .pair S T => s!"pair<{showTy S}, {showTy T}>"

/-- The type of the core that a ghost type as written names. -/
def GhostTy.elab (C : Contract) : GhostTy → Except String GTy
  | .int => pure .int
  | .ty T => return .val (← prim T)
  | .seq T => return .seq (← T.elab C)
  | .map K T => return .map (← prim K) (← T.elab C)
  | .pair S T => return .pair (← S.elab C) (← T.elab C)
where
  prim (T : RawTy) : Except String PrimTy := do
    match ← elabTyW C T with
    -- an `address` and an enum are a `uint`; a width is not kept
    | (.prim p, ws) =>
      if ws.all fun w => w.1 == "#address" || w.1 == "#enum" then pure p
      else throw s!"{T.toStr} has no ghost type: only full-width types have one"
    | (.ref _, _) => throw s!"{T.toStr} has no ghost type: it is a reference type"

variable {C : Contract} {Γ : Ctx} {F Δ : GCtx}

/-- The ghost variable `x` among `ns`, the names of `Δ`. -/
def findIdx (x : String) : List String → (Δ : GCtx) → Option ((T : GTy) × GIdx Δ T)
  | n :: ns, T :: Δ =>
    if n = x then some ⟨T, .here⟩ else (findIdx x ns Δ).map fun ⟨S, i⟩ => ⟨S, .there i⟩
  | _, _ => none

/-- What a ghost expression is typed against: the names of the ghost fields
and locals, and the runtime reads. -/
structure Scope (C : Contract) (Γ : Ctx) where
  fields : List String
  locals : List String
  reads : List ((p : PrimTy) × Val C Γ p)

def Scope.var (sc : Scope C Γ) (x : String) : Except String ((T : GTy) × GVar F Δ T) :=
  match findIdx x sc.locals Δ, findIdx x sc.fields F with
  | some ⟨T, i⟩, _ => pure ⟨T, .local i⟩
  | none, some ⟨T, i⟩ => pure ⟨T, .field i⟩
  | none, none => throw s!"the ghost variable {x} is not in scope here"

/-- A ghost expression with its type. -/
abbrev Typed (C : Contract) (Γ : Ctx) (F Δ : GCtx) := (T : GTy) × GExp (Read C Γ) F Δ T

/-- `e` at the type `T`, a number converted to the `int` it is. -/
def Typed.fit (T : GTy) (e : Typed C Γ F Δ) : Except String (GExp (Read C Γ) F Δ T) :=
  if h : e.1 = T then pure (h ▸ e.2)
  else match T, e with
    | .int, ⟨.val .uint, a⟩ | .int, ⟨.val .int, a⟩ => pure (.toInt a)
    | T, e => throw s!"a {showTy e.1} where a {showTy T} is expected"

private abbrev tt : GExp (Read C Γ) F Δ (.val .bool) := .lit (p := .bool) true
private abbrev ff : GExp (Read C Γ) F Δ (.val .bool) := .lit (p := .bool) false

/-- An operator on ghost values. -/
def elabBin (op : BinOp) (a b : Typed C Γ F Δ) : Except String (Typed C Γ F Δ) := do
  let arith (o : GOp) := do pure ⟨.int, .op o (← a.fit .int) (← b.fit .int)⟩
  let eq : Except String (GExp (Read C Γ) F Δ (.val .bool)) :=
    match a, b with
    | ⟨.val p, x⟩, ⟨.val q, y⟩ =>
      if h : q = p then pure (.beq x (h ▸ y)) else throw s!"a {q.toStr} compared to a {p.toStr}"
    | a, b => do
      let x ← a.fit .int
      let y ← b.fit .int
      pure (.ite (.le x y) (.le y x) ff)
  match op with
  | .add => arith .add
  | .sub => arith .sub
  | .mul => arith .mul
  | .le => pure ⟨_, .le (← a.fit .int) (← b.fit .int)⟩
  | .ge => pure ⟨_, .le (← b.fit .int) (← a.fit .int)⟩
  | .lt => pure ⟨_, .ite (.le (← b.fit .int) (← a.fit .int)) ff tt⟩
  | .gt => pure ⟨_, .ite (.le (← a.fit .int) (← b.fit .int)) ff tt⟩
  | .eqB => pure ⟨_, ← eq⟩
  | .neB => pure ⟨_, .ite (← eq) ff tt⟩
  | .and => pure ⟨_, .ite (← a.fit (.val .bool)) (← b.fit (.val .bool)) ff⟩
  | .or => pure ⟨_, .ite (← a.fit (.val .bool)) tt (← b.fit (.val .bool))⟩
  | op => throw s!"the operator {op.sym} has no ghost form"

/-- The type of a ghost expression; `want` is the type it stands at, which a
number, `[]` and a constant map take theirs from. -/
def Res.elab (sc : Scope C Γ) : Option GTy → Res → Except String (Typed C Γ F Δ)
  | some (.val p), .num n =>
    if h : p.inRange n = true then pure ⟨_, .lit (PrimTy.ofLit p n h)⟩
    else throw s!"the literal {n} where a {p.toStr} is expected"
  | _, .num n => pure ⟨.int, .num n⟩
  | _, .bool b => pure ⟨.val .bool, .lit (p := .bool) b⟩
  | _, .var x => return ⟨_, .var (← sc.var x).2⟩
  | _, .read i =>
    match sc.reads[i]? with
    | some ⟨_, v⟩ => pure ⟨_, .read (.val v.lower)⟩
    | none => throw "internal: a runtime read was lost"
  | some (.seq T), .empty => pure ⟨.seq T, .empty⟩
  | _, .empty => throw "[] stands where no sequence is expected"
  | _, .app1 .len a => do
    match ← a.elab sc none with
    | ⟨.seq _, s⟩ => pure ⟨_, .len s⟩
    | ⟨T, _⟩ => throw s!"the length of a {showTy T}"
  | _, .app1 .sum a => do pure ⟨_, .sum (← (← a.elab sc (some (.seq .int))).fit _)⟩
  | some (.map K T), .app1 .const a => do
    pure ⟨.map K T, .const (← (← a.elab sc (some T)).fit T)⟩
  | _, .app1 .const _ => throw "a constant map stands where no map is expected"
  | _, .app1 .fst a => do
    match ← a.elab sc none with
    | ⟨.pair _ _, p⟩ => pure ⟨_, .fst p⟩
    | ⟨T, _⟩ => throw s!"the first part of a {showTy T}"
  | _, .app1 .snd a => do
    match ← a.elab sc none with
    | ⟨.pair _ _, p⟩ => pure ⟨_, .snd p⟩
    | ⟨T, _⟩ => throw s!"the second part of a {showTy T}"
  | want, .app2 .snoc s a => do
    match ← s.elab sc want with
    | ⟨.seq T, s⟩ => pure ⟨_, .snoc s (← (← a.elab sc (some T)).fit T)⟩
    | ⟨T, _⟩ => throw s!"an element appended to a {showTy T}"
  | _, .app2 .at s i => do
    match ← s.elab sc none with
    | ⟨.seq _, s⟩ => pure ⟨_, .at s (← (← i.elab sc (some .int)).fit .int)⟩
    | ⟨.map K _, m⟩ => pure ⟨_, .select m (← (← i.elab sc (some (.val K))).fit _)⟩
    | ⟨T, _⟩ => throw s!"a {showTy T} is indexed"
  | some (.pair S T), .app2 .pair a b => do
    pure ⟨.pair S T, .mk (← (← a.elab sc (some S)).fit S) (← (← b.elab sc (some T)).fit T)⟩
  | _, .app2 .pair a b => do pure ⟨_, .mk (← a.elab sc none).2 (← b.elab sc none).2⟩
  | _, .app2 (.bin op) a b => do elabBin op (← a.elab sc none) (← b.elab sc none)
  | want, .app3 .ite c a b => do
    let c ← (← c.elab sc (some (.val .bool))).fit (.val .bool)
    let a ← a.elab sc want
    let T := want.getD a.1
    pure ⟨T, .ite c (← a.fit T) (← (← b.elab sc (some T)).fit T)⟩
  | want, .app3 .store m k a => do
    match ← m.elab sc want with
    | ⟨.map K T, m⟩ =>
      pure ⟨_, .store m (← (← k.elab sc (some (.val K))).fit _) (← (← a.elab sc (some T)).fit T)⟩
    | ⟨T, _⟩ => throw s!"an entry of a {showTy T} is set"

/-- A ghost line, its names and its declared type resolved. -/
inductive ResCmd where
  | decl (T : GTy) (x : String) (init : Option Res)
  | set (x : String) (e : Res)
  deriving Repr, Inhabited

/-- The ghost statement a line is, with the names of the locals after it. -/
def ResCmd.elab (sc : Scope C Γ) :
    ResCmd → Except String ((Δ' : GCtx) × List String × GhostStmt (Read C Γ) F Δ Δ')
  | .decl T x init => do
    let e ← init.mapM fun e => do (← e.elab sc (some T)).fit T
    pure ⟨T :: Δ, x :: sc.locals, .decl T (.user x) e⟩
  | .set x e => do
    let ⟨T, v⟩ ← sc.var x
    pure ⟨Δ, sc.locals, .set v (← (← e.elab sc (some T)).fit T)⟩

end Solidity.GhostSpec
