import Solidity.PredicateSpec.Data
import Solidity.Calculus.SpecPredicates.Syntax
import Solidity.Calculus.SurfaceSpec

/-!
# Predicates and clauses, translated

`Clause.form` gives a clause the `Form` of `Calculus/SpecPredicates/`, its
`SpecExpr` parts by today's compiler (`SpecExpr.fml`, `SpecExpr.term`), its
calls closed.  `translate` does so for a list of declarations in any order,
callees first, and refuses one with a cycle.
-/

namespace Solidity.PredicateSpec

open Solidity.SpecPred
open Solidity.LabelledOld (Label)

variable {C : Contract}

/-- The names in scope with the snapshots of `L` on top. -/
def snapScope (L : Label) (Γ : NCtx) : NCtx := (L.vars.2, .oldNet) :: (L.vars.1, .old) :: Γ

/-- The scope of a body: its parameters, and today's `\old` in two states. -/
def Kind.scope : Kind → NCtx → NCtx
  | .one, Γ => Γ
  | .two, Γ => snapScope .entry Γ

def paramScope (ps : List (String × PrimTy)) : NCtx := ps.map fun x => (.ofName x.1, .val x.2)

def PredDecl.scope (d : PredDecl) : NCtx := d.kind.scope (paramScope d.params)

/-- A declaration and what it translates to. -/
structure Entry (C : Contract) where
  decl : PredDecl
  pred : Pred C decl.scope.ctx

/-- The predicates translated, each after those it calls, newest first. -/
abbrev Env (C : Contract) := List (Entry C)

def Env.find (E : Env C) (P : String) : Option (Entry C) := List.find? (·.decl.name == P) E

/-- A core formula as a specification: one without programs and updates. -/
def ofFml : {Γ : Ctx} → Fml C Γ → Except SpecError (Form C Γ)
  | _, .tt => .ok .tt
  | _, .eq a b => .ok (.eq a b)
  | _, .wellFormed s => .ok (.wellFormed s)
  | _, .not φ => do let φ ← ofFml φ; .ok (.not φ)
  | _, .and φ ψ => do let φ ← ofFml φ; let ψ ← ofFml ψ; .ok (.and φ ψ)
  | _, .imp φ ψ => do let φ ← ofFml φ; let ψ ← ofFml ψ; .ok (.imp φ ψ)
  | _, .all x p φ => do let φ ← ofFml φ; .ok (.all x p φ)
  | _, _ => .error (.expr "not a first-order formula")

/-- What the compiler of `SpecExpr` answers. -/
def lift {α : Type} (r : Except String α) : Except SpecError α := r.mapError .expr

/-- Where the snapshots of `L` are, in a scope that has two states. -/
def snap (sc : SpecCtx C) (Γ : NCtx) (L : Label) :
    Except SpecError (Idx Γ.ctx .old × Idx Γ.ctx .oldNet) :=
  if sc.ensures then
    match Γ.findAny L.vars.1, Γ.findAny L.vars.2 with
    | .ok ⟨.old, i⟩, .ok ⟨.oldNet, j⟩ => .ok (i, j)
    | _, _ => .error (.unknownLabel L)
  else .error (.noStates L)

/-- A clause read at `L`: today's `SpecCtx.old`, at the snapshots of `L`. -/
def _root_.Solidity.SpecCtx.at (sc : SpecCtx C) (L : Label) : SpecCtx C :=
  { sc with storage := .pvS L.vars.1, ensures := false, ledger := some L.vars.2, «memory» := none }

/-- The arguments `es` for the parameters `ps` of `P`. -/
def bindParams (sc : SpecCtx C) (Γ : NCtx) (P : String) : (ps : List (String × PrimTy)) →
    List SpecExpr → Except SpecError (ArgList C Γ.ctx (paramScope ps).ctx)
  | [], [] => .ok .nil
  | (x, p) :: ps, e :: es => do
    let (q, t) ← (e.term C sc).mapError (.argument P x)
    unless q = .prim p ∨ e.isNum ∧ p ≠ .bool do
      .error (.argument P x s!"a {q.toStr} where a {p.toStr} is expected")
    let t ← (t.check (.val p) Γ).mapError (.argument P x)
    let as ← bindParams sc Γ P ps es
    .ok (.cons (.val t) as)
  | ps, es => .error (.arity P ps.length es.length)

/-- The snapshots a two-state body reads, in front of its arguments. -/
def bindKind (sc : SpecCtx C) (Γ : NCtx) (P : String) {Δ : NCtx} (as : ArgList C Γ.ctx Δ.ctx) :
    (k : Kind) → Except SpecError (ArgList C Γ.ctx (k.scope Δ).ctx)
  | .one => .ok as
  | .two => match snap sc Γ .entry with
    | .ok (s, n) => .ok (.cons (.oldNet n) (.cons (.store (.pvS s)) as))
    | .error _ => .error (.oneState P)

/-- The ledger a clause reads. -/
def bindNet (sc : SpecCtx C) (Γ : NCtx) : Except SpecError (Arg C Γ.ctx .oldNet) :=
  match sc.ledger with
  | none => .ok .net
  | some x => match Γ.findAny x with
    | .ok ⟨.oldNet, n⟩ => .ok (.oldNet n)
    | _ => .error (.expr s!"{x.text} is no ledger in scope")

/-- What a call binds: the state its clause reads, and its arguments. -/
def bindCall (sc : SpecCtx C) (Γ : NCtx) (d : PredDecl) (es : List SpecExpr) :
    Except SpecError (Binding C Γ.ctx d.scope.ctx) := do
  unless d.params.length = es.length do .error (.arity d.name d.params.length es.length)
  let as ← bindParams sc Γ d.name d.params es
  let as ← bindKind sc Γ d.name as d.kind
  let st ← lift (sc.storage.check .st Γ)
  let n ← bindNet sc Γ
  .ok ⟨st, n, as⟩

/-- The scope as it is, with `a` for one more local on top. -/
def bindLet {Γ : Ctx} {t : LTy} (a : Arg C Γ t) : Binding C Γ (t :: Γ) := { args := .cons a (.vars Γ) }

/-- The scope as it is, with the snapshots at `s` and `n` for `\old`'s. -/
def bindOlds {Γ : Ctx} (s : Idx Γ .old) (n : Idx Γ .oldNet) : Binding C Γ (Olds ++ Γ) :=
  { args := .cons (.oldNet n) (.cons (.store (.pvS s)) (.vars Γ)) }

/-- **A clause translated**, its calls closed: `sc` says what `SpecExpr`
reads, as today, and `Γ` the locals and snapshots in scope. -/
def Clause.form (E : Env C) : (sc : SpecCtx C) → (Γ : NCtx) → Clause →
    Except SpecError (Form C Γ.ctx)
  | sc, Γ, .expr e => do
    let φ ← lift (e.fml C sc)
    let φ ← lift (φ Γ)
    ofFml φ
  | sc, Γ, .call P es => match E.find P with
    | none => .error (.unknownPredicate P)
    | some a => do
      let θ ← bindCall sc Γ a.decl es
      .ok (a.pred.call θ)
  | sc, Γ, .readAt x L e φ => if reservedSpecName x then .error (.badName x) else do
    let _ ← snap sc Γ L
    let (q, t) ← lift (e.term C (sc.at L))
    match q with
    | .kint => .error (.expr s!"{x} is a ledger entry: read it with `since`")
    | .prim p => do
      let t ← lift (t.check (.val p) Γ)
      let ψ ← φ.form E { sc with locals := (x, p) :: sc.locals } ((.ofName x, .val p) :: Γ)
      .ok (ψ.inst (bindLet (.val t)))
  | sc, Γ, .old L φ => do
    let _ ← snap sc Γ L
    φ.form E (sc.at L) Γ
  | sc, Γ, .since L φ => do
    let (s, n) ← snap sc Γ L
    let ψ ← φ.form E sc (snapScope .entry Γ)
    .ok (ψ.inst (bindOlds s n))
  | sc, Γ, .not φ => do
    let φ ← φ.form E sc Γ
    .ok (.not φ)
  | sc, Γ, .and φ ψ => do
    let φ ← φ.form E sc Γ
    let ψ ← ψ.form E sc Γ
    .ok (.and φ ψ)
  | sc, Γ, .imp φ ψ => do
    let φ ← φ.form E sc Γ
    let ψ ← ψ.form E sc Γ
    .ok (.imp φ ψ)
  | sc, Γ, .all p x φ => if reservedSpecName x then .error (.badName x) else do
    let φ ← φ.form E { sc with locals := (x, p) :: sc.locals } ((.ofName x, .val p) :: Γ)
    .ok (.all (.ofName x) p φ)

/-! ## Declarations -/

/-- What a body reads: the storage, its parameters, `\old` in two states. -/
def PredDecl.ctx (d : PredDecl) : SpecCtx C :=
  { storage := .storage, ensures := d.kind = .two, locals := d.params, result := none }

/-- The first name that is there twice. -/
def firstDup : List String → Option String
  | [] => none
  | x :: xs => if x ∈ xs then some x else firstDup xs

/-- A declaration translated, the predicates it calls in `E`. -/
def PredDecl.translate (E : Env C) (d : PredDecl) : Except SpecError (Entry C) :=
  match firstDup (d.params.map (·.1)), d.params.find? (reservedSpecName ·.1) with
  | some x, _ | _, some (x, _) => .error (.badName x)
  | _, _ => do
    let φ ← d.body.form E d.ctx d.scope
    .ok ⟨d, d.name, φ⟩

/-- The predicate of `rest` that `d` calls first. -/
def nextCall (rest : List PredDecl) (d : PredDecl) : Option PredDecl :=
  d.body.calls.findSome? fun Q => rest.find? (·.name == Q)

/-- The calls from `d` until one comes back, where each of `rest` calls one of `rest`. -/
def cycleFrom (rest : List PredDecl) : Nat → PredDecl → List String → List String
  | 0, _, seen => seen.reverse
  | n + 1, d, seen =>
    if d.name ∈ seen then d.name :: (seen.takeWhile (· != d.name)).reverse ++ [d.name]
    else match nextCall rest d with
      | none => (d.name :: seen).reverse
      | some d' => cycleFrom rest n d' (d.name :: seen)

/-- The declarations `rest` translated on top of `E`, first one that calls
none of `rest`. -/
def build : Nat → (rest : List PredDecl) → Env C → Except SpecError (Env C)
  | _, [], E => .ok E
  | 0, d :: _, _ => .error (.recursive [d.name])
  | n + 1, d₀ :: ds, E =>
    match (d₀ :: ds).find? fun d => (nextCall (d₀ :: ds) d).isNone with
    | none => .error (.recursive (cycleFrom (d₀ :: ds) (ds.length + 2) d₀ []))
    | some d =>
      if (E.find d.name).isSome then .error (.duplicate d.name) else
      match d.translate E with
      | .error e => .error (.inPredicate d.name e)
      | .ok a => build n ((d₀ :: ds).eraseP fun d => (nextCall (d₀ :: ds) d).isNone) (a :: E)

/-- **The declarations of a contract, translated**, in any order. -/
def translate (C : Contract) (ds : List PredDecl) : Except SpecError (Env C) :=
  match firstDup (ds.map (·.name)) with
  | some P => .error (.duplicate P)
  | none => build ds.length ds []

end Solidity.PredicateSpec
