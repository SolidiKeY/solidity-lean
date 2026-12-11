import Solidity.Tools.SmtRefute.Leaf

/-!
# Replaying a solver model on the interpreter

A `sat` answer to a leaf's query (`Tools/SmtRefute/Leaf.lean`) is read back
(`(get-value …)`) and turned into a typed candidate: the opened quantifiers
that are the obligation's leading parameters bound to the model's values, the
observed root state variables of value type written, the transaction values
read set. The candidate is then run by the interpreter on the original
obligation (`Fml.eval3Peel`, the typed run with fuel; quantifiers tried on the
pool of the model's integers). Only `ff` is a refutation
(`Fml.not_valid_of_eval3Peel`); anything else stays pending. The solver is never
trusted: its model is a hint the interpreter confirms or ignores.
-/

open Lean

namespace Solidity.Tools.SmtRefute
open Semantics (lookupBy)

/-! ## Reading the solver's answer -/

/-- An S-expression as the solver prints it. -/
inductive SExp where
  | atom (s : String)
  | list (xs : List SExp)
  deriving Repr, Inhabited, BEq

/-- The tokens of an S-expression: parentheses, quoted strings, atoms. -/
def tokens (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  let mut inStr := false
  for c in s.toList do
    if inStr then
      cur := cur.push c
      if c == '"' then inStr := false
    else if c == '"' then
      cur := cur.push c; inStr := true
    else if c == '(' || c == ')' then
      if !cur.isEmpty then out := out.push cur; cur := ""
      out := out.push (String.singleton c)
    else if c.isWhitespace then
      if !cur.isEmpty then out := out.push cur; cur := ""
    else cur := cur.push c
  if !cur.isEmpty then out := out.push cur
  return out.toList

/-- One S-expression from the tokens, and the tokens left. -/
partial def parseTokens : List String → Option (SExp × List String)
  | "(" :: rest =>
    let rec items (acc : Array SExp) : List String → Option (SExp × List String)
      | ")" :: rest => some (.list acc.toList, rest)
      | [] => none
      | ts => do
        let (e, ts) ← parseTokens ts
        items (acc.push e) ts
    items #[] rest
  | ")" :: _ => none
  | t :: rest => some (.atom t, rest)
  | [] => none

/-- An S-expression, the whole string. -/
def SExp.parse (s : String) : Option SExp := do
  let (e, rest) ← parseTokens (tokens s)
  if rest.isEmpty then some e else none

/-- A solver value as an integer: a numeral, `(- n)`, or a Boolean as `1`/`0`. -/
def SExp.int? : SExp → Option Int
  | .atom "true" => some 1
  | .atom "false" => some 0
  | .atom s => s.toNat?.map Int.ofNat
  | .list [.atom "-", .atom s] => s.toNat?.map fun n => -(n : Int)
  | _ => none

/-- The values of a `(get-value (t₁ … tₙ))` answer, in order; `none` where the
answer is not `((t₁ v₁) … (tₙ vₙ))` with integer or Boolean values. -/
def getValues (answer : String) : Option (List Int) := do
  let .list pairs ← SExp.parse answer | none
  pairs.mapM fun
    | .list [_, v] => v.int?
    | _ => none

/-- The `(get-value …)` command for the terms replay reads. -/
def Query.terms (q : Query) : List String :=
  q.consts.map (·.2.2) ++ q.roots.map (·.2.2) ++ q.envs.map (·.2)

/-- The command asking for `q.terms`, or `none` where there is nothing to read. -/
def Query.getValue (q : Query) : Option String :=
  if q.terms.isEmpty then none else some s!"(get-value ({" ".intercalate q.terms}))"

/-! ## The candidate -/

variable {C : Contract}

/-- A typed value from the solver's integer: Booleans as `0`/`1`, numbers
range-checked. -/
def callValue (p : PrimTy) (n : Int) : Option Semantics.CallValue :=
  match p with
  | .bool => some (.bool (n != 0))
  | .uint => (PrimTy.ofInt? .uint n).map .uint
  | .int => (PrimTy.ofInt? .int n).map .int

/-- The positions of a closed formula's leading binders of value type, as
`Fml.toLS` numbers them (every binder takes the next position). -/
def binderPositions : {Γ : Ctx} → Fml C Γ → Nat → List (Nat × Var × PrimTy)
  | _, .all x p φ, k => (k, x, p) :: binderPositions φ (k + 1)
  | _, .bind _ x (.val p) φ, k => (k, x, p) :: binderPositions φ (k + 1)
  | _, .bind _ _ _ φ, k => binderPositions φ (k + 1)
  | _, _, _ => []

/-- What a model assigns, read for replay. -/
structure Assignment where
  /-- Parameters by name, as `Fml.peel` binds them. -/
  args : List (Var × Semantics.CallValue)
  /-- Root state variables of value type. -/
  roots : List (String × Semantics.CallValue)
  /-- Transaction values. -/
  envs : List (EnvKey × Int)
  /-- Every integer of the model: the domain quantifiers are tried on. -/
  ints : List Int
  deriving Inhabited

/-- The assignment a model's values (in `q.terms` order) give the leaf. -/
def assignment (leaf : Fml C []) (q : Query) (values : List Int) : Assignment :=
  let nc := q.consts.length
  let nr := q.roots.length
  let cvals := q.consts.zip (values.take nc)
  let rvals := q.roots.zip ((values.drop nc).take nr)
  let evals := q.envs.zip (values.drop (nc + nr))
  let args := (binderPositions leaf 0).filterMap fun (k, x, p) =>
    (cvals.find? fun ((j, p', _), _) => j == k && p' == p).bind fun (_, n) =>
      (callValue p n).map (x, ·)
  let roots := rvals.filterMap fun ((r, p, _), n) => (callValue p n).map (r, ·)
  { args, roots, envs := evals.map fun ((k, _), n) => (k, n), ints := values.eraseDups }

/-- `σ` with the root `r`, of value type, set to `v`; unchanged where `r` is no
such root or `v` not of its type (`Tools/Run.lean`'s `State.withRoot`). -/
def withRoot (σ : State C []) (r : Name) (v : Semantics.CallValue) : State C [] :=
  match h : lookupBy r C.vars with
  | some (.prim p) => match v.as? p with
    | some y => { σ with storage := SFields.set (σ.storage : SFields C.vars) h (.prim y) }
    | none => σ
  | _ => σ

/-- The typed start state of an assignment: the default storage with the
model's roots, the model's transaction values (a `uint` each). -/
def Assignment.state (a : Assignment) : State C [] :=
  let base : State C [] := (({ st := Storage.init C, args := [] } : Cand C)).tstate C
  let σ := a.roots.foldl (fun σ (r, v) => withRoot σ r v) base
  let u (k : EnvKey) (d : PrimTy.uint.Denote) : PrimTy.uint.Denote :=
    ((a.envs.lookup k).bind (PrimTy.ofInt? .uint)).getD d
  { σ with
    tx := { σ.tx with msgSender := u .msgSender σ.tx.msgSender, msgValue := u .msgValue σ.tx.msgValue,
                      timestamp := u .timestamp σ.tx.timestamp, selfAddress := u .selfAddress σ.tx.selfAddress }
    selfBalance := u .selfBalance σ.selfBalance }

/-- **The replay**: the obligation evaluated by the interpreter at the
assignment's state, its parameters bound to the assignment's arguments.
`ff` refutes the obligation (`Fml.not_valid_of_eval3Peel`). -/
def Assignment.replay (a : Assignment) (φ : Fml C []) : Tri :=
  Fml.eval3Peel (poolDom (a.args.filterMap (·.2.num?) ++ a.ints)) a.args a.state φ

/-- A refutation confirmed by replay refutes the obligation: the interpreter,
not the solver, is what is trusted. -/
theorem Assignment.not_valid_of_replay (a : Assignment) {φ : Fml C []}
    (h : a.replay φ = .ff) : ¬ Fml.Valid φ :=
  Fml.not_valid_of_eval3Peel _ _ h

/-- The witness reported for a confirmed refutation. -/
def Assignment.json (a : Assignment) : Json :=
  let val : Semantics.CallValue → Json
    | .bool b => toJson b
    | .uint n => toJson (toString n.1)
    | .int n => toJson (toString n.1)
  let name : Var → String
    | .user s => s
    | .fresh b k => s!"{b}{k}"
  Json.mkObj [
    ("kind", toJson "smt-model-replay"),
    ("certified", toJson false),
    ("arguments", Json.arr (a.args.map fun (x, v) =>
      Json.mkObj [("modelName", toJson (name x)), ("value", val v)]).toArray),
    ("storage", Json.arr (a.roots.map fun (r, v) =>
      Json.mkObj [("root", toJson r), ("value", val v)]).toArray),
    ("transaction", Json.arr (a.envs.map fun (k, n) =>
      Json.mkObj [("key", toJson k.toStr), ("value", toJson (toString n))]).toArray)]

end Solidity.Tools.SmtRefute
