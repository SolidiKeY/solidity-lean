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
open Semantics (structDef)

/-! ## Reading the solver's answer -/

/-- An S-expression as the solver prints it. -/
inductive SExp where
  | atom (s : String)
  | list (xs : List SExp)
  deriving Repr, Inhabited, BEq

/-- The double quote. -/
def quote : Char := Char.ofNat 34

/-- The tokens of an S-expression: parentheses, quoted strings, atoms. -/
def tokens (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  let mut inStr := false
  for c in s.toList do
    if inStr then
      cur := cur.push c
      if c == quote then inStr := false
    else if c == quote then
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

/-- An S-expression printed back. -/
partial def SExp.toString : SExp → String
  | .atom s => s
  | .list xs => "(" ++ " ".intercalate (xs.map SExp.toString) ++ ")"

/-- A step of an observed storage path: an index (its key term) or a member
(`s.f`). -/
inductive PSeg where
  | idx (key : SExp)
  | fld (name : String)
  deriving Inhabited

/-- A printed storage path read back: its root and steps, outermost first;
`none` for a path replay does not write (e.g. `next`, an uninterpreted step). -/
partial def SExp.path? : SExp → Option (String × List PSeg)
  | .list [.atom "proot", .atom r] =>
    if r.length ≥ 2 && r.startsWith "\"" && r.endsWith "\"" then some ((r.drop 1).dropRight 1, []) else none
  | .list [.atom "pidx", q, k] => do let (r, ss) ← q.path?; some (r, ss ++ [.idx k])
  | .list [.atom "pfld", q, .atom f] => do
    let (r, ss) ← q.path?
    if f.length ≥ 2 then some (r, ss ++ [.fld ((f.drop 1).dropRight 1)]) else none
  | _ => none

/-- The observations replay writes: each with its root and steps. -/
def Query.paths (q : Query) : List (Observation × String × List PSeg) :=
  q.obs.filterMap fun o => ((SExp.parse o.path).bind SExp.path?).map fun (r, ss) => (o, r, ss)

/-- The terms replay reads, in order: the opened quantifiers, each written
observation's keys and value, the transaction values. -/
def Query.terms (q : Query) : List String :=
  q.consts.map (·.2.2) ++
  q.paths.flatMap (fun (o, _, ss) =>
    ss.filterMap (fun | .idx k => some k.toString | .fld _ => none) ++ [o.value]) ++
  q.envs.map (·.2)

/-- The command asking for `q.terms`, or `none` where there is nothing to read. -/
def Query.getValue (q : Query) : Option String :=
  let ts := q.terms
  if ts.isEmpty then none else some s!"(get-value ({" ".intercalate ts}))"

/-! ## The candidate -/

variable {C : Contract}

/-- A value of a primitive type from the solver's integer: Booleans as
`0`/`1`, numbers range-checked. -/
def denote? : (p : PrimTy) → Int → Option p.Denote
  | .bool, n => some (n != 0 : Bool)
  | .uint, n => PrimTy.ofInt? .uint n
  | .int, n => PrimTy.ofInt? .int n

/-- A typed call value from the solver's integer. -/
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

/-- A storage observation the model fixes: the root, the steps (a key's
integer in decimal, a member as `s.f`), length or word, the integer. -/
structure Fixed where
  root : String
  steps : List String
  len : Bool
  value : Int
  deriving Inhabited

/-- What a model assigns, read for replay. -/
structure Assignment where
  /-- Parameters by name, as `Fml.peel` binds them. -/
  args : List (Var × Semantics.CallValue)
  /-- The starting storage observed. -/
  storage : List Fixed
  /-- Transaction values. -/
  envs : List (EnvKey × Int)
  /-- Every integer of the model: the domain quantifiers are tried on. -/
  ints : List Int
  deriving Inhabited

/-- The assignment a model's values (in `q.terms` order) give the leaf;
`none` where there are too few values. -/
def assignment? (leaf : Fml C []) (q : Query) (values : List Int) : Option Assignment := do
  let nc := q.consts.length
  let cvals := q.consts.zip (values.take nc)
  let mut rest := values.drop nc
  let mut storage : List Fixed := []
  for (o, r, ss) in q.paths do
    let mut steps : List String := []
    for s in ss do
      match s with
      | .fld f => steps := steps ++ [f]
      | .idx _ =>
        let k :: more := rest | none
        steps := steps ++ [toString k]; rest := more
    let v :: more := rest | none
    rest := more
    storage := storage ++ [{ root := r, steps, len := o.len, value := v }]
  let evals := q.envs.zip rest
  let args := (binderPositions leaf 0).filterMap fun (k, x, p) =>
    (cvals.find? fun ((j, p', _), _) => j == k && p' == p).bind fun (_, n) =>
      (callValue p n).map (x, ·)
  return { args, storage, envs := evals.map fun ((k, _), n) => (k, n), ints := values.eraseDups }

/-- Arrays longer than this are not written: the replay stays pending. -/
def maxLen : Nat := 64

instance {T : Ty} : Inhabited (SVal T) := ⟨SVal.dflt T⟩

/-- `n` elements, the `i`-th `f i`. -/
def vecOf {E : Ty} (f : Nat → SVal E) : (n : Nat) → Nat → SVec E n
  | 0, _ => .nil
  | n + 1, i => .cons (f i) (vecOf f n (i + 1))

/-- A struct's members, each `f` of its name and type. -/
def fieldsOf (f : Name → (T : Ty) → SVal T) : (fs : List (Name × Ty)) → SFields fs
  | [] => .nil
  | (g, T) :: fs => .cons (f g T) (fieldsOf f fs)

/-- **A storage value from the observations**, at the steps `pre` of a
root: a word where one is observed, an array of the observed length (at most
`maxLen`, else the default) with each element built, a mapping with an entry
per observed key whose value is not the default, a struct member by member.
Canonical: no shadow, mapping keys distinct, no default entry. -/
partial def buildVal (obs : List Fixed) (pre : List String) : (T : Ty) → SVal T
  | .prim p =>
    match (obs.find? fun o => !o.len && o.steps == pre).bind (denote? p ·.value) with
    | some v => .prim v
    | none => SVal.dflt _
  | .ref (.array E) =>
    let n := ((obs.find? fun o => o.len && o.steps == pre).map (·.value.toNat)).getD 0
    if h : n ≤ maxLen then
      .array (vecOf (fun i => buildVal obs (pre ++ [toString i]) E) n 0) .nil
        (Nat.lt_of_le_of_lt h (by decide))
    else SVal.dflt _
  | .ref (.fixed E n) =>
    if n ≤ maxLen then .fixed (vecOf (fun i => buildVal obs (pre ++ [toString i]) E) n 0)
    else SVal.dflt _
  | .ref (.mapping K V) =>
    let keys := (obs.filterMap fun o =>
      if o.steps.take pre.length == pre then o.steps[pre.length]? else none).eraseDups
    let entries := keys.filterMap fun k => do
      let kv ← denote? K (← k.toInt?)
      let v := buildVal obs (pre ++ [k]) V
      if v.beq (SVal.dflt V) then none else some (kv, v)
    .map (entries.foldr (fun (k, v) m => .cons k v m) .nil) (SVal.dflt V)
  | .ref (.struct s) => .struct (fieldsOf (fun f T => buildVal obs (pre ++ [s!"{s}.{f}"]) T) (structDef s))

/-- The storage of the observations: each root built (`buildVal`). -/
def buildStorage (obs : List Fixed) : (vs : List (Name × Ty)) → SFields vs
  | [] => .nil
  | (r, T) :: vs => .cons (buildVal (obs.filter (·.root == r)) [] T) (buildStorage obs vs)

/-- The typed start state of an assignment: the storage the model observed,
the model's transaction values (a `uint` each). -/
def Assignment.state (a : Assignment) : State C [] :=
  let base : State C [] := (({ st := buildStorage a.storage C.vars, args := [] } : Cand C)).tstate C
  let u (k : EnvKey) (d : PrimTy.uint.Denote) : PrimTy.uint.Denote :=
    ((a.envs.lookup k).bind (PrimTy.ofInt? .uint)).getD d
  { base with
    tx := { base.tx with msgSender := u .msgSender base.tx.msgSender, msgValue := u .msgValue base.tx.msgValue,
                         timestamp := u .timestamp base.tx.timestamp,
                         selfAddress := u .selfAddress base.tx.selfAddress }
    selfBalance := u .selfBalance base.selfBalance }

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
    ("storage", Json.arr (a.storage.map fun o =>
      Json.mkObj [("root", toJson o.root), ("steps", toJson o.steps),
        ("length", toJson o.len), ("value", toJson (toString o.value))]).toArray),
    ("transaction", Json.arr (a.envs.map fun (k, n) =>
      Json.mkObj [("key", toJson k.toStr), ("value", toJson (toString n))]).toArray)]

end Solidity.Tools.SmtRefute
