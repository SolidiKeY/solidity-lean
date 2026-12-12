import Solidity.Frontend.Problems
import Solidity.Frontend.SolcJson.YulMetadata
import Solidity.Frontend.ExecutableAst.Shared.Compose
import Solidity.Frontend.ExecutableAst.Shared.Intrinsic
import Solidity.Tools.Counterexample
import Solidity.Tools.Run
import Solidity.Hashes

/-!
# Source-positioned trace states of a refuted function

`traceString` (JSON in, JSON out) is the producer `vscode/src/trace-presentation.cjs`
has none of. Input, one object:

* `binding`: the caller's `{uri, version, sourceHash, session, requestId}`;
* `source`: the document text the binding names;
* `request`: the request `DirectRuntime.check` accepts (`contract`, and `function`
  or `sourceId` selecting exactly one function);
* `counterexample`: the `counterexample` of that function's `refuted` row
  (kind `model-state`), or `null`/absent when the row is not `refuted`.

Output: `null` when there is no counterexample; `{"gap": reason}` on a refusal;
otherwise `{"binding": …, "items": [{"assumption", "position": {"line", "character"}}]}`.

* **Binding.** `binding.sourceHash` must be the SHA-256 of `source` (as
  `trace-presentation.cjs` computes it), else the request is refused. The binding
  is written back as the caller's own text (`rawMember`): Lean's `Json` sorts
  object keys, and `validate()` compares `JSON.stringify` of the two bindings.
* **Replay.** The entry state is rebuilt from the counterexample (arguments,
  transaction, ledger, funds, storage; the storage text must print back
  unchanged). The obligation the direct check builds must evaluate to `ff` there
  (`Fml.eval3Peel`), else the request is refused. Statement `k` of the body starts
  from the state the interpreter (`Prog.runF`) ends in on statements `0 … k-1`,
  read by the frontend's own reader and elaborated by its own builder
  pieces (`lowerBodyLoops`, `elabProgAtS.go`, as `Shared.assertionObligation`
  runs them, without its renaming of locals, so the state keeps the source's
  names). A prefix that halts ends the trace.
* **Position.** The statement node's `src` byte offset in `source`, as a UTF-16
  line and character. Nothing else supplies a position.
* **Assumption.** `assume 3 == x && 4 == r;`, value first as `normalize()` reads
  it (shown as `x == 3, r == 4`; copied as written): the value parameters and locals in
  declaration order, then the value state variables no parameter shadows; `assume true;`
  when there are none. Reference locals and roots are not printed.

Limits (never guessed around): only the body's top-level statements have items
(`RawStmt` carries no source range, so a nested statement cannot be paired with
its state); the trace stops after the first statement holding a `return`, since
what runs after it is not decided by a prefix; reference parameters are refused
by the builder; a local that redeclares a state variable's or an outer local's
name is refused by the elaborator (the direct check renames locals apart, which
would lose the source's names); a replay that runs out of the loop bound
(`loopFuel`) is refused; the state a failing postcondition is read in, after the
last statement, has no item. Not checked here: that `request.contract` is the compiler's
AST of `source` (only each range's bounds are); the caller's adapter owns that.
-/

namespace Solidity.Tools.PositionedTrace

open Lean Solidity.Frontend Solidity.Frontend.ExecutableAst.Shared

/-! ## The caller's binding -/

private def hexByte (n : Nat) : String :=
  let digit (d : Nat) : Char := "0123456789abcdef".toList.getD d '0'
  String.mk [digit (n / 16 % 16), digit (n % 16)]

/-- SHA-256 of the UTF-8 bytes of `text`, in lowercase hex. -/
def sourceHash (text : String) : String :=
  String.join ((Hashes.sha256 (text.toUTF8.data.toList.map UInt8.toNat)).map hexByte)

/-- The characters after the JSON value at the head of the list: `depth`
counts its open brackets, `quoted` says the head is inside a string. The text
is known to parse, so the walk only has to find where the value ends. -/
private def afterValue : Nat → Bool → List Char → List Char
  | _, _, [] => []
  | depth, true, '\\' :: _ :: cs => afterValue depth true cs
  | depth, true, c :: cs =>
    if c == '"' then (if depth == 0 then cs else afterValue depth false cs)
    else afterValue depth true cs
  | depth, false, c :: cs =>
    if c == '"' then afterValue depth true cs
    else if c == '{' || c == '[' then afterValue (depth + 1) false cs
    else if c == '}' || c == ']' then
      if depth == 0 then c :: cs else if depth == 1 then cs else afterValue (depth - 1) false cs
    else if depth == 0 && (c == ',' || c.isWhitespace) then c :: cs
    else afterValue depth false cs

/-- The members after the one at the head, searched for `key`. -/
private def findMember (key : List Char) : Nat → List Char → Option (List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    match cs.dropWhile Char.isWhitespace with
    | '"' :: cs =>
      let rest := afterValue 0 true cs
      let name := cs.take (cs.length - rest.length - 1)
      match rest.dropWhile Char.isWhitespace with
      | ':' :: rest =>
        let value := rest.dropWhile Char.isWhitespace
        let rest := afterValue 0 false value
        if name == key then some (value.take (value.length - rest.length))
        else match rest.dropWhile Char.isWhitespace with
          | ',' :: rest => findMember key fuel rest
          | _ => none
      | _ => none
    | _ => none

/-- The text of the member `key` of the JSON object `input`, as written
there: its first occurrence, the key spelled without escapes. -/
def rawMember (key input : String) : Option String :=
  match input.toList.dropWhile Char.isWhitespace with
  | '{' :: cs => (findMember key.toList input.length cs).map String.mk
  | _ => none

/-! ## Positions -/

/-- The UTF-16 line and character of the byte offset `byte` of `source`:
`none` past its end or inside a character. Lines end at `\n`, as
`trace-presentation.cjs` splits them. -/
def position (source : String) (byte : Nat) : Option (Nat × Nat) :=
  go source.toList 0 0 0
where
  go : List Char → Nat → Nat → Nat → Option (Nat × Nat)
    | cs, offset, line, character =>
      if offset == byte then some (line, character) else
      match cs with
      | [] => none
      | c :: cs =>
        if offset > byte then none
        else if c == '\n' then go cs (offset + 1) (line + 1) 0
        else go cs (offset + c.utf8Size) line (character + (if c.toNat ≥ 0x10000 then 2 else 1))

/-- Where the statement node `s` starts, from its own `src`. -/
def statementPosition (source : String) (s : Json) : Except String (Nat × Nat) := do
  let span ← (YulJson.sourceSpan (← str s "src")).mapError fun _ => "statement without a source range"
  unless span.start + span.length ≤ source.utf8ByteSize do throw "statement range outside the source text"
  match position source span.start with
  | some at_ => pure at_
  | none => throw "statement range outside the source text"

/-! ## The entry state -/

private def intAt (j : Json) (k : String) : Except String Int := do
  match (← str j k).toInt? with
  | some n => pure n
  | none => throw s!"counterexample: {k} is not a number"

private def uintAt (j : Json) (k : String) : Except String PrimTy.uint.Denote := do
  ofIntE .uint (← intAt j k)

/-- The candidate a `model-state` counterexample reports
(`sourceWitnessJson`), read back. Refused unless every part is read: the
storage text must print back as given. -/
def entry (C : Contract) (cx : Json) : Except String (Cand C) := do
  unless (← str cx "kind") == "model-state" do throw "counterexample: not a model-state"
  let args ← (← arr cx "arguments").toList.mapM fun a => do
    let value : Semantics.CallValue ← match ← str a "type" with
      | "bool" => pure (.bool (← a.getObjValAs? Bool "value"))
      | "uint" => pure (.uint (← uintAt a "value"))
      | "int" => pure (.int (← ofIntE .int (← intAt a "value")))
      | _ => throw "counterexample: argument type"
    pure (← str a "modelName", value)
  let t ← field cx "transaction"
  unless (← arr t "ext").isEmpty do throw "counterexample: external responses"
  let tx : TTx := { msgSender := ← uintAt t "msgSender", selfAddress := ← uintAt t "selfAddress",
                    msgValue := ← uintAt t "msgValue", timestamp := ← uintAt t "timestamp" }
  let net ← (← arr cx "initialLedger").toList.mapM fun e => do
    pure (← uintAt e "address", ← intAt e "amount")
  let text ← str cx "initialStorage"
  let σ ← ((text.splitOn "; ").filter (!·.isEmpty)).foldlM (init := freshState C) fun σ root => do
    let [r, v] := root.splitOn " = " | throw "counterexample: storage"
    let value : Semantics.CallValue ← match Semantics.lookupBy r C.vars, v with
      | some (.prim .bool), "true" => pure (.bool true)
      | some (.prim .bool), "false" => pure (.bool false)
      | some (.prim p), _ => match v.toInt? with
        | some n => pure (.ofTyped (← ofIntE p n))
        | none => throw "counterexample: storage"
      | _, _ => throw "counterexample: storage"
    State.withRoot σ r value
  unless fmtStorageLine C σ.storage true == text do throw "counterexample: storage does not print back"
  return { st := σ.storage, args, tx, net, bal := ← uintAt cx "initialBalance" }

/-- `σ` with the parameters `Γ` pushed, each at its argument. -/
def bindArgs {C : Contract} (vals : List (Var × Semantics.CallValue)) :
    (Γ : NCtx) → State C [] → Option (State C Γ.ctx)
  | [], σ => some σ
  | (x, .val p) :: Γ, σ => do
    let τ ← bindArgs vals Γ σ
    let w ← (vals.lookup x).bind (Semantics.CallValue.as? p)
    some (τ.push (t := .val p) w)
  | _, _ => none

/-! ## Replay -/

private def callPre (C : Contract) (Γ : NCtx) : Fml C Γ.ctx :=
  Problem.callPre C Γ false [] false [] true

/-- The statements `body`, a prefix of `d`'s holding no `return`, as the
frontend elaborates a body: after the declarations of `d`'s return
variables, loops lowered, from `d`'s parameters. No local is renamed, so the
context names the source's own variables. -/
def prefixProgram (C : Contract) (d : FunDecl) (body : List RawStmt) :
    Except String ((Γ : NCtx) × Blk C Γ.ctx) := do
  unless d.rets.all (fun nt => nt.2 matches .prim _) && d.widths.isEmpty &&
      d.params.all (fun nt => nt.2 matches .prim _) do throw "reference or width-bearing declaration"
  Scope.validateScopes (d.params.map (·.1) ++ d.rets.map (·.1)) body
  let returns := d.rets.map fun (name, T) => RawStmt.decl (rawTyW [] T name) name none
  let (raw, st) ← (lowerBodyLoops (d.rets.map (·.1)) d.rets.length (returns ++ body)).runFrom
    { funs := C.funs } (← d.paramCtx, Scope.bodySeed C d)
  let program ← (elabProgAtS.go C 0 raw st (source := true)).mapError (·.2)
  return ⟨ECtx.toNCtx st.1, program⟩

private def valueText : Semantics.CallValue → String
  | .bool b => toString b
  | .uint n => toString n.1
  | .int n => toString n.1

/-- `assume 3 == x && 4 == r;` for the locals `declared` names, outermost
first, then the value state variables no such name shadows. -/
def assumption {C : Contract} {Γ : Ctx} (declared : List String) (names : List Var)
    (σ : State C Γ) : String :=
  let locals := ((localVals names σ.env).reverse.map fun (x, v) => (toString x, valueText v)).filter
    fun (x, _) => declared.contains x
  let roots := C.vars.filterMap fun (r, T) =>
    if T.isPrimitive && !(locals.any (·.1 == r)) then (fmtRoot σ.storage r).map (r, ·) else none
  let facts := (locals ++ roots).map fun (x, v) => s!"{v} == {x}"
  s!"assume {if facts.isEmpty then "true" else " && ".intercalate facts};"

/-- One item per top-level statement of the body that the replay reaches. -/
def items (C : Contract) (d : FunDecl) (c : Cand C) (source : String) (declared : List String)
    (statements : List Json) : Except String (Array Json) := do
  let mut out := #[]
  let mut body : List RawStmt := []
  for s in statements do
    let ⟨Γ, _, P⟩ ← prefixProgram C d body
    let some σ := bindArgs c.vals Γ (c.tstate C) | throw "counterexample does not bind every parameter"
    match Prog.runF loopFuel P σ with
    | .error .diverge | .error .exhausted => throw "the replay does not end within its loop bound"
    | .error _ => break
    | .ok τ =>
      let (line, character) ← statementPosition source s
      out := out.push (Json.mkObj [
        ("assumption", toJson (assumption declared (P.outNames Γ.names) τ.st)),
        ("position", Json.mkObj [("line", toJson line), ("character", toJson character)])])
      if (J.nodes s).any (J.kind · == "Return") then break
      body := body ++ (← executableReader.statements s)
  return out

/-- The items of the one function the request selects, replayed from `cx`. -/
def requestItems (request : Json) (source : String) (cx : Json) : Except String (Array Json) := do
  let contractNode ← field request "contract"
  let base ← contract executableReader contractNode
  let selected := (request.getObjValAs? String "function").toOption
  let selectedId := (request.getObjValAs? Int "sourceId").toOption
  let matching := (← arr contractNode "nodes").toList.filter fun n =>
    J.kind n == "FunctionDefinition" && (selected.isSome || selectedId.isSome) &&
      (J.str? n "visibility" == some "public" || J.str? n "visibility" == some "external") &&
      (selected.isNone || selected == J.str? n "name") && (selectedId.isNone || selectedId == J.id? n)
  let [n] := matching | throw "the request does not select exactly one function"
  let clauses ← keyClauses (docText n)
  if clauses.any (·.kind == "skip") then throw "tagged `@custom:key skip`"
  let (name, d) ← function executableReader n contractNode.compress
  let C := { base with funs := [(name, d)] }
  let c ← entry C cx
  let φ ← obligation lowerBodyLoops callPre C name
    (clauses.any fun c => c.kind == "requires" || c.kind == "ensures") (clauses.any (·.kind == "box"))
  unless Fml.eval3Peel (poolDom c.argInts) c.vals (c.tstate C) φ == .ff do
    throw "the counterexample does not replay as a refutation"
  let declared := (J.nodes n).filterMap fun m =>
    if J.kind m == "VariableDeclaration" then J.str? m "name" else none
  items C d c source declared (← arr (← field n "body") "statements").toList

/-- The trace of one input: `none` where the function is not refuted. -/
def trace (input : String) : Except String (Option String) := do
  let j ← Json.parse input
  let binding ← field j "binding"
  let source ← str j "source"
  let some raw := rawMember "binding" input | throw "refused: the binding is not read as written"
  unless (Json.parse raw).toOption == some binding do throw "refused: the binding is not read as written"
  unless (binding.getObjValAs? String "sourceHash").toOption == some (sourceHash source) do
    throw "refused: the binding's sourceHash is not the source text's"
  match j.getObjVal? "counterexample" with
  | .error _ | .ok .null => return none
  | .ok cx =>
    let items ← requestItems (← field j "request") source cx
    return some ("{\"binding\":" ++ raw ++ ",\"items\":" ++ (Json.arr items).compress ++ "}")

/-- JSON in, JSON out: the trace, `null`, or `{"gap": reason}`. -/
def traceString (input : String) : String :=
  match trace input with
  | .ok (some out) => out
  | .ok none => "null"
  | .error reason => (Json.mkObj [("gap", toJson reason)]).compress

/-- `traceString` under the C name the compiled runtime links
(`web/browser/direct-bridge.c`), beside `solidity_direct_check`. -/
@[export solidity_positioned_trace]
def traceExport (input : String) : String :=
  traceString input

end Solidity.Tools.PositionedTrace
