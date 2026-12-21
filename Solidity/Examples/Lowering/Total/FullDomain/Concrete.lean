import Solidity.Correctness.Lowering.Total.ConstructorPlacement
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand
import Solidity.Correctness.Lowering.Total.Decode.Casts
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Lowering.V07.AddressConversions
import Solidity.Frontend.Checked.Check

/-! Controls for the fixed concrete full-domain decoder: an unchecked block, a
nested loop body, an entered callee body and a recursive recorded frame
decode; the frozen decoder keeps refusing every one of them; an entered body
whose declaration retains no header stays refused. Readings only: no request
is claimed to succeed, and no recorded-thunk correspondence is claimed. -/
namespace Solidity.Examples.Lowering.Total.FullDomain.Concrete

open Solidity.Correctness.Lowering Solidity.Correctness.Lowering.Total
open Decode Decode.FullDomain

private def names : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

/-- A caller request over one Boolean local, in the empty contract. -/
private def callerRequest (raw : List RawStmt) : Request :=
  ⟨{ vars := [] },
    ⟨names, none, raw, { funs := [] }, ⟨([("b", .val .bool)], 0), {}⟩⟩, none⟩

private def loopOf (body : List RawStmt) : RawStmt := .whileLoop {} (.name "b") body

private def declaration : RawStmt := .decl (.named "uint") "x" (some (.num 1))

/-- `unchecked { while (b) { uint x = 1; } }` -/
private def uncheckedBlock : Request := callerRequest [.unchecked [loopOf [declaration]]]

example : Decode.decode uncheckedBlock = none := rfl
example : (Concrete.program uncheckedBlock).isSome = true := rfl

/-- `while (b) while (b) { uint x = 1; }` -/
private def nested : Request := callerRequest [loopOf [loopOf [declaration]]]

example : Decode.decode nested = none := rfl
example : (Concrete.program nested).isSome = true := rfl

/-- `function f(uint n) internal returns (uint r) { while (r < n) r = f(n); }` -/
private def recursive : FunDecl :=
  { sourceDecl := some { name := "f", callable := .local .internalFn }
    params := [("n", .prim .uint)], rets := [("r", .prim .uint)]
    body := [.whileLoop {} (.binop .lt (.name "r") (.name "n"))
      [.assign (.name "r") (.call "f" [.name "n"])]] }

private def contract : Contract := { vars := [], funs := [("f", recursive)] }

/-- The entered body of `d`, with one recorded frame of `f`, under the call
site's renaming and the given entry mode. -/
private def calleeRequest (d : FunDecl) (ctor self : Bool) : Request :=
  ⟨contract,
    ⟨names, none, d.body,
      { funs := [("f", recursive)],
        recs := [⟨"f", [.user "n1"], [.user "r1"], 1, ⟨contract, [.val .uint, .val .uint], default⟩⟩] },
      ⟨([], 0), {}⟩⟩,
    some ⟨d, [("r", "r1"), ("n", "n1")], ctor, self,
      [("r1", .val .uint), ("n1", .val .uint)], [("f", recursive)], 0⟩⟩

private def entered : Request := calleeRequest recursive false false

/-- The entered callee body decodes; the frozen decoder refuses it. -/
example : Decode.decode entered = none := rfl
-- Evaluated control (the recursive call's inference does not reduce by `rfl`).
#guard (Concrete.program entered).isSome

/-- A nested loop with a lone declaration inside the entered callee body. -/
example : (Concrete.program (calleeRequest { recursive with body :=
    [.whileLoop {} (.binop .lt (.name "r") (.name "n")) [declaration]] } false false)).isSome =
    true := rfl

-- The recursive recorded frame decodes, and is the request's frame.
#guard ((Concrete.decode entered).2.map (·.2.isSome)) == [true]
example : ((Concrete.decode entered).2.map Prod.fst) = entered.input.scope.recs :=
  Concrete.frames_original entered

/-- Entry mode is not guarded: constructor and self-frame flags change nothing. -/
example : Concrete.decode (calleeRequest recursive true true) = Concrete.decode entered := rfl

/-- A declaration with no retained header has no entry: a kept refusal. -/
example : Concrete.program (calleeRequest { recursive with sourceDecl := none } false false) =
    none := rfl
example : Decode.decode (calleeRequest { recursive with sourceDecl := none } false false) =
    none := rfl

/-- Frozen successes are kept. -/
private def frozen : Request :=
  callerRequest [loopOf [loopOf [.assign (.name "b") (.bool false)]]]

example : (Decode.decode frozen).isSome = true := rfl
example : Concrete.program frozen = Decode.decode frozen := by
  cases h : Decode.decode frozen with
  | none => exact absurd (show (Decode.decode frozen).isSome = true from rfl) (by simp [h])
  | some s => exact Concrete.program_frozen h

/-! The definitional laws at these requests. -/

example : Concrete.program nested = Recursive.caller tables1 (Calls.expr tables1 []) nested :=
  Concrete.program_caller rfl
example : Concrete.program nested = (Recursive.decodeV2 tables1 [] nested).1 :=
  Concrete.program_decodeV2 rfl
example : Concrete.program entered = (Concrete.declEntry contract recursive).bind
    (fun e => Recursive.Contextual.body tables1 [] e recursive.body) :=
  Concrete.program_entered (c := ⟨recursive, [("r", "r1"), ("n", "n1")], false, false,
    [("r1", .val .uint), ("n1", .val .uint)], [("f", recursive)], 0⟩) rfl
example {c : CalleeRequest} (h : entered.callee = some c) :
    Concrete.program entered =
      Recursive.Contextual.enteredWithLexicalScopes tables1 [] Concrete.contexts entered c :=
  Concrete.program_entered_lexical h
example {p : SourceProgram} (h : Concrete.program entered = some p) : p.control = .body :=
  Concrete.program_entered_control rfl h
example {e : Recursive.Contextual.Entry} (h : Concrete.declEntry contract recursive = some e) :
    e.2.1 = .body := Concrete.declEntry_body h
example : (Concrete.decode entered).2 = Recursive.Contextual.frames tables1 []
    Concrete.contexts entered entered.input.scope.recs := Concrete.frames_eq entered
example (rf : RecFrame) : Recursive.Contextual.recorded tables1 [] Concrete.contexts entered rf =
    (Semantics.lookupBy rf.name [("f", recursive)]).bind (fun d =>
      (Concrete.declEntry contract d).bind
        (fun e => Recursive.Contextual.body tables1 [] e d.body)) :=
  Concrete.recorded_eq entered rf

end Solidity.Examples.Lowering.Total.FullDomain.Concrete
