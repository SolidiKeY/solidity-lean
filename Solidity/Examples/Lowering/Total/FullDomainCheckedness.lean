import Solidity.Correctness.Lowering.Total.Decode.FullDomain.Checkedness

/-! Controls for the checkedness decoding component: what it reads under an
unchecked caller scope, around explicit regions, and on a request the frozen
decoder already decodes. Spelling and typing only: that a decoded program
means what the model gives the request is not checked here. -/
namespace Solidity.Examples.Lowering.Total.FullDomainCheckedness

open Solidity.Correctness.Lowering.Total Solidity.Correctness.Lowering.Total.Decode
open Source (Syn)

/-- A request over one `uint256` local `x`, in the given scope. -/
def request (sc : ElabScope) (raw : List RawStmt) : Request :=
  ⟨{ vars := [] }, ⟨.ofPrefixes "se" "sp" "ie" "mv", none, raw, sc,
    ⟨([("x", .val .uint)], 1), {}⟩⟩, none⟩

def checkedScope : ElabScope := { funs := [] }
def uncheckedScope : ElabScope := { funs := [], unchecked := true }

/-- `x = x op 1;` -/
def bump (op : BinOp) : RawStmt := .assign (.name "x") (.binop op (.name "x") (.num 1))

abbrev read := Checkedness.body tables1 tables1.expr
abbrev decodeC := Checkedness.decode tables1 tables1.expr

/-- The frozen spelling of `raw` inside one Source `unchecked` block. -/
def inUnchecked (raw : List RawStmt) : Option (Syn (.list (.item .body))) :=
  (items ⟨false, true⟩ raw).map fun b => .cons (.uncheckedItem (.block b)) .nil

/-! ### An unchecked caller scope -/

/-- A wrapping `+%` is the Source `+` inside one `unchecked` block around the
whole body; the frozen decoder refuses the scope. -/
example : read uncheckedScope [bump .addW] = inUnchecked [bump .add] :=
  (Checkedness.body_unchecked _ _ _ rfl (by decide)).trans rfl
example : (decodeC (request uncheckedScope [bump .addW])).isSome = true := rfl
example : Decode.decode (request uncheckedScope [bump .addW]) = none := rfl

/-- Unary `-` and a scope-neutral statement are read inside the block too. -/
example : read uncheckedScope [.assign (.name "x") (.unop .neg (.name "x"))] =
    inUnchecked [.assign (.name "x") (.unop .neg (.name "x"))] := rfl

/-- Obstruction O-1: an ordinary `+` or `++` under an unchecked scope. The
model reads it as written, checked; the block would wrap it; the two candidate
Source bodies differ and the request does not say which was written, so it is
refused, alone or under a wrapping operator. `uncheckStmts` never leaves
`+ - * ** ++`. Proposed input delta: `ProductionInput` carries the
pre-`uncheck` Source statements (or a flag that `raw` is an `uncheckStmts`
image). -/
example : read uncheckedScope [bump .add] = none := rfl
example : read uncheckedScope [.incDec .preInc (.name "x")] = none := rfl

/-- `/=` wraps under the scope as `/` does (a signed `type(int).min /= -1` is
the minimum, as solc 0.8.38 returns), so it is read inside the block, beside a
wrapping statement too. -/
example : read uncheckedScope [.opAssign .div (.name "x") (.num 2)] =
    inUnchecked [.opAssign .div (.name "x") (.num 2)] := rfl
example : read uncheckedScope [bump .addW, .opAssign .div (.name "x") (.num 2)] =
    inUnchecked [bump .add, .opAssign .div (.name "x") (.num 2)] := rfl
example : read uncheckedScope
    [.assign (.name "x") (.binop .addW (.binop .add (.name "x") (.num 1)) (.num 1))] = none := rfl
example : inUnchecked [bump .add] ≠ items .body [bump .add] := fun h => by cases h

/-! ### Regions -/

/-- An explicit checked region is a block at a checked position, its checked
operators as written; an unchecked scope's block is split around it. -/
example : read checkedScope [.checked .checking [bump .add]] =
    items .body [.block [bump .add]] := rfl
example : read uncheckedScope [bump .addW, .checked .checking [bump .add], bump .subW] =
    items .body [.unchecked [bump .add], .block [bump .add], .unchecked [bump .sub]] := rfl
example : (read uncheckedScope [.checked .checking [bump .add]]).isSome = true := rfl

/-- Obstruction O-4: in a region of an unchecked scope the model still wraps
`+%` (unguarded) and, by the scope flag, signed `/`, `/=` and unary `-`, which the
request does not type; and Source has no checked position below the top level
of `unchecked`. Refused. Proposed input delta: the elaborator clears
`scope.unchecked` inside a `checked` region and rejects wrapping forms there,
and the request records region boundaries at statement-list level. -/
example : read uncheckedScope [.checked .checking [bump .addW]] = none := rfl
example : read uncheckedScope [.checked .checking [bump .div]] = none := rfl
example : read uncheckedScope [.checked .checking [.opAssign .div (.name "x") (.num 2)]] = none := rfl
example : read uncheckedScope [.ite (.bool true) [.checked .checking [bump .add]] []] = none := rfl

/-- Inside a raw `unchecked` block the model refuses a checked region. -/
example : Checkedness.stmt tables1 tables1.expr .wrap .body (.checked .checking [bump .add]) = none :=
  Checkedness.stmt_checked ..

/-- A raw `unchecked` block wraps both spellings of `+`; the frozen decoder
reads only the first. Under an unchecked scope it nests as a plain block. -/
example : read checkedScope [.unchecked [bump .addW]] = items .body [.unchecked [bump .add]] := rfl
example : read uncheckedScope [bump .addW, .unchecked [bump .addW]] =
    inUnchecked [bump .add, .block [bump .add]] := rfl

/-! ### `ignoringOverflow`: refused, with the obstruction -/

example : read { checkedScope with overflow := some .ignoring } [bump .add] = none :=
  Checkedness.body_ignoring _ _ _ rfl
example (m : Checkedness.Mode) (b : List RawStmt) :
    Checkedness.stmt tables1 tables1.expr m .body (.checked .ignoring b) = none :=
  Checkedness.stmt_ignoring ..

/-- The mode's guard assumes a failing run away (`assumeFalse`, which the
model runs to exhaustion): no Source statement has that reading, and the
frozen final relation matches exhaustion with no Source result
(`FullDomain.exhausted_unmatched`). Proposed input delta (O-2): ignoring-mode
requests leave the full domain, or the final relation accepts exhaustion. -/
theorem ignoring_guard {C : Contract} {Γ : Ctx} (g : Val C Γ .bool) (self : Bool) :
    OFMode.ignoring.guardStmt g self = .ite g .nil (.cons .assumeFalse .nil) := by
  cases self <;> rfl

/-! ### A request the frozen decoder decodes -/

def frozenRequest : Request :=
  request checkedScope [.unchecked [bump .add], bump .add, .whileLoop {} (.bool false) [.brk]]

/-- Callee requests and return slots stay outside this component. -/
example (r : Request) (s : SourceProgram) (h : decodeC r = some s) : r.callee = none :=
  (Checkedness.decode_admitted _ _ h).1

theorem frozen_same : decodeC frozenRequest = Decode.decode frozenRequest :=
  Checkedness.decode_eq_frozen rfl

end Solidity.Examples.Lowering.Total.FullDomainCheckedness
