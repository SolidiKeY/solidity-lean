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

/-- An ordinary `+` is checked in the model under an unchecked scope (the
scope's statements are read as written). It is read at a checked Source
position, not wrapped; the frozen decoder refuses the scope. -/
example : read uncheckedScope [bump .add] = items .body [bump .add] := rfl
example : (decodeC (request uncheckedScope [bump .add])).isSome = true := rfl
example : Decode.decode (request uncheckedScope [bump .add]) = none := rfl

/-- A wrapping `+%` is the Source `+` inside one `unchecked` block. -/
example : read uncheckedScope [bump .addW] = inUnchecked [bump .add] :=
  (Checkedness.body_unchecked _ _ _ rfl (by decide)).trans rfl
example : (decodeC (request uncheckedScope [bump .addW])).isSome = true := rfl

/-- Unary `-` is scope-sensitive (it wraps at a signed type): read inside the block. -/
example : read uncheckedScope [.assign (.name "x") (.unop .neg (.name "x"))] =
    inUnchecked [.assign (.name "x") (.unop .neg (.name "x"))] := rfl

/-- Refused: a checked operator under a wrapping one has no Source position.
A checked `++` (or `/=`) beside a wrapping statement is refused too, because
the body is read whole at one position; `/=` alone is read checked. -/
example : read uncheckedScope
    [.assign (.name "x") (.binop .addW (.binop .add (.name "x") (.num 1)) (.num 1))] = none := rfl
example : read uncheckedScope [bump .addW, .incDec .preInc (.name "x")] = none := rfl
example : read uncheckedScope [bump .addW, .opAssign .div (.name "x") (.num 2)] = none := rfl
example : read uncheckedScope [.opAssign .div (.name "x") (.num 2)] =
    items .body [.opAssign .div (.name "x") (.num 2)] := rfl

/-! ### Regions -/

/-- An explicit checked region is a block of its own mode: checked in a
checked scope, and never wrapped under an unchecked one. -/
example : read checkedScope [.checked .checking [bump .add]] =
    items .body [.block [bump .add]] := rfl
example : read uncheckedScope [.checked .checking [bump .add]] =
    items .body [.block [bump .add]] := rfl
example : read uncheckedScope [.checked .checking [bump .addW]] =
    inUnchecked [.block [bump .add]] := rfl

/-- Inside a raw `unchecked` block the model refuses a checked region. -/
example : read checkedScope [.unchecked [.checked .checking [bump .add]]] = none := rfl
example : Checkedness.stmt tables1 tables1.expr .wrap .body (.checked .checking [bump .add]) = none :=
  Checkedness.stmt_checked ..

/-- A raw `unchecked` block wraps both spellings of `+`; the frozen decoder
reads only the first. Under an unchecked scope it nests as a plain block. -/
example : read checkedScope [.unchecked [bump .addW]] = items .body [.unchecked [bump .add]] := rfl
example : read uncheckedScope [bump .addW, .unchecked [bump .addW]] =
    inUnchecked [bump .add, .block [bump .add]] := rfl

/-- A `checking` scope mode is read as checked. -/
example : read { checkedScope with overflow := some .checking } [bump .add] =
    items .body [bump .add] := rfl

/-! ### `ignoringOverflow`: refused, with the obstruction -/

example : read { checkedScope with overflow := some .ignoring } [bump .add] = none :=
  Checkedness.body_ignoring _ _ _ rfl
example (m : Checkedness.Mode) (b : List RawStmt) :
    Checkedness.stmt tables1 tables1.expr m .body (.checked .ignoring b) = none :=
  Checkedness.stmt_ignoring ..

/-- The mode's guard assumes a failing run away (`assumeFalse`, which the
model runs to exhaustion): no Source statement has that reading, and the
frozen final relation matches exhaustion with no Source result
(`FullDomain.exhausted_unmatched`). -/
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
