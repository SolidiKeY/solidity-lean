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
example : read uncheckedScope [bump .addW] = inUnchecked [bump .add] := rfl
example : (decodeC (request uncheckedScope [bump .addW])).isSome = true := rfl

/-- Unary `-` wraps under the scope when signed, so it is read inside the block. -/
example : read uncheckedScope [.assign (.name "x") (.unop .neg (.name "x"))] =
    inUnchecked [.assign (.name "x") (.unop .neg (.name "x"))] := rfl

/-- Obstruction: a checked operator under a wrapping one, or a checked `++`
beside a wrapping statement, has no Source position; it is refused. -/
example : read uncheckedScope
    [.assign (.name "x") (.binop .addW (.binop .add (.name "x") (.num 1)) (.num 1))] = none := rfl
example : read uncheckedScope [bump .addW, .incDec .preInc (.name "x")] = none := rfl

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

/-- A raw `unchecked` block wraps both spellings of `+`; the frozen decoder
reads only the first. Under an unchecked scope it nests as a plain block. -/
example : read checkedScope [.unchecked [bump .addW]] = items .body [.unchecked [bump .add]] := rfl
example : read uncheckedScope [bump .addW, .unchecked [bump .addW]] =
    inUnchecked [bump .add, .block [bump .add]] := rfl

/-- A `checking` scope mode is read as checked. -/
example : read { checkedScope with overflow := some .checking } [bump .add] =
    items .body [bump .add] := rfl

/-! ### `ignoringOverflow`: refused, with the obstruction -/

example : read { checkedScope with overflow := some .ignoring } [bump .add] = none := rfl
example : read checkedScope [.checked .ignoring [bump .add]] = none := rfl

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

theorem frozen_same : decodeC frozenRequest = Decode.decode frozenRequest :=
  Checkedness.decode_eq_frozen rfl

/-- info: 'Solidity.Correctness.Lowering.Total.Decode.Checkedness.decode_withExpr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Checkedness.decode_withExpr

end Solidity.Examples.Lowering.Total.FullDomainCheckedness
