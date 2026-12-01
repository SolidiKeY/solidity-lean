import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Semantics.RunFuel

namespace Solidity.Examples.Lowering.Sim.UncheckedEntryV2
open Solidity.UncheckedEntryV2

private def arithmetic : RawExpr := .binop .add (.name "a") (.name "b")
private def assignment : RawStmt := .assign (.name "z") arithmetic

-- These are kernel checks of the entry prepass, not producer simulations.
example : prepareEntry false [assignment] = [assignment] := prepareEntry_checked _

example : prepareEntry true [assignment] =
    [.assign (.name "z") (.binop .addW (.name "a") (.name "b"))] := by
  simp only [prepareEntry, prepareList, prepareStmt, arithmetic, assignment]
  rfl

-- The prepass retains a non-integral rational tree for the original fold check.
example : prepareExpr (.binop .div (.num 1) (.num 2)) =
    .binop .div (.num 1) (.num 2) := rfl

-- Region handling must not erase the ordinary arithmetic in a checked block.
example : prepareEntry true [.checked .checking [assignment]] =
    [.checked .checking [assignment]] := by
  simp only [prepareEntry, prepareList, prepareStmt, arithmetic, assignment]
  rfl

-- A compound index keeps its compound capture protocol, while its expression wraps.
example : prepareEntry true [.opAssign .add (.index (.name "xs") arithmetic) (.num 1)] =
    [.opAssign .add (.index (.name "xs")
      (.binop .addW (.name "a") (.name "b"))) (.num 1)] := by
  simp only [prepareEntry, prepareList, prepareStmt, arithmetic, assignment]
  rfl

-- Loop structure and its arbitrary specification survive the prepass.
example (spec : RawLoopSpec) :
    prepareEntry true [.loop spec arithmetic [assignment]] =
      [.loop spec (.binop .addW (.name "a") (.name "b"))
        [.assign (.name "z") (.binop .addW (.name "a") (.name "b"))]] := by
  simp only [prepareEntry, prepareList, prepareStmt, arithmetic, assignment]
  rfl

-- Intrinsic helper checks only: no producer linkage or Source simulation claim.
private def wrapProbe (p : PrimTy) (n : Nat) (op : BinOp) (a b : Int) :
    Option (Except THalt Int) := do
  if ha : p.inRange a = true then
    if hb : p.inRange b = true then
      let C : Contract := { vars := [] }
      let v ← wrappingValue (C := C) (Γ := []) n op p
        (.simple (.lit a ha)) (.simple (.lit b hb))
      let value : p.Denote → Int := match p with
        | .uint | .int => fun x => x.1
        | .bool => fun _ => 0
      some ((v.evalT (State.init C)).map value)
    else none
  else none

private def wrapsTo (p : PrimTy) (n : Nat) (op : BinOp) (a b expected : Int) : Bool :=
  match wrapProbe p n op a b with
  | some (.ok actual) => actual == expected
  | _ => false

#guard wrapsTo .uint 8 .add 255 1 0
#guard wrapsTo .uint 8 .sub 0 1 255
#guard wrapsTo .uint 8 .mul 128 2 0
#guard wrapsTo .int 8 .add 127 1 (-128)
#guard wrapsTo .int 8 .div (-128) (-1) (-128)
#guard wrapsTo .int 256 .div (-(2^255)) (-1) (-(2^255))
#guard (match wrapProbe .int 8 .div 1 0 with | some (.error .revert) => true | _ => false)
#guard wrapsTo .uint 256 .add (2^256-1) 1 0
#guard (wrapProbe .uint 8 .div 5 2).isNone

private def bumpProbe (n : Nat) (op : IncDec) (initial expected : Nat)
    (alias : Bool := true) (targetExpected : Nat := expected) :
    Except String (Option THalt) := do
  letI : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
  let C : Contract := { vars := [] }
  let Γ : NCtx := [(.user "result", .val .uint), (.user "target", .val .uint)]
  let target : Idx Γ.ctx (.val .uint) := if alias then .here else .there .here
  let p := updateStmt (C := C) n (.of Γ (.assignIncDec .here op rfl (.local target) rfl))
  if h : PrimTy.uint.inRange (expected : Int) = true then do
    if ht : PrimTy.uint.inRange (targetExpected : Int) = true then do
      let guards : SProg C :=
        [.of Γ (.require (.binop .eqB rfl rfl
          (.simple (.local .here)) (.simple (.lit expected h)))),
         .of Γ (.require (.binop .eqB rfl rfl
          (.simple (.local target)) (.simple (.lit targetExpected ht))))]
      let ⟨_, code⟩ ← SProg.chain [.user "result", .user "target"]
        [.val .uint, .val .uint] (p ++ guards)
      let state := ((State.init C).push (t := .val .uint) (uintOfNat initial)).push
        (t := .val .uint) (uintOfNat (if alias then initial else 0))
      pure (code.runF 20 state).halt?
    else throw "invalid target expectation"
  else throw "invalid result expectation"

#guard (match bumpProbe 8 .postInc 255 255 with | .ok none => true | _ => false)
#guard (match bumpProbe 8 .preInc 255 0 with | .ok none => true | _ => false)
#guard (match bumpProbe 8 .postInc 255 255 false 0 with | .ok none => true | _ => false)

-- A prepass alone is not the producer: this admitted signed loop must remain
-- admitted by the eventual entry, without excluding it or changing v1.
private def loopPreparation (prepared : Bool) : Except String Unit := do
  letI : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
  let C : Contract := { vars := [] }
  let action : ElabM (SProg C) := do
    let raw ← lowerLoops none [.loop {} (.binop .lt arithmetic (.num 0)) []]
    Solidity.elabStmtsP C (if prepared then prepareEntry true raw else raw)
  (action.runFrom' { funs := [], unchecked := true }
    ([("a", .val .int), ("b", .val .int)], 0)).map (fun _ => ())

#guard (match loopPreparation false with | .ok () => true | _ => false)
#guard (match loopPreparation true with
  | .error msg => msg.endsWith "and is evaluated again each iteration"
  | _ => false)

-- Public helper export has no width, canonicality or admission premise.
#check @updateStmt_context

/-- The direct-update guard propagates RHS failure before evaluating the
replacement value, without any success or canonicality premise. -/
theorem touch_then {C : Contract} {Γ : Ctx} {p q : PrimTy}
    (σ : State C Γ) (rhs : Val C Γ p) (value : Val C Γ q) :
    (Val.ternary (Checked.touch p rhs) value value).evalT σ =
      (do let _ ← rhs.evalT σ; value.evalT σ) := by
  cases p <;> cases h : rhs.evalT σ <;>
    simp only [Checked.touch, Checked.cmpU, Checked.cmpI, Val.evalT, h,
      BinOp.shortT, BinOp.evalT, BinOp.evalNum, BinOp.evalBool, TRes.ofOpt, bind, Except.bind,
      pure, Except.pure, ite_self]

end Solidity.Examples.Lowering.Sim.UncheckedEntryV2
