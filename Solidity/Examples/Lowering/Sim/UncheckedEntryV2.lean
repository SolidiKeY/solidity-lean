import Solidity.Goals.LoweringUncheckedEntryV2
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

/-! ## The documented obstruction, through actual lowering and elaboration -/

/-- Root operators of the emitted local assignments, in program order. -/
private def assignedOps {C : Contract} : SProg C → List BinOp
  | [] => []
  | ⟨_, _, .assignLocal _ (.binop op _ _ _ _)⟩ :: rest => op :: assignedOps rest
  | _ :: rest => assignedOps rest

/-- Lower with the v1 `lowerLoops`, elaborate with the v1 producer or the v2
entry under the given caller flag, place with `SProg.chain`, and run from
`z = 0, a = 2^256 - 1, b = 1`, requiring `z = expected` afterwards. -/
private def produce (v2 unc : Bool) (raw : List RawStmt) (expected : Nat := 0) :
    Except String (List BinOp × Option THalt) := do
  let _ : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
  let C : Contract := { vars := [] }
  let entry := if v2 then Solidity.UncheckedEntryV2.elabStmtsP C else Solidity.elabStmtsP C
  let action : ElabM (SProg C) := do
    entry (← lowerLoops none raw)
  let p ← (action.runFrom' { funs := [], unchecked := unc }
    ([("z", .val .uint), ("a", .val .uint), ("b", .val .uint)], 0))
  let Γ : NCtx := [(.user "z", .val .uint), (.user "a", .val .uint), (.user "b", .val .uint)]
  if h : PrimTy.uint.inRange (expected : Int) = true then do
    let post : SProg C := [.of Γ (.require (.binop .eqB rfl rfl
      (.simple (.local .here)) (.simple (.lit expected h))))]
    let ⟨_, code⟩ ← SProg.chain Γ.names Γ.ctx (p ++ post)
    let state := (((State.init C).push (t := .val .uint) (uintOfNat 1)).push
      (t := .val .uint) (uintOfNat (2 ^ 256 - 1))).push (t := .val .uint) (uintOfNat 0)
    pure (assignedOps p, (code.runF 20 state).halt?)
  else throw "invalid expectation"

-- This scope/input pair is one the frozen production contracts quantify
-- over; the compiler's own `unchecked { … }` arm respells its body first.
-- Obstruction: under an unchecked caller flag the v1 producer emits the
-- checked operator for an ordinary node, and the overflowing run halts
-- (the model's checked overflow is `THalt.revert`).
#guard (match produce false true [assignment] with
  | .ok ([.add], some .revert) => true | _ => false)
-- The v2 entry emits the wrapping operator; the same run completes with `z = 0`.
#guard (match produce true true [assignment] with
  | .ok ([.addW], none) => true | _ => false)
-- It is v1 on the explicit wrapping spelling: `wordOp`'s node, same result.
#guard (match produce false true [.assign (.name "z") (.binop .addW (.name "a") (.name "b"))] with
  | .ok ([.addW], none) => true | _ => false)
-- Checked control: under a checked caller the entry emits what v1 emits.
#guard (match produce true false [assignment], produce false false [assignment] with
  | .ok ([.add], some .revert), .ok ([.add], some .revert) => true | _, _ => false)
-- Unsigned power wraps too (`a ** a` is `2^256 - 1`).
#guard (match produce true true [.assign (.name "z") (.binop .pow (.name "a") (.name "a"))]
    (2 ^ 256 - 1) with
  | .ok ([.powW], none) => true | _ => false)
-- Nested checked-region control: v1 and the entry agree on the region (`elabStmtsP_region`);
-- an explicit checked region under the
-- unchecked caller keeps its checked operator (the region's overflow guard
-- panics); the statement after it wraps.
#guard (match produce true true [.checked .checking [assignment]] with
  | .ok ([.add], some .panic) => true | _ => false)
#guard (match produce true true
    [.checked .checking [.assign (.name "z") (.binop .add (.name "b") (.name "b"))], assignment] with
  | .ok ([.add, .addW], none) => true | _ => false)
-- Evaluation order: two wrapping statements run in source order (`z = b - a`
-- wraps to 2, then `z = z * a` wraps to `2^256 - 2`).
#guard (match produce true true
    [.assign (.name "z") (.binop .sub (.name "b") (.name "a")),
     .assign (.name "z") (.binop .mul (.name "z") (.name "a"))] (2 ^ 256 - 2) with
  | .ok ([.subW, .mulW], none) => true | _ => false)

/-! ## Draft consumer contract: shape checks only (nothing is bound or frozen) -/

section Contract
open Solidity.Goals.Shrink.Lowering

-- The parametrized obligations are the frozen ones at the frozen production
-- and the checked mode, definitionally.
example [FreshNames] (D : Diagram) :
    D.SimulatesOver Solidity.Goals.Shrink.Lowering.Production (fun _ => true) = D.SimulatesV2 := rfl
example [FreshNames] (D : Diagram) :
    D.FrameTotalOver Solidity.Goals.Shrink.Lowering.Production (fun _ => true) = D.FrameTotal := rfl
example (u : Emitted) {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (σ : State u.C u.Γ) :
    UncheckedEntryV2.FrameRel u G F σ =
      FrameRelAt (UncheckedEntryV2.frameChecked u) G F σ := rfl

/-- At a checked elaboration scope the draft productions are the frozen ones. -/
theorem production_checked_iff [FreshNames] (b : Body) (u : Emitted)
    (h : u.output.elabScope.unchecked = false) :
    (UncheckedEntryV2.Production b u ↔ Solidity.Goals.Shrink.Lowering.Production b u) ∧
    (UncheckedEntryV2.ProductionV2 b u ↔ Solidity.Goals.Shrink.Lowering.ProductionV2 b u) := by
  unfold UncheckedEntryV2.Production UncheckedEntryV2.ProductionV2
    Solidity.Goals.Shrink.Lowering.Production Solidity.Goals.Shrink.Lowering.ProductionV2
    UncheckedEntryV2.ElaborationReceipt Solidity.Correctness.Lowering.Checker.ElaborationReceipt
  rw [Solidity.UncheckedEntryV2.elabStmtsP_checked _ _ _ h]
  exact ⟨Iff.rfl, Iff.rfl⟩

-- The draft composition and its conjuncts, as published (unbound, unfrozen).
#check @UncheckedEntryV2.Diagram.Simulates
#check @UncheckedEntryV2.Diagram.FrameTotal
#check @UncheckedEntryV2.Diagram.Total
#check UncheckedEntryV2.loweringBySimulation

end Contract

-- Entry laws, as exported.
#check @wrapOp_wrapOp
#check @wrapOp_ne_iff
#check @prepareExpr_binop
#check @prepareExpr_const_root
#check @wordOp_eq_wrapOp
#check @wrappingValue_uint
#check @wrappingValue_int
#check @prepareList_length
#check @prepareList_append
#check @Solidity.UncheckedEntryV2.elabStmtsP_unchecked
#check @Solidity.UncheckedEntryV2.elabStmtsP_cons
#check @Solidity.UncheckedEntryV2.elabStmtsP_region
#check @Solidity.UncheckedEntryV2.elabStmtsP_uncheckedRegion

end Solidity.Examples.Lowering.Sim.UncheckedEntryV2
