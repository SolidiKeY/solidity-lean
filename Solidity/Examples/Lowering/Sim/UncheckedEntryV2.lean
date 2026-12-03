import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Semantics.RunFuel

namespace Solidity.Examples.Lowering.Sim.UncheckedEntryV2
open Solidity.UncheckedEntryV2

-- The additive map reuses the actual legacy capture action, including all errors.
example [FreshNames] (C : Contract) (e : RawExpr) :
    captureMapped (fun _ _ v => v) true (narrowCapture C e) = narrowCapture C e :=
  captureMapped_default _
example [FreshNames] (C : Contract) (e : RawExpr)
    (f : (Γ : NCtx) → (p : PrimTy) → Val C Γ.ctx p → Val C Γ.ctx p) (keep : Bool) :
    Prod.snd <$> captureMapped f keep (narrowCapture C e) = Prod.snd <$> narrowCapture C e :=
  captureMapped_raw _ _ _
example [FreshNames] (C : Contract) (e : RawExpr)
    (f : (Γ : NCtx) → (p : PrimTy) → Val C Γ.ctx p → Val C Γ.ctx p) (keep : Bool)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (((captureMapped f keep (narrowCapture C e)).run sc).run st).run memo =
      (do let (((pre, raw), st'), memo') ← (((narrowCapture C e).run sc).run st).run memo
          pure (((mapCapture f keep pre, raw), st'), memo')) :=
  captureMapped_run _ _ _ _ _ _

/-- Keeping the original capture suffix preserves every admitted chain context. -/
example {C : Contract} [FreshNames]
    (f : (Γ : NCtx) → (p : PrimTy) → Val C Γ.ctx p → Val C Γ.ctx p)
    (pre : SProg C) (ns : List Var) (Δ : Ctx) (out : Blk C Δ)
    (h : SProg.chain ns Δ pre = .ok out) :
    ∃ code : Prog C Δ out.1,
      SProg.chain ns Δ (mapCapture f true pre) = .ok ⟨out.1, code⟩ :=
  mapCapture_chain f pre ns Δ out h


/-- Splitting preparation retains the complete legacy block action and its state order. -/
example [FreshNames] (C : Contract) (ss : List RawStmt) :
    elabStmtsPWith C (fun s => elabStmtsPWith C (Solidity.elabStmtP C) (prepareList [s])) ss =
      elabStmtsPWith C (Solidity.elabStmtP C) (prepareList ss) :=
  prepareList_sequence C (Solidity.elabStmtP C) ss

/-- Explicit wrapping retains every result, error, capture and mutable-state effect. -/
example [FreshNames] (C : Contract) (z a b : String) :
    Solidity.UncheckedEntryV2.elabStmtP C
      (.assign (.name z) (.binop .addW (.name a) (.name b))) =
    Solidity.elabStmtP C (.assign (.name z) (.binop .addW (.name a) (.name b))) :=
  elabStmtP_explicitWord C .addW z a b (Or.inl rfl)

example (C : Contract) (n : Nat) (s : SStmt C) :
    (mapAssignment C n s).Γ = s.Γ ∧ (mapAssignment C n s).Γ' = s.Γ' :=
  mapAssignment_context C n s
example [FreshNames] (C : Contract) (r : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    (((assignmentMapped C r (Solidity.elabStmtP C (.assign (.name "z") r))).run sc).run st).run m =
      (do let ((p, st'), m') ← (((Solidity.elabStmtP C (.assign (.name "z") r)).run sc).run st).run m
          pure ((p.map (mapAssignment C (widthIn C st.1 r)), st'), m')) :=
  assignmentMapped_run C r _ sc st m
example [FreshNames] (C : Contract) (kind : RawExpr → ElabM AbiKind)
    (mem : RawExpr → ElabM (SProg C × String)) (emit : List RawStmt → ElabM (SProg C))
    (args : List RawExpr) (marks : List (Option AbiKind)) (sel : Option RawExpr) :
    abiEncodeNestedWithLayout? C kind mem (fun _ _ _ ss => emit ss) args marks sel =
      abiEncodeNested? C kind mem emit args marks sel :=
  abiEncodeNestedWithLayout_default C kind mem emit args marks sel

-- Complete default action: return/error and both state layers, without input restrictions.
example [FreshNames] (C : Contract) (rc : ElabRec C) (e : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (((hoistWithCaptures C (narrowCapture C) (castCapture C) rc e).run sc).run st).run memo =
      (((hoistWith C rc e).run sc).run st).run memo := by
  rw [hoistWithCaptures_default]

private def arithmetic : RawExpr := .binop .add (.name "a") (.name "b")
private def assignment : RawStmt := .assign (.name "z") arithmetic

-- These are kernel checks of the entry prepass, not producer simulations.
example : prepareEntry false [assignment] = [assignment] := prepareEntry_checked _

example : prepareEntry true [assignment] =
    [.assign (.name "z") (.binop .addW (.name "a") (.name "b"))] := by simp only [prepareEntry, prepareList, prepareStmt, arithmetic, assignment]; rfl

-- The prepass retains a non-integral rational tree for the original fold check.
example : prepareExpr (.binop .div (.num 1) (.num 2)) =
    .binop .div (.num 1) (.num 2) := rfl

-- Region handling must not erase the ordinary arithmetic in a checked block.
example : prepareEntry true [.checked .checking [assignment]] =
    [.checked .checking [assignment]] := by simp only [prepareEntry, prepareList, prepareStmt, arithmetic, assignment]; rfl

-- A compound index keeps its compound capture protocol, while its expression wraps.
example : prepareEntry true [.opAssign .add (.index (.name "xs") arithmetic) (.num 1)] =
    [.opAssign .add (.index (.name "xs")
      (.binop .addW (.name "a") (.name "b"))) (.num 1)] := by simp only [prepareEntry, prepareList, prepareStmt, arithmetic, assignment]; rfl

-- Loop structure and its arbitrary specification survive the prepass.
example (spec : RawLoopSpec) :
    prepareEntry true [.loop spec arithmetic [assignment]] =
      [.loop spec (.binop .addW (.name "a") (.name "b"))
        [.assign (.name "z") (.binop .addW (.name "a") (.name "b"))]] := by simp only [prepareEntry, prepareList, prepareStmt, arithmetic, assignment]; rfl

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

-- Atomic entry repairs retain occupied names and original explicit-W captures.
private def captureState (versioned : Bool) (n : Nat) (raw := [assignment]) (occupied := true) : Except String Nat :=
  letI : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
  let C : Contract := { vars := [] }
  let action := if versioned then Solidity.UncheckedEntryV2.elabStmtsP C raw
    else Solidity.elabStmtsP C raw
  let Γ : ECtx := [("z", .val .int n), ("a", .val .int n), ("b", .val .int n)] ++
    (if occupied then [("se0", .val .int n)] else [])
  (action.runFrom { funs := [], unchecked := true } (Γ, 0)).bind fun (p, st) =>
    (SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx p).map (fun _ => st.2)
#guard (match captureState false 256 with | .ok 0 => true | _ => false)
#guard (match captureState true 256 with | .ok 0 => true | _ => false)
#guard (match captureState false 8 with | .ok 0 => true | _ => false)
#guard (match captureState true 8 with | .ok 0 => true | _ => false)
private def literalAssignment : RawStmt := .assign (.name "z") (.binop .add (.name "a") (.num 1))
#guard (match captureState false 8 [literalAssignment], captureState true 8 [literalAssignment] with
  | .ok 0, .ok 0 => true | _, _ => false)
#guard (match captureState false 256 [.assign (.name "z") (.binop .addW (.name "a") (.name "b")), .assign (.name "z") (.name "se2")] false with | .ok _ => true | _ => false)
#guard (match captureState true 256 [.assign (.name "z") (.binop .addW (.name "a") (.name "b")), .assign (.name "z") (.name "se2")] false,
  captureState false 256 [.assign (.name "z") (.binop .addW (.name "a") (.name "b")), .assign (.name "z") (.name "se2")] false with
  | .ok actual, .ok expected => actual == expected
  | _, _ => false)

#guard (match captureState false 8 [.block [assignment]], captureState true 8 [.block [assignment]] with
  | .ok 0, .ok 0 => true | _, _ => false)
#guard (match captureState false 8 [.ite (.bool true) [assignment] []], captureState true 8 [.ite (.bool true) [assignment] []] with
  | .ok 0, .ok 0 => true | _, _ => false)

-- Public helper export has no width, canonicality or admission premise.
#check @updateStmt_context
example (C : Contract) (s : RawStmt) (sc : ElabScope) (h : sc.unchecked = false) :
    (Solidity.UncheckedEntryV2.elabStmtP C s).run sc = (Solidity.elabStmtP C s).run sc :=
  elabStmtP_checked C s sc h
#check @elabStmtsP_checked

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

-- Executable regressions traverse the actual lowering, elaboration and placement
-- computations. They are intrinsic-run checks, not Source simulation or EVM claims.
private def execute (unc : Bool) (p : PrimTy) (width : Nat) (av bv : Int) (body : List RawStmt)
    (funs : List (Solidity.Name × FunDecl) := []) (order : EvalOrder := {}) (occupied := false) (targetWidth : Option Nat := none) :
    Except String (Option THalt) :=
  letI : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
  do
    let C : Contract := { vars := [], funs := funs, evalOrder := order }
    let operandA ← if h : p.inRange av = true then pure (PrimTy.ofLit p av h)
      else throw "invalid test operand a"
    let operandB ← if h : p.inRange bv = true then pure (PrimTy.ofLit p bv h)
      else throw "invalid test operand b"
    let locals : ECtx := [("z", .val p (targetWidth.getD width)), ("a", .val p width),
      ("b", .val p width)]
    let action : ElabM (SProg C) := do
      let lowered ← lowerLoops none body
      Solidity.UncheckedEntryV2.elabStmtsP C
        (if occupied then .decl (.named "int8") "se0" (some (.num 0)) :: lowered else lowered)
    let emitted ← action.runFrom' { funs := funs, unchecked := unc } (locals, 0)
    let ⟨_, code⟩ ← SProg.chain [.user "z", .user "a", .user "b"]
      [.val p, .val p, .val p] emitted
    let initial := (((State.init C).push (t := .val p) operandB).push
      (t := .val p) operandA).push (t := .val p) (PrimTy.dflt p)
    pure (code.runF 200 initial).halt?

private def expectZ (n : Int) : RawStmt :=
  .require (.binop .eqB (.name "z")
    (if n < 0 then .unop .neg (.num n.natAbs) else .num n.toNat))

private def compound (op : BinOp) (expected : Int) : List RawStmt :=
  [.assign (.name "z") (.name "a"), .opAssign op (.name "z") (.name "b"), expectZ expected]

-- Original explicit wrapping still truncates after preserving legacy captures.
#guard (match execute true .int 256 (2^255-1) 1
  [.assign (.name "z") (.binop .addW (.name "a") (.name "b")), expectZ (-(2^255))]
  with | .ok none => true | _ => false)
#guard (match execute true .uint 8 255 1
  [.assign (.name "z") (.binop .addW (.name "a") (.name "b")), expectZ 0]
  with | .ok none => true | _ => false)

#guard (match execute true .int 8 127 1 [assignment, expectZ (-128)] [] {} true
  with | .ok none => true | _ => false)
#guard (match execute true .int 8 127 1 [literalAssignment, expectZ (-128)] [] {} true
  with | .ok none => true | _ => false)
#guard (match execute true .int 256 (2^255-1) 1 [assignment, expectZ (-(2^255))]
  with | .ok none => true | _ => false)
#guard (match execute true .int 8 127 1 [assignment, expectZ (-128)] [] {} false (some 256)
  with | .ok none => true | _ => false)

-- An aliased read distinguishes the two supported operand schedules.
private def scheduled : RawStmt := .assign (.name "z")
  (.binop .add (.incDec .postInc (.name "a")) (.name "a"))
#guard (match execute true .int 256 5 0 [scheduled, expectZ 10] with | .ok none => true | _ => false)
#guard (match execute true .int 256 5 0 [scheduled, expectZ 11] [] .viaIR with | .ok none => true | _ => false)

-- Exact intrinsic outcomes from the actual versioned producer.
#guard (match execute false .uint 256 2 3 [assignment, expectZ 5] with | .ok (none) => true | _ => false)
#guard (match execute true .uint 256 2 3 [assignment, expectZ 5] with | .ok (none) => true | _ => false)
#guard (match execute false .uint 256 (2^256-1) 1 [assignment] with | .ok (some .revert) => true | _ => false)
#guard (match execute true .uint 256 (2^256-1) 1 [assignment, expectZ 0] with | .ok (none) => true | _ => false)
#guard (match execute true .uint 256 (2^256-1) 1 [.checked .checking [assignment]] with | .ok (some .panic) => true | _ => false)
#guard (match execute true .uint 8 255 1 [assignment, expectZ 0] with | .ok (none) => true | _ => false)
#guard (match execute false .uint 8 255 1 [assignment] with | .ok (some .revert) => true | _ => false)
#guard (match execute true .uint 8 255 1 [.assign (.name "z") (.name "a"),
  .opAssign .add (.name "z") (.name "b"), expectZ 0] with | .ok (none) => true | _ => false)

-- Signed wide loop admission: no synthetic statement prelude is allowed.
#guard (match execute false .int 256 1 2
  [.loop {} (.binop .lt arithmetic (.num 0)) []] with | .ok (none) => true | _ => false)
#guard (match execute true .int 256 1 2
  [.loop {} (.binop .lt arithmetic (.num 0)) []] with | .ok (none) => true | _ => false)
-- Preserve the index before the assigned increment changes z.
private def aliasIncrement : List RawStmt :=
  [.declMemory (.array (.named "uint8")) "xs"
      (some (.newArr (.array (.named "uint8")) (.num 1))),
   .assign (.index (.name "xs") (.num 0)) (.num 1),
   .assignIncDec (.name "z") .postInc (.index (.name "xs") (.name "z")),
   expectZ 1,
   .require (.binop .eqB (.index (.name "xs") (.num 0)) (.num 2))]
#guard (match execute true .uint 8 0 0 aliasIncrement with | .ok (none) => true | _ => false)
#guard (match execute true .uint 8 5 2 [.assign (.name "z") (.name "a"),
  .opAssign .div (.name "z") (.name "b"), expectZ 2] with | .ok (none) => true | _ => false)
#guard (match execute true .uint 8 5 0 [.assign (.name "z") (.name "a"),
  .opAssign .div (.name "z") (.name "b")] with | .ok (some .revert) => true | _ => false)

#guard (match execute true .int 256 (2^255-1) 1
    [.loop {} (.binop .lt arithmetic (.num 0))
      [.assign (.name "z") (.num 1), .brk], expectZ 1] with
  | .ok none => true | _ => false)


-- These full-pipeline checks replace the earlier isolated wrapping/bump probes.
#guard (match execute true .uint 8 0 1 (compound .sub 255) with | .ok none => true | _ => false)
#guard (match execute true .uint 8 128 2 (compound .mul 0) with | .ok none => true | _ => false)
#guard (match execute true .int 8 127 1 (compound .add (-128)) with | .ok none => true | _ => false)
#guard (match execute true .int 8 (-128) (-1) (compound .div (-128)) with | .ok none => true | _ => false)
#guard (match execute true .int 256 (-(2^255)) (-1) (compound .div (-(2^255))) with | .ok none => true | _ => false)
#guard (match execute true .int 8 1 0
    [.assign (.name "z") (.name "a"), .opAssign .div (.name "z") (.name "b")] with | .ok (some .revert) => true | _ => false)
#guard (match execute true .uint 8 255 0 [.assign (.name "z") (.name "a"),
  .assignIncDec (.name "z") .postInc (.name "z"), expectZ 255] with | .ok none => true | _ => false)
#guard (match execute true .uint 8 255 0 [.assign (.name "z") (.name "a"),
  .assignIncDec (.name "z") .preInc (.name "z"), expectZ 0] with | .ok none => true | _ => false)
#guard (match execute true .uint 8 255 0 [.assignIncDec (.name "z") .postInc (.name "a"),
  expectZ 255, .require (.binop .eqB (.name "a") (.num 0))] with | .ok none => true | _ => false)


#guard (match execute true .uint 8 255 1
    [.assign (.name "z") (.binop .add (.incDec .postInc (.name "a")) (.name "b")),
     expectZ 0, .require (.binop .eqB (.name "a") (.num 0))] with | .ok none => true | _ => false)
#guard (match execute true .int 256 1 2
    [.loop {} (.binop .lt (.binop .add (.call "int" [.name "a"]) (.name "b")) (.num 0)) []] with
  | .error msg => msg.endsWith "and is evaluated again each iteration" | _ => false)
private def checkedCallee : FunDecl :=
  { params := [("x", .prim .uint)], rets := [("y", .prim .uint)],
    body := [.ret (some (.binop .add (.name "x") (.num 1)))] }
#guard (match execute true .uint 256 (2^256-1) 1
    [.assign (.name "z") (.call "f" [.name "a"])] [("f", checkedCallee)] with
  | .ok (some .revert) => true | _ => false)

end Solidity.Examples.Lowering.Sim.UncheckedEntryV2
