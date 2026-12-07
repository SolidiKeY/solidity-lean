import Solidity.Syntax.Elab.Stmt
import Solidity.Syntax.Quote
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerNegation
/-! Kernel controls for quoted actual unchecked signed-negation output.
The elaboration command executes the published producer and quotes its result;
these controls do not prove an ElaborationReceipt. In these fixtures, the
producer retains two cast locals, so its program is not the single assignment required by the local
negation simulation theorem. Production binding toward `Solidity.Goals.loweringBySimulationV3` remains a
separate obligation. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerNegation
private def C : Contract := { vars := [] }
private def locals : ECtx := [("z", .val .int 8), ("a", .val .int 8)]
private def Γ : Ctx := [.val .int, .val .int]
private structure Captured where
  program : Blk C Γ
  lowerCounter : Nat
  counter : Nat
  lowerLocals : ECtx
  finalLocals : ECtx
  lowerMemo : CallMemo
  finalMemo : CallMemo

open Lean Elab Term in
elab "capture_unchecked_negation_control%" n:num : term => do
  let alias := n.getNat == 1
  letI : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
  let raw : List RawStmt := [.unchecked [.assign (.name (if alias then "a" else "z")) (.unop .neg (.name "a"))]]
  let loweredResult := (((lowerLoops none raw).run { funs := [] }).run (locals, 0)).run {}
  match loweredResult with
  | .error e => throwError "lowering refused: {e}"
  | .ok ((lowered, st), memo) => do
    if st.1 ≠ locals then throwError "lowering changed named locals"
    if !memo.starts.isEmpty || !memo.bodies.isEmpty then throwError "lowering changed memo"
    let elabResult := (((elabStmtsP C lowered).run { funs := [] }).run st).run memo
    match elabResult with
    | .error e => throwError "elaboration refused: {e}"
    | .ok ((ss, after), finalMemo) => do
      if after.1 ≠ locals then throwError "elaboration did not restore named locals"
      if !finalMemo.starts.isEmpty || !finalMemo.bodies.isEmpty then
        throwError "elaboration changed memo"
      match SProg.chain locals.toNCtx.names Γ ss with
      | .error e => throwError "placement refused: {e}"
      | .ok p => do
        let (pe, ge, de) := Prog.quoteShared (mkConst ``C) p.2
        let family := mkLambda `Δ BinderInfo.default (mkConst ``Ctx)
          (mkAppN (mkConst ``Prog) #[mkConst ``C, ge, mkBVar 0])
        let block := mkAppN (mkConst ``Sigma.mk [0,0]) #[mkConst ``Ctx, family, de, pe]
        let emptyMemo ← elabTerm (← `(show CallMemo from {})) none
        return mkAppN (mkConst ``Captured.mk) #[block, toExpr st.2, toExpr after.2,
          mkConst ``locals, mkConst ``locals, emptyMemo, emptyMemo]
-- The producer execution above is external; only the quoted data below is kernel checked.
private def actual : Captured := capture_unchecked_negation_control% 0
private def aliased : Captured := capture_unchecked_negation_control% 1
private theorem snapshots :
    actual.lowerCounter = 0 ∧ actual.counter = 2 ∧
    actual.lowerLocals = locals ∧ actual.finalLocals = locals ∧
    actual.lowerMemo = ({} : CallMemo) ∧ actual.finalMemo = ({} : CallMemo) ∧
    aliased.lowerCounter = 0 ∧ aliased.counter = 2 ∧
    aliased.lowerLocals = locals ∧ aliased.finalLocals = locals ∧
    aliased.lowerMemo = ({} : CallMemo) ∧ aliased.finalMemo = ({} : CallMemo) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
#print axioms snapshots
private theorem actual_context : actual.program.1 = [.val .int, .val .uint, .val .int, .val .int] := rfl
private theorem not_local_theorem_context : actual.program.1 ≠ Γ := by decide
#print axioms actual_context
#print axioms not_local_theorem_context
private def Δ : Ctx := [.val .int, .val .uint, .val .int, .val .int]
private def ordinaryProgram : Prog C Γ Δ := actual.program.2
private def aliasProgram : Prog C Γ Δ := aliased.program.2
/-- The quoted output has the capture adapter's shape, not an in-place
arithmetic assignment. This is kernel equality of the quoted syntax only. -/
theorem ordinary_capture_shape : ∃ unsignedName signedName first second,
    ordinaryProgram = Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.captures
      unsignedName signedName .here first second := by
  exact ⟨_, _, _, _, rfl⟩
theorem alias_capture_shape : ∃ unsignedName signedName first second,
    aliasProgram = Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.captures
      unsignedName signedName (.there .here) first second := by
  exact ⟨_, _, _, _, rfl⟩
#print axioms ordinary_capture_shape
#print axioms alias_capture_shape
private def start (x : Int) (hx : PrimTy.int.inRange x = true) : State C Γ :=
  ((State.init C).push (t := .val .int) ⟨x, hx⟩).push (t := .val .int) ⟨0, by decide⟩
/-- All target fields survive; both temporary values remain in the final context. -/
private def finish (target : State C Γ) (out : Idx Γ (.val .int))
    (u : PrimTy.uint.Denote) (v : PrimTy.int.Denote) : Out C target.H Δ :=
  ⟨((target.setLocal out v).push (t := .val .uint) u).push (t := .val .int) v,
    List.prefix_refl _⟩
theorem ordinary_state (fuel : Nat) :
    ordinaryProgram.runF fuel (start 7 (by decide)) =
      .ok (finish (start 7 (by decide)) .here ⟨7, by decide⟩ ⟨-7, by decide⟩) := by
  change ordinaryProgram.run (start 7 _) = _
  rfl
theorem minimum_state (fuel : Nat) :
    ordinaryProgram.runF fuel (start (-128) (by decide)) =
      .ok (finish (start (-128) (by decide)) .here
        ⟨115792089237316195423570985008687907853269984665640564039457584007913129639808, by decide⟩ ⟨-128, by decide⟩) := by
  change ordinaryProgram.run (start (-128) _) = _
  rfl
theorem alias_state (fuel : Nat) :
    aliasProgram.runF fuel (start 7 (by decide)) =
      .ok (finish (start 7 (by decide)) (.there .here) ⟨7, by decide⟩ ⟨-7, by decide⟩) := by
  change aliasProgram.run (start 7 _) = _
  rfl
theorem alias_minimum_state (fuel : Nat) :
    aliasProgram.runF fuel (start (-128) (by decide)) =
      .ok (finish (start (-128) (by decide)) (.there .here)
        ⟨115792089237316195423570985008687907853269984665640564039457584007913129639808, by decide⟩ ⟨-128, by decide⟩) := by
  change aliasProgram.run (start (-128) _) = _
  rfl
#print axioms ordinary_state
#print axioms minimum_state
#print axioms alias_state
#print axioms alias_minimum_state
private def observe (result : TRes (Out C [] Δ)) : Option (Int × Int) :=
  match result with
  | .error _ => none
  | .ok out => some
      ((TEnv.get (.there (.there .here)) out.st.env).val,
       (TEnv.get (.there (.there (.there .here))) out.st.env).val)
theorem ordinary_result :
    observe (Prog.runF 1 ordinaryProgram (start 7 (by decide))) = some (-7, 7) := by
  rw [Prog.runF_eq]
  decide +kernel
theorem minimum_result :
    observe (Prog.runF 1 ordinaryProgram (start (-128) (by decide))) = some (-128, -128) := by
  rw [Prog.runF_eq]
  decide +kernel
theorem alias_result :
    observe (Prog.runF 1 aliasProgram (start 7 (by decide))) = some (0, -7) := by
  rw [Prog.runF_eq]
  decide +kernel
theorem alias_minimum_result :
    observe (Prog.runF 1 aliasProgram (start (-128) (by decide))) = some (0, -128) := by
  rw [Prog.runF_eq]
  decide +kernel
#print axioms ordinary_result
#print axioms minimum_result
#print axioms alias_result
#print axioms alias_minimum_result
end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerNegation
