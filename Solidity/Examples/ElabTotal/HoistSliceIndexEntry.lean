import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Hoist
import Solidity.Semantics.Run

/-! Kernel-checked controls for the actual slice-index entry, including a
runtime bounds failure (distinct from a guard elaboration failure). -/
namespace Solidity.Examples.ElabTotal.HoistSliceIndexEntry
open Solidity Semantics ElabAgree ElabAgree.HoistConditional

private def C0 : Contract := { vars := [] }
private abbrev Knot0 := DecodeKnot C0
private def sc0 : ElabScope := { funs := [] }
private def silent : Knot0 := fun _ => throw "unexpected callback"
private def rank : ElabV2.Call → ElabScope → Nat := fun _ _ => 0
private def request (len ix : RawExpr) : ElabV2.Call :=
  .hoist (.call "#sliceIndex" [.num 0, len, ix, .num 99])
private def bound (bad : Bool) : Val C0 [] .bool :=
  .binop (p := .uint) .lt rfl rfl
    (.simple (.lit (if bad then 9 else 2) (by cases bad <;> decide)))
    (.simple (.lit (if bad then 2 else 9) (by cases bad <;> decide)))

/-- A direct literal reaches no declaration and preserves the counter/memo. -/
theorem direct_run : knotF C0 silent (request (.num 9) (.num 2)) sc0 ([], 4) {} =
    .ok ((([.of (ECtx.toNCtx []) (.require (bound false))], .num 2), ([], 4)), {}) := by
  change (do
    let guard ← checkIn C0 (ECtx.toNCtx []) .bool (.binop .lt (.num 2) (.num 9))
    pure ([SStmt.of (ECtx.toNCtx []) (.require guard)], RawExpr.num 2)) sc0 ([], 4) {} = _
  simp only [checkIn, check, checkVia, synth]
  rfl

/-- A failing numeric bound still emits its guard in the complete result. -/
theorem failing_bound_run : knotF C0 silent (request (.num 2) (.num 9)) sc0 ([], 4) {} =
    .ok ((([.of (ECtx.toNCtx []) (.require (bound true))], .num 9), ([], 4)), {}) := by
  change (do
    let guard ← checkIn C0 (ECtx.toNCtx []) .bool (.binop .lt (.num 9) (.num 2))
    pure ([SStmt.of (ECtx.toNCtx []) (.require guard)], RawExpr.num 9)) sc0 ([], 4) {} = _
  simp only [checkIn, check, checkVia, synth]
  rfl

/-- The emitted guard rejects the out-of-range index under intrinsic execution. -/
theorem failing_bound_reverts (σ : State C0 []) :
    TRun.require (bound true) σ = .error .revert := by
  rfl

private def successful (capture : Bool) : Knot0 := fun entry => match entry with
  | .hoist (.call "index" []) => do
    modify fun (Γ, q) => (Γ, q + 3)
    modifyThe CallMemo fun m => { m with starts := ("index", 3) :: m.starts }
    pure ([], if capture then .binop .add (.num 1) (.num 2) else .num 0)
  | .stmt (.decl (.named "uint") x (some (.binop .add (.num 1) (.num 2)))) => do
    modify fun (Γ, q) => ((x, .val .uint) :: Γ, q + 2)
    modifyThe CallMemo fun m => { m with starts := ("hold", 2) :: m.starts }
    pure []
  | .hoist (.call "length" []) => do
    modify fun (Γ, q) => (Γ, q + 5)
    modifyThe CallMemo fun m => { m with starts := ("length", 5) :: m.starts }
    pure ([], .num 9)
  | .hoist (.call "sum" []) => do
    modify fun (Γ, q) => (Γ, q + 7)
    modifyThe CallMemo fun m => { m with starts := ("sum", 7) :: m.starts }
    pure ([], .num 10)
  | _ => throw "unexpected callback"

/-- The parent export preserves the complete successful captured run under
an admitting cut; this control consumes the existing export directly. -/
theorem captured_cut_run :
    knotF C0 (successful true) (request (.call "length" []) (.call "index" [])) sc0 ([], 4) {} =
      knotF C0 (ElabV2.cut rank 1 (successful true))
        (request (.call "length" []) (.call "index" [])) sc0 ([], 4) {} := by
  apply sliceIndex_entry_cut_run rank 1 (successful true)
  refine ⟨?_, ?_, ?_⟩
  · intros; exact Nat.zero_lt_succ 0
  · intros; exact Nat.zero_lt_succ 0
  · intros; constructor <;> (intros; exact Nat.zero_lt_succ 0)

/-- The direct callback route reaches index, length and addition in order;
all their counter and memo updates survive. -/
theorem direct_callbacks :
    (match knotF C0 (successful false)
      (.hoist (.call "#sliceIndex" [.call "sum" [], .call "length" [], .call "index" [], .num 99]))
      sc0 ([], 4) {} with
    | .ok (((P, .num 10), ([], 19)), memo) =>
      P.length == 1 && memo.starts == [("sum", 7), ("length", 5), ("index", 3)]
    | _ => false) = true := by
  conv => lhs; pattern knotF _ _ _ _ _ _; whnf
  simp only [Bool.false_eq_true, if_false]
  simp only [checkIn, check, checkVia, synth]
  rfl

/-- A false runtime bound does not skip elaborating the reached addition:
the emitted guard precedes the sum, whose callback effects remain observable. -/
theorem failing_bound_continuation :
    (match knotF C0 (successful false)
      (.hoist (.call "#sliceIndex" [.call "sum" [], .num 0, .call "index" [], .num 99]))
      sc0 ([], 4) {} with
    | .ok (((P, .num 10), ([], 14)), memo) =>
      P.length == 1 && memo.starts == [("sum", 7), ("index", 3)]
    | _ => false) = true := by
  conv => lhs; pattern knotF _ _ _ _ _ _; whnf
  simp only [Bool.false_eq_true, if_false]
  simp only [checkIn, check, checkVia, synth]
  rfl

/-- A successful capture uses the fresh declaration's context, counter and
memo for the length and returns the held name after the bounds guard. -/
theorem captured_success :
    (match knotF C0 (successful true)
      (request (.call "length" []) (.call "index" [])) sc0 ([], 4) {} with
    | .ok (((P, .name x), (Γ, 15)), memo) =>
      P.length == 1 && x == toString (Var.fresh "se" 7) &&
      Γ == [(toString (Var.fresh "se" 7), .val .uint)] &&
      memo.starts == [("length", 5), ("hold", 2), ("index", 3)]
    | _ => false) = true := by
  conv => lhs; pattern knotF _ _ _ _ _ _; whnf
  simp only [checkIn, check, checkVia, synth]
  rfl

/-- A malformed length fails in `checkIn`; the sum callback's error cannot
replace this guard refusal. -/
theorem malformed_bound :
    (match knotF C0 silent
      (.hoist (.call "#sliceIndex" [.call "sum" [], .bool true, .num 0, .num 99]))
      sc0 ([], 4) {} with
    | .error msg => msg != "unexpected callback"
    | _ => false) = true := by
  conv => lhs; pattern knotF _ _ _ _ _ _; whnf
  simp only [checkIn, check, checkVia, synth]
  rfl

#print axioms Solidity.ElabAgree.HoistConditional.sliceIndex_entry_cut_run
#print axioms captured_cut_run
#print axioms direct_run
#print axioms failing_bound_run
#print axioms failing_bound_reverts
#print axioms direct_callbacks
#print axioms failing_bound_continuation
#print axioms captured_success
#print axioms malformed_bound

end Solidity.Examples.ElabTotal.HoistSliceIndexEntry
