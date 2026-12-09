import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistTernary

/-! # Ternary counter-floor controls

These controls execute the actual total `hoistWith` arm with explicit callbacks.
They compare complete successful outputs, including locals, counter and memo.
The callbacks stand in for recursive elaboration: these are kernel checks of
this arm, not a proof of the recursive knot or a claim about external EVM runs.
-/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistTernary

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
open Semantics

variable (C : Contract) [FreshNames]

/-- `condition ? hex"" : hex""` allocates its memory capture, then the
statement callback allocates another name. Neither allocation is rolled back. -/
theorem strings_allocate (rc : ElabRec C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) :
    run (hoistWith C {rc with
      hoist := fun _ => pure ([], .bool true),
      elabStmtsP := fun _ => do let _ ← freshCapture "se"; pure []}
      (.ternary (.name "condition") (.bytesLit []) (.bytesLit []))) sc st memo =
      .ok ((([], .name (toString (Var.fresh "mv" st.2))), (st.1, st.2 + 1 + 1)), memo) := rfl

/-- A downstream consumer discharges the allocating callbacks and applies the
arm export. The unchanged fields retain their original local obligations. -/
theorem strings_floor (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc) :
    Above n (hoistWith C {rc with
      hoist := fun _ => pure ([], .bool true),
      elabStmtsP := fun _ => do let _ ← freshCapture "se"; pure []}
      (.ternary (.name "condition") (.bytesLit []) (.bytesLit []))) := by
  refine hoistWith_ternary_above C n _ ?_ _ _ _ _ rfl
  refine ⟨(fun _ => above_pure _ _), hr.hoistBinop, hr.hoistArgs,
    hr.abiMemBytes, hr.abiDecodeBytes, hr.abiEncode, hr.hoistCallArgs,
    hr.elabCall, hr.elabMemCall, hr.elabStorageCall, ?_⟩
  intro _
  exact above_bind (above_of_keeps (keeps_freshCapture _) n)
    (fun _ => above_pure _ _)

/-- The selected condition survives, while the scalar type probe advances five
indices and overwrites both memo tables. The probe's changes must be restored. -/
private def scalarProbe : RawExpr → ElabM (SProg C × RawExpr)
  | .call "condition" [] => fun _ st memo =>
    .ok ((([], .bool true), (st.1, st.2 + 3)), memo)
  | .call "payload" [] => fun sc st _ =>
    .ok ((([], .bool false), (st.1, st.2 + 5)),
      { starts := [(calleeKey "probe" false sc, st.2)], bodies := [] })
  | _ => throw "unexpected probe"

/-- `condition() ? payload() : unselected()` captures at entry+3, not entry+8;
its final complete memo is the incoming memo, including arbitrary saved bodies. -/
theorem scalar_probe_restores (rc : ElabRec C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) :
    run (hoistWith C {rc with hoist := scalarProbe C, elabStmtsP := fun _ => pure []}
      (.ternary (.call "condition" []) (.call "payload" []) (.call "unselected" [])))
      sc st memo =
      .ok ((([], .name (toString (Var.fresh "se" (st.2 + 3)))), (st.1, st.2 + 3 + 1)), memo) := by
  change ((if (_ : Bool) then _ else _) : ElabM (SProg C × RawExpr))
    sc (st.1, st.2 + 3) memo = _
  simp only [RawExpr.hasCall, RawExpr.any, List.attach_nil, List.any_nil,
    Bool.true_or, Bool.or_true, ↓reduceIte]
  have hb : synthM C (.bool false) = (do
      let Γ ← nctx
      pure ⟨Γ, TExpr.val .bool (.simple (.bool false))⟩) := by
    simp only [synthM, synth]
    rfl
  change (synthM C (.bool false) sc (st.1, st.2 + 3 + 5)
    { starts := [(calleeKey "probe" false sc, st.2 + 3)], bodies := [] } >>= _) = _
  rw [hb]
  rfl

/-- Omitting the statement-callback obligation is unsound: the strings arm
successfully returns the allocated name while that callback resets its counter. -/
theorem bad_statement_run (rc : ElabRec C) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) :
    run (hoistWith C {rc with
      hoist := fun _ => pure ([], .bool true),
      elabStmtsP := fun _ => do modify fun s => (s.1, 0); pure []}
      (.ternary (.name "condition") (.bytesLit []) (.bytesLit []))) sc st memo =
      .ok ((([], .name (toString (Var.fresh "mv" st.2))), (st.1, 0)), memo) := rfl

/-- A successful counterexample separates the leaf theorem from an unconditional
floor claim on arbitrary callbacks. It is not a new whole-run premise. -/
theorem bad_statement_not_above (rc : ElabRec C) (sc : ElabScope) :
    ¬ Above 1 (hoistWith C {rc with
      hoist := fun _ => pure ([], .bool true),
      elabStmtsP := fun _ => do modify fun s => (s.1, 0); pure []}
      (.ternary (.name "condition") (.bytesLit []) (.bytesLit []))) := by
  intro h
  exact Nat.not_succ_le_zero 0
    (h sc ([], 1) {} _ ([], 0) {} (Nat.le_refl _)
      (bad_statement_run C rc sc ([], 1) {}))

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistTernary
