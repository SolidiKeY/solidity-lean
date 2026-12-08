import Solidity.Syntax.Elab.UncheckedPublicEntryV2

/-! Controls for the callback functional. These deliberately exercise supplied
callbacks; they do not claim a recursively closed public entry. -/
namespace Solidity.Examples.ElabTotal.UncheckedPublicEntryV2
open Solidity.UncheckedPublicEntryV2

private def C : Contract := { vars := [] }

/-- A callback detects branch mode and changes both context and counter. -/
private def observe : RawStmt → ElabM (SProg C) := fun _ => do
  let sc ← read
  unless sc.unchecked && !sc.top do throw "wrong callback scope"
  let (_, n) ← get
  set (([("branch-local", .val .int 8)] : ECtx), n + 3)
  pure []

private def inputs : Callbacks C where
  hoistCall := fun _ => throw "unexpected hoist callback"
  statement := observe
  callRet := fun _ _ _ _ _ _ _ _ => throw "unexpected call callback"

/-- `unchecked { ; }` actually calls the observer under both mode changes,
restores all caller locals, retains the changed counter and preserves memo. -/
theorem unchecked_observer (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    (callbacks C inputs).elabStmt1 (.unchecked [.eval [.num 0]])
      { funs := [], top := true, unchecked := false } (Γ,n) memo =
      .ok (([], (Γ,n+3)), memo) := by
  rw [unchecked_run]
  simp only [uncheckStmts, RawExpr.uncheck]
  rfl

/-- The same observer fails outside unchecked mode; the exact error escapes
through the assembled branch with no replacement by a default callback. -/
theorem checked_observer_error (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    (callbacks C inputs).elabBranch [.eval [.num 0]]
      { funs := [], top := true, unchecked := false } (Γ,n) memo =
      .error "wrong callback scope" := rfl

/-- An empty unchecked body restores the complete caller state and memo. -/
theorem empty_unchecked (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    (callbacks C inputs).elabStmt1 (.unchecked []) sc (Γ,n) memo =
      .ok (([], (Γ,n)), memo) := by
  rw [unchecked_run]
  simp only [uncheckStmts, RawExpr.uncheck]
  rfl

/-- The same control enters the actual guarded statement functional, so
preprocessing and the closed statement body cannot bypass the observer. -/
theorem functional_unchecked_observer (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    statementWith C inputs (.unchecked [.eval [.num 0]])
      { funs := [], top := true, unchecked := false } (Γ,n) memo =
      .ok (([], (Γ,n+3)), memo) := by
  rw [statementWith_unchecked]
  exact unchecked_observer Γ n memo

/-- Actual chain placement consumes the observer's output and preserves its
counter together with the caller context and arbitrary memo. -/
theorem placed_observer (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    (callbacks C inputs).elabScope Γ.toNCtx [.eval [.num 0]]
      { funs := [], top := true, unchecked := true } (Γ,n) memo =
      .ok ((⟨Γ.toNCtx.ctx, .nil⟩, (Γ,n+3)), memo) := rfl

/-- A syntax-sensitive callback records entry and emits a nonempty sentinel. -/
private def preparedInputs : Callbacks C := { inputs with statement := fun s => do
  unless s matches .opAssign .addW (.name "x") (.num 1) do
    throw "callback received unprepared syntax"
  let (_, n) ← get
  set (([] : ECtx), n + 5)
  modifyThe CallMemo fun m => {m with starts := ("prepared", n) :: m.starts}
  pure [.of [] .assumeFalse] }

/-- Actual unchecked preprocessing converts add to addW before dispatch,
and the complete result keeps the callback's memo mutation and counter. -/
theorem prepared_callback (n : Nat) (memo : CallMemo) :
    statementWith C preparedInputs (.unchecked [.opAssign .add (.name "x") (.num 1)])
      { funs := [], top := true } ([],n) memo =
      .ok (([.of [] .assumeFalse], ([],n+5)),
        {memo with starts := ("prepared",n) :: memo.starts}) := by
  rw [statementWith_unchecked, unchecked_run]
  simp only [uncheckStmts, RawExpr.uncheck]
  rfl

/-- A preprocessing error wins over the callback's distinct syntax error. -/
theorem preprocessing_error (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    statementWith C preparedInputs (.unchecked [.checked .checking []])
      { funs := [], top := true } (Γ,n) memo =
      .error "`checked { … }` inside `unchecked { … }`: its operations wrap there" := by
  rw [statementWith_unchecked, unchecked_run]
  simp only [uncheckStmts, RawExpr.uncheck]
  rfl

/-- Nonempty actual chain placement retains both memo fields and the final
counter. The sentinel tests placement, not signed-negation semantics. -/
theorem nonempty_placement (n : Nat) (memo : CallMemo) :
    (callbacks C preparedInputs).elabScope [] [.opAssign .addW (.name "x") (.num 1)]
      { funs := [], unchecked := true } ([],n) memo =
      .ok ((⟨[], .cons .assumeFalse .nil⟩, ([],n+5)),
        {memo with starts := ("prepared",n) :: memo.starts}) := by
  rfl

end Solidity.Examples.ElabTotal.UncheckedPublicEntryV2
