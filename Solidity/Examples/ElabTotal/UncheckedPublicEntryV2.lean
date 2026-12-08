import Solidity.Syntax.Elab.UncheckedPublicEntryV2
import Solidity.Syntax.Elab.UncheckedNegationComputationV2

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
      .error "wrong callback scope" := by
  rw [(callback_routes C inputs).2.2.1]
  rfl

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
      .ok ((⟨Γ.toNCtx.ctx, .nil⟩, (Γ,n+3)), memo) := by
  rw [scope_run]
  rfl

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

/-- The assembled functional, rather than a detached statement helper, has
the guarded closed-self equation. Recursive fixed-point existence is separate. -/
theorem functional_closed_self (k : Callbacks C) :
    (step C k).statement = UncheckedNegationProducerV2.statementRaw C
      {callbacks C k with elabStmtP := (step C k).statement} :=
  statementWith_closed_self C k

/-- Checked execution through the functional agrees with both frozen arm
applications, for every statement and full input state. -/
theorem checked_two_step (s : RawStmt) (sc : ElabScope) (Γ : ECtx)
    (n : Nat) (memo : CallMemo) (h : sc.unchecked = false) :
    (step C inputs).statement s sc (Γ,n) memo =
      elabStmtPWith C {callbacks C inputs with
        elabStmtP := elabStmtPWith C (callbacks C inputs)} s sc (Γ,n) memo := by
  rw [closure C inputs, ← elabStmtPClosedWith_eq]
  exact statementWith_checked C inputs s sc Γ n memo h

/-- A caller-written signed conversion remains a whole frozen closed action. -/
theorem caller_conversion (args : List RawExpr) :
    (step C inputs).statement (.assign (.name "x") (.call "int8" args)) =
      elabStmtPClosedWith C (callbacks C inputs) (.assign (.name "x") (.call "int8" args)) :=
  statementWith_cast C inputs (.name "x") "int8" args

/-- Unmatched block dispatch preserves the whole closed action and its errors. -/
theorem unmatched_block (ss : List RawStmt) (sc : ElabScope) (Γ : ECtx)
    (n : Nat) (memo : CallMemo) :
    (step C inputs).statement (.block ss) sc (Γ,n) memo =
      elabStmtPClosedWith C (callbacks C inputs) (.block ss) sc (Γ,n) memo :=
  statementWith_dispatch C inputs (.block ss) sc Γ n memo

/-- The panic producer invokes the supplied call-return callback, including
its exact error, rather than substituting the old recursive call entry. -/
theorem panic_call_error (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    (panicProducerWithCallbacks C inputs.statement inputs.callRet).elabCallRet
      "callee" [] none 8 false false false false sc (Γ,n) memo =
      .error "unexpected call callback" := by
  rw [(panic_routes C inputs).1]
  rfl

open UncheckedNegationProducerV2 in
/-- Every supported width and arbitrary metadata: actual explicit unchecked
execution retains the caller context, final counter, memo and exact fit errors. -/
theorem negation_complete_state [FreshNames] (D : Contract) (k : Callbacks D)
    (Γ : ECtx) (d a : String) (m n counter : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (rd ra : List (String × Nat))
    (ia id : Idx Γ.toNCtx.ctx (.val .int))
    (ha : rawFind Γ a = some ⟨.val .int n ra,ia⟩)
    (hd : rawFind Γ d = some ⟨.val .int m rd,id⟩) (sc : ElabScope) (memo : CallMemo) :
    let mode := {sc with unchecked := true, top := false}
    let j := start D Γ mode d a counter
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::(toString (Var.fresh "se" j),.val .uint 256)::Γ
    statementWith D (step D k) (.unchecked [.assign (.name d) (.unop .neg (.name a))])
      sc (Γ,counter) memo = (do
        fitCheck D after .int m (.name y)
        pure ((emitted D Γ n j ia id,(Γ,j+2)),memo)) := by
  have la := rawFind_type Γ a
  have ld := rawFind_type Γ d
  rw [ha] at la
  rw [hd] at ld
  dsimp only
  rw [unchecked_negation D k Γ d a m n counter rd ra sc memo ld.symm la.symm,
    uncheckedScope_run, produceRaw_run D (callbacks D k) Γ d a n m counter valid ra rd ia id ha hd]
  simp only [bind_assoc, pure_bind]

/-- Canonically aliased spellings traverse real unchecked placement, keeping
raw source resolution and arbitrary initial memo rather than a callback premise. -/
theorem alias_unchecked_placement (k : Callbacks C) (counter : Nat) (memo : CallMemo) :
    let Γ : ECtx := [("se01",.val .int 8),("se1",.val .int 8)]
    (callbacks C (step C (step C k))).elabScope Γ.toNCtx
      [.unchecked [.assign (.name "se01") (.unop .neg (.name "se1"))]]
      {funs := [], top := true} (Γ,counter) memo = (do
        let ((program, st), mm) ← UncheckedNegationProducerV2.placedRaw C (callbacks C k)
          8 "se01" "se1" {funs := [], unchecked := true, top := false} Γ counter memo
        pure ((program,(Γ,st.2)),mm)) := by
  exact unchecked_negation_placed C k _ "se01" "se1" 8 8 counter [] [] _ memo rfl rfl

end Solidity.Examples.ElabTotal.UncheckedPublicEntryV2

namespace Solidity.Examples.ElabTotal.UncheckedPublicEntryV2.ComputationCompatibility
variable [FreshNames]

/-- The extracted lookup preserves exact caller spelling, metadata and physical slot. -/
theorem rawFind_eq (Γ : ECtx) (x : String) : UncheckedNegationProducerV2.rawFind Γ x = UncheckedNegationComputationV2.rawFind Γ x := by
  induction Γ with
  | nil => rfl
  | cons row Γ ih =>
    rcases row with ⟨y,t⟩
    simp only [UncheckedNegationProducerV2.rawFind, UncheckedNegationComputationV2.rawFind, ih]

/-- The raw capture preserves its complete action, including allocation errors. -/
theorem uintCaptureRaw_eq (C : Contract) (a : String) :
    UncheckedNegationProducerV2.uintCaptureRaw C a = UncheckedNegationComputationV2.uintCaptureRaw C a := by
  simp only [UncheckedNegationProducerV2.uintCaptureRaw, UncheckedNegationComputationV2.uintCaptureRaw, rawFind_eq]
  rfl

/-- The extracted writeback preserves width checks, errors and both state layers. -/
theorem assignRaw_eq (C : Contract) (rc : ElabRec C) (d r : String) :
    UncheckedNegationProducerV2.assignRaw C rc d r = UncheckedNegationComputationV2.assignRaw C rc d r := by
  simp only [UncheckedNegationProducerV2.assignRaw, UncheckedNegationComputationV2.assignRaw, rawFind_eq]
  rfl

/-- All returned expression forms preserve the original assignment fallback. -/
theorem assignCapturedRaw_eq (C : Contract) (rc : ElabRec C) (d : String) (r : RawExpr) :
    UncheckedNegationProducerV2.assignCapturedRaw C rc d r = UncheckedNegationComputationV2.assignCapturedRaw C rc d r := by
  cases r <;> simp only [UncheckedNegationProducerV2.assignCapturedRaw, UncheckedNegationComputationV2.assignCapturedRaw, assignRaw_eq]

/-- Extraction preserves the full negation action for every width and callback record. -/
theorem produceRaw_eq (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String) :
    UncheckedNegationProducerV2.produceRaw C rc n d a = UncheckedNegationComputationV2.produceRaw C rc n d a := by
  simp only [UncheckedNegationProducerV2.produceRaw, UncheckedNegationComputationV2.produceRaw, uintCaptureRaw_eq, assignCapturedRaw_eq]
  rfl

/-- The internal hook is identical; this equation does not authorize unguarded installation. -/
theorem withRawHook_eq (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String) :
    UncheckedNegationProducerV2.withRawHook C rc n d a = UncheckedNegationComputationV2.withRawHook C rc n d a := by
  simp only [UncheckedNegationProducerV2.withRawHook, UncheckedNegationComputationV2.withRawHook, produceRaw_eq]
  rfl

/-- The guarded endpoint preserves the complete action on all accepted and unmatched inputs. -/
theorem statementRaw_eq (C : Contract) (rc : ElabRec C) (s : RawStmt) :
    UncheckedNegationProducerV2.statementRaw C rc s = UncheckedNegationComputationV2.statementRaw C rc s := by
  simp only [UncheckedNegationProducerV2.statementRaw, UncheckedNegationComputationV2.statementRaw, withRawHook_eq]
  rfl

example : @UncheckedNegationProducerV2.occupied = @UncheckedNegationComputationV2.occupied := rfl
example : @UncheckedNegationProducerV2.start = @UncheckedNegationComputationV2.start := rfl
example : @UncheckedNegationProducerV2.reserved = @UncheckedNegationComputationV2.reserved := rfl
example : @UncheckedNegationProducerV2.generatedNeg = @UncheckedNegationComputationV2.generatedNeg := rfl
example : @UncheckedNegationProducerV2.originalNeg = @UncheckedNegationComputationV2.originalNeg := rfl
end Solidity.Examples.ElabTotal.UncheckedPublicEntryV2.ComputationCompatibility
