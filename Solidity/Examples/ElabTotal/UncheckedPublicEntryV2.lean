import Solidity.Semantics.Run
import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace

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
theorem rawFind_eq (Γ : ECtx) (x : String) : UncheckedNegationProducerV2.rawFind Γ x = UncheckedNegationComputationV2.rawFind Γ x :=
  Solidity.UncheckedPublicEntryV2.ComputationTransfer.rawFind_eq Γ x

/-- The raw capture preserves its complete action, including allocation errors. -/
theorem uintCaptureRaw_eq (C : Contract) (a : String) :
    UncheckedNegationProducerV2.uintCaptureRaw C a = UncheckedNegationComputationV2.uintCaptureRaw C a :=
  Solidity.UncheckedPublicEntryV2.ComputationTransfer.uintCaptureRaw_eq C a

/-- The extracted writeback preserves width checks, errors and both state layers. -/
theorem assignRaw_eq (C : Contract) (rc : ElabRec C) (d r : String) :
    UncheckedNegationProducerV2.assignRaw C rc d r = UncheckedNegationComputationV2.assignRaw C rc d r :=
  Solidity.UncheckedPublicEntryV2.ComputationTransfer.assignRaw_eq C rc d r

/-- All returned expression forms preserve the original assignment fallback. -/
theorem assignCapturedRaw_eq (C : Contract) (rc : ElabRec C) (d : String) (r : RawExpr) :
    UncheckedNegationProducerV2.assignCapturedRaw C rc d r = UncheckedNegationComputationV2.assignCapturedRaw C rc d r :=
  Solidity.UncheckedPublicEntryV2.ComputationTransfer.assignCapturedRaw_eq C rc d r

/-- Extraction preserves the full negation action for every width and callback record. -/
theorem produceRaw_eq (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String) :
    UncheckedNegationProducerV2.produceRaw C rc n d a = UncheckedNegationComputationV2.produceRaw C rc n d a :=
  Solidity.UncheckedPublicEntryV2.ComputationTransfer.produceRaw_eq C rc n d a

/-- The internal hook is identical; this equation does not authorize unguarded installation. -/
theorem withRawHook_eq (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String) :
    UncheckedNegationProducerV2.withRawHook C rc n d a = UncheckedNegationComputationV2.withRawHook C rc n d a :=
  Solidity.UncheckedPublicEntryV2.ComputationTransfer.withRawHook_eq C rc n d a

/-- The guarded endpoint preserves the complete action on all accepted and unmatched inputs. -/
theorem statementRaw_eq (C : Contract) (rc : ElabRec C) (s : RawStmt) :
    UncheckedNegationProducerV2.statementRaw C rc s = UncheckedNegationComputationV2.statementRaw C rc s :=
  Solidity.UncheckedPublicEntryV2.ComputationTransfer.statementRaw_eq C rc s

example : @UncheckedNegationProducerV2.occupied = @UncheckedNegationComputationV2.occupied := rfl
example : @UncheckedNegationProducerV2.start = @UncheckedNegationComputationV2.start := rfl
example : @UncheckedNegationProducerV2.reserved = @UncheckedNegationComputationV2.reserved := rfl
example : @UncheckedNegationProducerV2.generatedNeg = @UncheckedNegationComputationV2.generatedNeg := rfl
example : @UncheckedNegationProducerV2.originalNeg = @UncheckedNegationComputationV2.originalNeg := rfl
end Solidity.Examples.ElabTotal.UncheckedPublicEntryV2.ComputationCompatibility

/-! Controls for the public installation: `statement`, `record` and `scope`
over an arbitrary recursive triple `k`, with no hypothesis on `k`. -/
namespace Solidity.Examples.ElabTotal.UncheckedPublicEntryV2.Public
open Solidity.UncheckedPublicEntryV2 UncheckedNegationProducerV2
variable [FreshNames]

/-- The public record's statement callback has the guarded closed-self equation. -/
theorem record_closed_self (D : Contract) (k : Callbacks D) :
    (record D k).elabStmtP = statementRaw D
      {callbacks D (entry D k) with elabStmtP := (record D k).elabStmtP} :=
  statement_closed_self D k

/-- Public explicit-unchecked route, every signed width and metadata table:
the exact emitted program, the caller's context restored, the final counter,
the unchanged memo and the fit error in its place. -/
theorem negation_exact (D : Contract) (k : Callbacks D) (Γ : ECtx) (d a : String) (m n counter : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (rd ra : List (String × Nat))
    (ia id : Idx Γ.toNCtx.ctx (.val .int))
    (ha : rawFind Γ a = some ⟨.val .int n ra,ia⟩)
    (hd : rawFind Γ d = some ⟨.val .int m rd,id⟩) (sc : ElabScope) (memo : CallMemo) :
    let mode := {sc with unchecked := true, top := false}
    let j := start D Γ mode d a counter
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::(toString (Var.fresh "se" j),.val .uint 256)::Γ
    statement D k (.unchecked [.assign (.name d) (.unop .neg (.name a))])
      sc (Γ,counter) memo = (do
        fitCheck D after .int m (.name y)
        pure ((emitted D Γ n j ia id,(Γ,j+2)),memo)) :=
  negation_complete_state D k Γ d a m n counter valid rd ra ia id ha hd sc memo

/-- Public scope route: the same statement placed by the actual `SProg.chain`,
with both captures in the block's own context and the complete returned state. -/
theorem negation_placed_exact (D : Contract) (k : Callbacks D) (Γ : ECtx) (d a : String) (m n counter : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256) (rd ra : List (String × Nat))
    (ia id : Idx Γ.toNCtx.ctx (.val .int))
    (ha : rawFind Γ a = some ⟨.val .int n ra,ia⟩)
    (hd : rawFind Γ d = some ⟨.val .int m rd,id⟩) (sc : ElabScope) (memo : CallMemo) :
    let mode := {sc with unchecked := true, top := false}
    let j := start D Γ mode d a counter
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::(toString (Var.fresh "se" j),.val .uint 256)::Γ
    scope D k Γ.toNCtx [.unchecked [.assign (.name d) (.unop .neg (.name a))]]
      sc (Γ,counter) memo = (do
        fitCheck D after .int m (.name y)
        pure ((⟨.val .int::.val .uint::Γ.toNCtx.ctx,
          .cons (.declLocal .uint (.fresh "se" j)
            (some (.unop .toUint rfl rfl (.simple (.local ia)))))
            (.cons (.declLocal .int (.fresh "se" (j+1))
              (some (UncheckedEntryV2.signedWord n (.binop .subW rfl rfl
                (.simple (.lit 0 (by decide))) (.simple (.local .here))))))
              (.cons (.assignLocal (.there (.there id)) (.simple (.local .here))) .nil))⟩,
          (Γ,j+2)),memo)) := by
  have la := rawFind_type Γ a
  have ld := rawFind_type Γ d
  rw [ha] at la
  rw [hd] at ld
  dsimp only
  rw [scope_unchecked_negation D k (record D k) Γ d a m n counter rd ra sc memo ld.symm la.symm,
    placedRaw_run D _ Γ d a n m counter valid ra rd ia id ha hd]
  dsimp only
  generalize fitCheck D _ .int m _ = fit
  cases fit <;> rfl

omit [FreshNames] in
/-- A two-statement list threads the whole state and memo, head first. -/
private theorem pair_run (D : Contract) (f : RawStmt → ElabM (SProg D)) (s t : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    elabStmtsPWith D f [s,t] sc st memo = (do
      let ((P,st₁),m₁) ← f s sc st memo
      let ((Q,st₂),m₂) ← f t sc st₁ m₁
      pure ((P ++ (Q ++ []),st₂),m₂)) := by
  simp only [elabStmtsPWith]
  change (f s sc st memo >>= _) = _
  cases f s sc st memo with
  | error e => rfl
  | ok r =>
    rcases r with ⟨⟨P,st₁⟩,m₁⟩
    simp only [bind, Except.bind, StateT.bind, ReaderT.bind, pure, StateT.pure, ReaderT.pure,
      Except.pure]
    cases f t sc st₁ m₁ <;> rfl

/-- A statement-list route: the unchecked negation's final counter and memo
are threaded into the statement that follows it, which keeps them. -/
theorem list_route (D : Contract) (k : Callbacks D) (rc : ElabRec D) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    statements D k [.unchecked [.assign (.name d) (.unop .neg (.name a))], .unchecked []]
      sc (Γ,counter) memo =
    uncheckedScope (produceRaw D rc n d a) sc (Γ,counter) memo := by
  have empty (st : ECtx × Nat) (mm : CallMemo) :
      statement D k (.unchecked []) sc st mm = .ok (([],st),mm) := by
    rcases st with ⟨Δ,j⟩
    rw [statement_unchecked]; simp only [uncheckStmts]; rfl
  rw [(record_routes D k).2.1, pair_run,
    statement_unchecked_negation D k rc Γ d a m n counter rd ra sc memo hd ha]
  generalize uncheckedScope (produceRaw D rc n d a) sc (Γ,counter) memo = r
  rcases r with e | ⟨⟨out,st⟩,mm⟩
  · rfl
  · simp [bind, Except.bind, empty, pure, Except.pure]

/-- A nested unchecked block runs through the second-level guarded functional
`statementWith D k` and restores the whole caller state. Its body is empty, so
`k.statement` itself is not reached. -/
theorem nested_unchecked (D : Contract) (k : Callbacks D) (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    statement D k (.unchecked [.unchecked []]) sc (Γ,n) memo = .ok (([],(Γ,n)),memo) := by
  have inner (sc : ElabScope) :
      statementWith D k (.unchecked []) sc (Γ,n) memo = .ok (([],(Γ,n)),memo) := by
    rw [statementWith_unchecked, unchecked_run]; simp only [uncheckStmts]; rfl
  have single (s : RawStmt) : elabStmtsPWith D (statementWith D k) [s] =
      statementWith D k s := by simp [elabStmtsPWith]
  have prep : uncheckStmts [.unchecked []] = .ok [.unchecked []] := by
    simp only [uncheckStmts]; rfl
  rw [statement_unchecked, prep]
  simp only [bind, Except.bind]
  rw [single, inner]
  rfl

/-- Public placement of an explicit unchecked block: the actual chain over
the empty output, in the caller's context, with the complete returned state. -/
theorem empty_unchecked_placed (D : Contract) (k : Callbacks D) (sc : ElabScope) (Γ : ECtx)
    (n : Nat) (memo : CallMemo) :
    scope D k Γ.toNCtx [.unchecked []] sc (Γ,n) memo =
      .ok ((⟨Γ.toNCtx.ctx, .nil⟩,(Γ,n)),memo) := by
  have single (s : RawStmt) : elabStmtsPWith D (statement D k) [s] = statement D k s := by
    simp [elabStmtsPWith]
  rw [scope_placed, single, statement_unchecked]
  simp only [uncheckStmts]
  rfl

/-- The preprocessing error is the public entry's error, before any callback. -/
theorem preprocessing_error (D : Contract) (k : Callbacks D) (sc : ElabScope) (Γ : ECtx) (n : Nat)
    (memo : CallMemo) :
    statement D k (.unchecked [.checked .checking []]) sc (Γ,n) memo =
      .error "`checked { … }` inside `unchecked { … }`: its operations wrap there" := by
  rw [statement_unchecked]
  simp only [uncheckStmts]
  rfl

/-- The captured `int16` value does not fit the `int8` destination. -/
private theorem captured_refusal (counter : Nat) (sc : ElabScope) :
    let Γ : ECtx := [("d",.val .int 8),("a",.val .int 16)]
    let j := start C Γ {sc with unchecked := true, top := false} "d" "a" counter
    fitCheck C ((toString (Var.fresh "se" (j+1)),.val .int 16)::
        (toString (Var.fresh "se" j),.val .uint 256)::Γ) .int 8
        (.name (toString (Var.fresh "se" (j+1)))) =
      .error "a int16 where a int8 is expected: write int8(…)" := by
  intro Γ j
  have ht := UncheckedQuotRemProducerV2.raw_name_type C
    ((toString (Var.fresh "se" (j+1)),.val .int 16)::(toString (Var.fresh "se" j),.val .uint 256)::Γ)
    (toString (Var.fresh "se" (j+1))) .int 16 [] (by simp [Semantics.lookupBy])
  simp [fitCheck, RawExpr.litVal?, ht]
  rfl

/-- The public route keeps the producer's width refusal: `int8 d = -a` with an
`int16` operand fails with the exact assignment error, for any counter and memo. -/
theorem width_refusal (k : Callbacks C) (counter : Nat) (sc : ElabScope) (memo : CallMemo) :
    statement C k (.unchecked [.assign (.name "d") (.unop .neg (.name "a"))])
      sc ([("d",.val .int 8),("a",.val .int 16)],counter) memo =
      .error "a int16 where a int8 is expected: write int8(…)" := by
  have run := negation_exact C k [("d",.val .int 8),("a",.val .int 16)] "d" "a" 8 16 counter
    (by decide) [] [] (.there .here) .here rfl rfl sc memo
  have refusal := captured_refusal counter sc
  dsimp only at run refusal
  rw [run, refusal]
  rfl

/-- Unmatched (one shape): an unsigned operand keeps the whole frozen closed action, in
unchecked mode too, with every state component and error. -/
theorem unsigned_unmatched (D : Contract) (k : Callbacks D) (Γ : ECtx) (d a : String) (w n : Nat)
    (ra : List (String × Nat)) (sc : ElabScope) (memo : CallMemo)
    (ha : Semantics.lookupBy a Γ = some (.val .uint w ra)) :
    statement D k (.assign (.name d) (.unop .neg (.name a))) sc (Γ,n) memo =
      elabStmtPClosedWith D (callbacks D (entry D k))
        (.assign (.name d) (.unop .neg (.name a))) sc (Γ,n) memo := by
  rw [statement_dispatch]
  simp only [ha]

/-- Checked negation and caller-written conversions stay whole closed actions. -/
theorem checked_and_cast (D : Contract) (k : Callbacks D) (d a : String) (args : List RawExpr)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) (h : sc.unchecked = false) :
    statement D k (.assign (.name d) (.unop .neg (.name a))) sc (Γ,n) memo =
      elabStmtPClosedWith D (callbacks D (entry D k))
        (.assign (.name d) (.unop .neg (.name a))) sc (Γ,n) memo ∧
    statement D k (.assign (.name d) (.call "int8" args)) =
      elabStmtPClosedWith D (callbacks D (entry D k)) (.assign (.name d) (.call "int8" args)) :=
  ⟨statement_checked D k _ sc Γ n memo h, statement_cast D k (.name d) "int8" args⟩

/-- Routing equations only: a panic producer over the public statement has
the public scope, and the call-return callback is the frozen arm one `step`
lower. No call or panic is executed here. -/
theorem call_routes (D : Contract) (k : Callbacks D) :
    (panicProducerWithCallbacks D (statement D k) (step D (entry D k)).callRet).elabScope =
      scope D k ∧
    (step D (entry D k)).callRet = (fun f args res w t c rn sf =>
      elabCallRetWith D (callbacks D (entry D k)) f args res w t c rn sf) :=
  ⟨(record_routes D k).2.2.2.2.1.2.1, (record_routes D k).2.2.2.2.2.2.1⟩

/-- Over a fixed-point triple the public scope is the triple's own scope. No
such triple is exhibited here. -/
theorem closed_scope (D : Contract) (k : Callbacks D) (closed : step D k = k) :
    statement D k = k.statement ∧ scope D k = (callbacks D k).elabScope := by
  refine ⟨(installed D k closed).2.1, ?_⟩
  funext Γ ss
  exact congrArg (fun rc : ElabRec D => rc.elabScope Γ ss) (installed D k closed).2.2

#print axioms negation_placed_exact
#print axioms list_route
#print axioms nested_unchecked
#print axioms width_refusal
end Solidity.Examples.ElabTotal.UncheckedPublicEntryV2.Public
