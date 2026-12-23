import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Leaves
import Solidity.Correctness.Panic.Capture
import Solidity.Correctness.Elab.ModifiedCallbackClosureV2
import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Call
import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Functional
import Solidity.Syntax.Elab.ModifiedCallbackClosureV2.Stratified

namespace Solidity.ModifiedCallbackClosureV2.Controls

/-- A recursive site changes the reader and counter; the leaf observes both. -/
def routing : Body (β := fun _ : Nat => Nat) (fun n _ => n)
  | 0, sc, _ => fun st memo =>
      if sc.unchecked then .ok ((st.2, st), memo) else .error "checked leaf"
  | n + 1, sc, recur => fun st memo =>
      recur n { sc with unchecked := true } (Nat.lt_succ_self n)
        (st.1, st.2 + 1) memo

/-- The same routing behavior written with unrestricted callback inputs. -/
def routingStep (k : ElabV2.Knot Nat (fun _ => Nat)) :
    ElabV2.Knot Nat (fun _ => Nat)
  | 0, sc, st, memo =>
      if sc.unchecked then .ok ((st.2, st), memo) else .error "checked leaf"
  | n + 1, sc, st, memo =>
      k n { sc with unchecked := true } (st.1, st.2 + 1) memo

/-- The representation proof closes the unrestricted routing functional,
including both state layers and failures, rather than only its successful runs. -/
example : close (fun n _ => n) routing =
    routingStep (close (fun n _ => n) routing) := by
  apply close_eq_of_representation
  intro k
  funext n sc st memo
  cases n <;> rfl

/-- An unmatched leaf action retains its error rather than synthesizing a value. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h : sc.unchecked = false) :
    close (fun n _ => n) routing 0 sc st memo = .error "checked leaf" := by
  change closeAt _ routing 0 sc st memo = _
  rw [closeAt]
  simp only [routing, h, Bool.false_eq_true, if_false]

/-- Two recursive sites use the updated reader and counter, preserving context
and memo in the complete result. This checks the generic construction only. -/
example (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    close (fun n _ => n) routing 2 sc (Γ,n) memo =
      .ok (((n + 1) + 1, (Γ,(n + 1) + 1)), memo) := by
  change closeAt _ routing 2 sc (Γ,n) memo = _
  rw [closeAt]
  change closeAt _ routing 1 _ (Γ,n + 1) memo = _
  rw [closeAt]
  change closeAt _ routing 0 _ (Γ,(n + 1) + 1) memo = _
  rw [closeAt]
  rfl

/-- The caller propagates errors from its recursive action without catching them. -/
def failing : Body (β := fun _ : Nat => Nat) (fun n _ => n)
  | 0, _, _ => fun _ _ => .error "recursive failure"
  | n + 1, sc, recur => recur n sc (Nat.lt_succ_self n)

example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    close (fun n _ => n) failing 1 sc st memo = .error "recursive failure" := by
  change closeAt _ failing 1 sc st memo = _
  rw [closeAt]
  change closeAt _ failing 0 sc st memo = _
  rw [closeAt]
  rfl

/-- The selected aliasing assignment ignores arbitrary callback differences,
for arbitrary widths, metadata and the complete input state. -/
example [FreshNames] (C : Contract) (k l : UncheckedPublicEntryV2.Callbacks C)
    (width counter : Nat) (metadata : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C k).statement
      (.assign (.name "x") (.unop .neg (.name "x"))) {sc with unchecked := true}
      ([("x", .val .int width metadata)],counter) memo =
    (UncheckedPublicEntryV2.step C l).statement
      (.assign (.name "x") (.unop .neg (.name "x"))) {sc with unchecked := true}
      ([("x", .val .int width metadata)],counter) memo :=
  selected_statement_congr C k l _ "x" "x" width width counter metadata metadata
    _ memo rfl rfl rfl

/-- Actual unchecked preprocessing fails before any arbitrary recursive
callback can run; the error survives the modified statement entry unchanged. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (sc : ElabScope) (Γ : ECtx) (counter : Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C k).statement (.unchecked [.checked .checking []])
      sc (Γ,counter) memo =
      .error "`checked { … }` inside `unchecked { … }`: its operations wrap there" := by
  dsimp only [UncheckedPublicEntryV2.step]
  rw [UncheckedPublicEntryV2.statementWith_unchecked, UncheckedPublicEntryV2.unchecked_run]
  simp only [uncheckStmts]
  rfl

private def observingCallbacks [FreshNames] (C : Contract) :
    UncheckedPublicEntryV2.Callbacks C where
  hoistCall := fun _ => throw "unexpected hoist callback"
  statement := fun _ _ st memo =>
    .ok (([], ([], st.2 + 2)), {memo with starts := ("closure-control",st.2) :: memo.starts})
  callRet := fun _ _ _ _ _ _ _ _ => throw "unexpected call callback"

/-- The real unchecked branch restores a context changed by the callback,
while retaining its counter and memo changes. This is a routing control,
not a claim that the observer callbacks implement the production fixed point. -/
example [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx)
    (counter : Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (observingCallbacks C)).statement
      (.unchecked [.eval [.num 0]]) sc (Γ,counter) memo =
      .ok (([], (Γ,counter + 2)),
        {memo with starts := ("closure-control",counter) :: memo.starts}) := by
  dsimp only [UncheckedPublicEntryV2.step]
  rw [UncheckedPublicEntryV2.statementWith_unchecked, UncheckedPublicEntryV2.unchecked_run]
  simp only [uncheckStmts, RawExpr.uncheck]
  rfl

/-- A bounded fallback gives the real modified hoist arm an output bound for
all expressions, even with arbitrary statement and call-return actions. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C) (e : RawExpr) :
    ElabControlProof.Obs
      ((UncheckedPublicEntryV2.step C {k with hoistCall := fun _ => pure ([], .num 0)}).hoistCall e)
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height e) := by
  apply step_hoist_output_height
  intro a
  exact ElabControlProof.obs_pure (ElabCallHeight.height_pos a)

/-- A successful recursive answer is bounded by the requested index. -/
private def ResultBound (i : Nat) (_ : ElabScope)
    (action : Action (β := fun _ : Nat => Nat) i) : Prop :=
  ∀ st memo out st' memo', action st memo = .ok ((out,st'),memo') → out ≤ i

/-- The second recursive request is chosen from the first returned value.
Its descent uses the first callback's certificate, not an external premise. -/
private def dynamicBody : CertifiedBody (fun n _ => n) ResultBound := fun i sc recur => by
  cases i with
  | zero =>
    refine ⟨fun st memo => .ok ((0,st),memo), ?_⟩
    intro st memo out st' memo' h
    cases h
    exact Nat.le_refl 0
  | succ n =>
    let first := recur n sc (Nat.lt_succ_self n)
    let run : Action (β := fun _ : Nat => Nat) (n + 1) := fun st memo =>
      match h : first.val st memo with
      | .error err => .error err
      | .ok ((v,next),nextMemo) =>
        (recur v sc (Nat.lt_succ_of_le (first.property st memo v next nextMemo h))).val
          next nextMemo
    refine ⟨run, ?_⟩
    intro st memo out st' memo' hrun
    dsimp only [run] at hrun
    split at hrun
    · cases hrun
    · rename_i v next nextMemo returned
      have hv : v ≤ n := first.property st memo v next nextMemo returned
      have hout : out ≤ v :=
        (recur v sc (Nat.lt_succ_of_le hv)).property next nextMemo out st' memo' hrun
      exact Nat.le_trans hout (Nat.le_trans hv (Nat.le_succ n))

/-- An unrestricted functional can request an index returned by its callback. -/
private def dynamicStep (k : ElabV2.Knot Nat (fun _ => Nat)) :
    ElabV2.Knot Nat (fun _ => Nat)
  | 0 => pure 0
  | n + 1 => do
    let v ← k n
    k v

/-- The internal certificate closes this value-dependent recursion. The
unrestricted functional equation has no supplied callback-bound hypothesis. -/
example : erase ResultBound (closeCertified (fun n _ => n) ResultBound dynamicBody) =
    dynamicStep (erase ResultBound (closeCertified (fun n _ => n) ResultBound dynamicBody)) := by
  apply closeCertified_eq_of_representation
  intro k
  funext n sc st memo
  cases n with
  | zero => rfl
  | succ n =>
    dsimp only [erase, applyCertified, dynamicBody, dynamicStep,
      bind, ReaderT.bind, StateT.bind, Except.bind]
    cases returned : (k n sc).val st memo with
    | error err => rfl
    | ok result =>
      rcases result with ⟨⟨v,next⟩,nextMemo⟩
      rfl

/-- Bounds of the constructed family follow for every reader and both states. -/
example (n : Nat) (sc : ElabScope) :
    ResultBound n sc
      ((erase ResultBound (closeCertified (fun n _ => n) ResultBound dynamicBody) n).run sc) :=
  closeCertified_spec _ _ _ n sc

/-- Unmatched call assignments retain the complete original closed action. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (lhs : RawExpr) (f : String) (args : List RawExpr) :
    (UncheckedPublicEntryV2.step C k).statement (.assign lhs (.call f args)) =
      elabStmtPClosedWith C (UncheckedPublicEntryV2.callbacks C k)
        (.assign lhs (.call f args)) :=
  UncheckedPublicEntryV2.statementWith_cast C k lhs f args

/-- Successful unchecked preprocessing still propagates a callback's exact
error, for arbitrary original reader, context, counter, and memo. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (err : String) (sc : ElabScope) (Γ : ECtx) (counter : Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C {k with statement := fun _ => throw err}).statement
      (.unchecked [.eval [.num 0]]) sc (Γ,counter) memo = .error err := by
  dsimp only [UncheckedPublicEntryV2.step]
  rw [UncheckedPublicEntryV2.statementWith_unchecked, UncheckedPublicEntryV2.unchecked_run]
  simp only [uncheckStmts, RawExpr.uncheck]
  rfl

/-- Actual call-return routing retains every flag and the complete original
action under the same indexed callback family. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor resNew selfFrame : Bool) :
    (UncheckedPublicEntryV2.step C k).callRet f args res w targets ctor resNew selfFrame =
      knotF C (toKnot C k) (.callRet f args res w targets ctor resNew selfFrame) := by
  have h := congrFun (step_correspondence C k)
    (.callRet f args res w targets ctor resNew selfFrame)
  simpa only [toKnot, modifiedKnotF] using h

/-- Reconstruction retains the entire modified statement action. -/
example [FreshNames] (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (s : RawStmt) :
    (UncheckedPublicEntryV2.step C (fromKnot C k)).statement s =
      modifiedKnotF C k (.stmt s) :=
  congrArg (fun callbacks => callbacks.statement s) (step_fromKnot C k)

private def blockObserver (C : Contract) (P Q : SProg C) : UncheckedPublicEntryV2.Callbacks C where
  hoistCall := fun _ => throw "unexpected block hoist"
  statement := fun s sc st memo =>
    if sc.top then .error "block child kept top reader"
    else .ok (((match s with | .eval [.num 0] => P | _ => Q), ([], st.2 + 2)),
      {memo with starts := ("block", st.2 + st.1.length) :: memo.starts})
  callRet := fun _ _ _ _ _ _ _ _ => throw "unexpected block call"

/-- Two actual block children see the branch reader and the preceding child's
state. Program order, counters and memo survive; only the outer context returns. -/
example [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx)
    (counter : Nat) (memo : CallMemo) (P Q : SProg C) :
    (UncheckedPublicEntryV2.step C (blockObserver C P Q)).statement
      (.block [.eval [.num 0], .eval [.num 1]]) sc (Γ,counter) memo =
    .ok ((P ++ Q, (Γ,(counter + 2) + 2)),
      {memo with starts := ("block",counter + 2) ::
        ("block",counter + Γ.length) :: memo.starts}) := by
  have h := congrFun (step_correspondence C (blockObserver C P Q))
    (.stmt (.block [.eval [.num 0], .eval [.num 1]]))
  change toKnot C (UncheckedPublicEntryV2.step C (blockObserver C P Q))
    (.stmt (.block [.eval [.num 0], .eval [.num 1]])) sc (Γ,counter) memo = _
  rw [h, modifiedKnotF_block]
  change Except.ok (ε := String) ((P ++ (Q ++ []), (Γ,(counter + 2) + 2)),
    {memo with starts := ("block",counter + 2) ::
      ("block",counter + Γ.length) :: memo.starts}) = _
  simp only [List.append_nil]

/-- A later child failure is propagated exactly, after the first child ran.
The descended action neither fabricates success nor invokes later children. -/
example [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx)
    (counter : Nat) (memo : CallMemo) (err : String) :
    let k := {blockObserver C [] [] with statement := fun s =>
      match s with
      | .eval [.num 1] => throw err
      | _ => (blockObserver C [] []).statement s}
    (UncheckedPublicEntryV2.step C k).statement
      (.block [.eval [.num 0], .eval [.num 1], .eval [.num 2]])
      sc (Γ,counter) memo = .error err := by
  dsimp only
  have h := congrFun (step_correspondence C
    {blockObserver C [] [] with statement := fun s =>
      match s with
      | .eval [.num 1] => throw err
      | _ => (blockObserver C [] []).statement s})
    (.stmt (.block [.eval [.num 0], .eval [.num 1], .eval [.num 2]]))
  change toKnot C (UncheckedPublicEntryV2.step C _)
    (.stmt (.block [.eval [.num 0], .eval [.num 1], .eval [.num 2]]))
      sc (Γ,counter) memo = _
  rw [h, modifiedKnotF_block]
  rfl

/-- The actual empty block preserves all state and requests no callback. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C k).statement (.block []) sc st memo =
      .ok (([],st),memo) := by
  have h := congrFun (step_correspondence C k) (.stmt (.block []))
  change toKnot C (UncheckedPublicEntryV2.step C k) (.stmt (.block [])) sc st memo = _
  rw [h, modifiedKnotF_block]
  cases st
  rfl

private def checkedObserver (C : Contract) (mode : OFMode) (P : SProg C) :
    UncheckedPublicEntryV2.Callbacks C :=
  { blockObserver C P P with
    statement := fun s sc st memo =>
      if sc.overflow = some mode then
        (blockObserver C P P).statement s sc st memo
      else
        .error "checked child lost overflow reader" }

/-- Matching nested modes preserve the arbitrary returned program without
wrapping it again, and restore only the caller's context after child effects. -/
example [FreshNames] (C : Contract) (o : OFMode) (P : SProg C)
    (sc : ElabScope) (Γ : ECtx) (counter : Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (checkedObserver C o P)).statement
      (.checked o [.eval [.num 0]]) {sc with overflow := some o} (Γ,counter) memo =
    .ok ((P, (Γ,counter + 2)),
      {memo with starts := ("block",counter + Γ.length) :: memo.starts}) := by
  have h := congrFun (step_correspondence C (checkedObserver C o P))
    (.stmt (.checked o [.eval [.num 0]]))
  change toKnot C (UncheckedPublicEntryV2.step C (checkedObserver C o P))
    (.stmt (.checked o [.eval [.num 0]])) _ _ _ = _
  rw [h, modifiedKnotF_checked]
  cases o <;>
    change Except.ok (ε := String) ((P ++ [], (Γ,counter + 2)),
      {memo with starts := ("block",counter + Γ.length) :: memo.starts}) = _
  all_goals simp only [List.append_nil]

/-- The outermost mode reaches the child in its selected reader and applies
exactly the production overflow wrapper with the original frame flags. -/
example [FreshNames] (C : Contract) (o : OFMode) (P : SProg C)
    (sc : ElabScope) (Γ : ECtx) (counter : Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (checkedObserver C o P)).statement
      (.checked o [.eval [.num 0]]) {sc with overflow := none} (Γ,counter) memo =
    .ok ((P.flatMap (SStmt.withOF o (sc.selfFrame || sc.retainFailureData)),
      (Γ,counter + 2)),
      {memo with starts := ("block",counter + Γ.length) :: memo.starts}) := by
  have h := congrFun (step_correspondence C (checkedObserver C o P))
    (.stmt (.checked o [.eval [.num 0]]))
  change toKnot C (UncheckedPublicEntryV2.step C (checkedObserver C o P))
    (.stmt (.checked o [.eval [.num 0]])) _ _ _ = _
  rw [h, modifiedKnotF_checked]
  cases o <;>
    change Except.ok (ε := String) (((P ++ []).flatMap _, (Γ,counter + 2)),
      {memo with starts := ("block",counter + Γ.length) :: memo.starts}) = _
  all_goals simp only [List.append_nil]

/-- A conflicting nested mode refuses arbitrary source children before any
callback, for every reader, both input states and callback family. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (ss : List RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C k).statement (.checked .ignoring ss)
      {sc with overflow := some .checking} st memo =
    .error "`checked { … }` and `ignoringOverflow { … }` do not nest in each other" := by
  have h := congrFun (step_correspondence C k) (.stmt (.checked .ignoring ss))
  change toKnot C (UncheckedPublicEntryV2.step C k)
    (.stmt (.checked .ignoring ss)) _ _ _ = _
  rw [h, modifiedKnotF_checked]
  rfl

/-- Arbitrary callbacks cannot affect actual atomic public-step hoists;
reader, context, counter and memo are all retained without normalization. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (a : AtomicHoist) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C k).hoistCall a.expr sc st memo =
      .ok ((([], a.expr), st), memo) := by
  have h := congrFun (step_correspondence C k) (.hoist a.expr)
  change toKnot C (UncheckedPublicEntryV2.step C k) (.hoist a.expr) sc st memo = _
  rw [h, modifiedKnotF_atomicHoist]
  rfl

/-- Even arbitrary tuple elements and callbacks preserve the exact production
refusal; no element callback is evaluated before this error. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C k).hoistCall (.tuple args) sc st memo =
      .error "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
  have h := congrFun (step_correspondence C k) (.hoist (.tuple args))
  change toKnot C (UncheckedPublicEntryV2.step C k) (.hoist (.tuple args)) sc st memo = _
  rw [h, modifiedKnotF_tupleHoist]
  rfl

/-- The internal certificate transfers to the actual public-step output. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (a : AtomicHoist) (sc : ElabScope) (st st' : ECtx × Nat)
    (memo memo' : CallMemo) (out : SProg C × RawExpr)
    (h : (UncheckedPublicEntryV2.step C k).hoistCall a.expr sc st memo =
      .ok ((out, st'), memo')) :
    ElabCallHeight.height out.2 ≤ ElabCallHeight.height a.expr := by
  have eq := congrFun (step_correspondence C k) (.hoist a.expr)
  change toKnot C (UncheckedPublicEntryV2.step C k) (.hoist a.expr) sc st memo = _ at h
  rw [eq, modifiedKnotF_atomicHoist] at h
  exact atomicHoistAction_height C a st st' memo memo' out h

/-- The refusal certificate also transfers through the exact public functional;
this success implication does not suppress the unconditional error control. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (args : List RawExpr) (sc : ElabScope) (st st' : ECtx × Nat)
    (memo memo' : CallMemo) (out : SProg C × RawExpr)
    (h : (UncheckedPublicEntryV2.step C k).hoistCall (.tuple args) sc st memo =
      .ok ((out, st'), memo')) :
    ElabCallHeight.height out.2 ≤ ElabCallHeight.height (.tuple args) := by
  have eq := congrFun (step_correspondence C k) (.hoist (.tuple args))
  change toKnot C (UncheckedPublicEntryV2.step C k) (.hoist (.tuple args)) sc st memo = _ at h
  rw [eq, modifiedKnotF_tupleHoist] at h
  exact tupleHoistAction_height C args st st' memo memo' out h

private def uncheckedObserver [FreshNames] (C : Contract) (P Q : SProg C) :
    UncheckedPublicEntryV2.Callbacks C :=
  { blockObserver C P Q with
    statement := fun s sc st memo =>
      if sc.unchecked then (blockObserver C P Q).statement s sc st memo
      else .error "unchecked child lost its reader" }

/-- Actual preprocessing reaches descended children in order, at the changed
reader, and restores only context after their complete sequential effects. -/
example [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx)
    (counter : Nat) (memo : CallMemo) (P Q : SProg C) :
    (UncheckedPublicEntryV2.step C (uncheckedObserver C P Q)).statement
      (.unchecked [.eval [.num 0], .eval [.num 1]]) sc (Γ,counter) memo =
    .ok ((P ++ Q, (Γ,(counter + 2) + 2)),
      {memo with starts := ("block",counter + 2) ::
        ("block",counter + Γ.length) :: memo.starts}) := by
  have h := congrFun (step_correspondence C (uncheckedObserver C P Q))
    (.stmt (.unchecked [.eval [.num 0], .eval [.num 1]]))
  change toKnot C (UncheckedPublicEntryV2.step C (uncheckedObserver C P Q))
    (.stmt (.unchecked [.eval [.num 0], .eval [.num 1]])) sc (Γ,counter) memo = _
  rw [h, modifiedKnotF_unchecked]
  unfold uncheckedAction uncheckedActionWith
  dsimp only
  cases run : uncheckStmts [.eval [.num 0], .eval [.num 1]] <;>
    simp only [uncheckStmts, RawExpr.uncheck] at run
  · cases run
  · cases run
    change Except.ok (ε := String) ((P ++ (Q ++ []), (Γ,(counter + 2) + 2)),
      {memo with starts := ("block",counter + 2) ::
      ("block",counter + Γ.length) :: memo.starts}) = _
    simp only [List.append_nil]

/-- The descended construction propagates actual preprocessing refusal before
requesting any arbitrary callback. -/
example [FreshNames] (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    uncheckedAction C [.checked .checking []] sc (fun i sc' _ => k i sc') st memo =
      .error "`checked { … }` inside `unchecked { … }`: its operations wrap there" := by
  unfold uncheckedAction uncheckedActionWith
  dsimp only
  cases run : uncheckStmts [.checked .checking []] <;>
    simp only [uncheckStmts] at run <;> cases run <;> rfl

/-- A child failure survives actual successful preprocessing verbatim. -/
example [FreshNames] (C : Contract) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (err : String) :
    uncheckedAction C [.eval [.num 0]] sc
      (fun _ _ _ => throw err) st memo = .error err := by
  unfold uncheckedAction uncheckedActionWith
  dsimp only
  cases run : uncheckStmts [.eval [.num 0]] <;>
    simp only [uncheckStmts, RawExpr.uncheck] at run <;> cases run <;> rfl

/-- The descended callback receives the normalized wrapping operator, not the
original source statement. Any other requested syntax fails this control. -/
example [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx)
    (counter : Nat) (memo : CallMemo) (P : SProg C) :
    uncheckedAction C [.opAssign .add (.name "x") (.num 1)] sc
      (fun i sc' _ => toKnot C {blockObserver C P P with statement := fun s =>
        match s with
        | .opAssign .addW (.name "x") (.num 1) => pure P
        | _ => throw "callback received unprepared syntax"} i sc') (Γ,counter) memo =
      .ok ((P, (Γ,counter)), memo) := by
  unfold uncheckedAction uncheckedActionWith
  dsimp only
  cases run : uncheckStmts [.opAssign .add (.name "x") (.num 1)] <;>
    simp only [uncheckStmts, RawExpr.uncheck] at run
  · cases run
  · cases run
    change Except.ok (ε := String) ((P ++ [], (Γ,counter)), memo) = _
    simp only [List.append_nil]

/-- The upstream action preserves a callback error after successful actual
preprocessing, before any context restoration or later child callback. -/
example (C : Contract) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (err : String) :
    uncheckedBranchAction C [.eval [.num 0], .eval [.num 1]] sc
      (fun _ _ _ => throw err) st memo = .error err := by
  unfold uncheckedBranchAction uncheckedActionWith
  dsimp only
  cases run : uncheckStmts [.eval [.num 0], .eval [.num 1]] <;>
    simp only [uncheckStmts, RawExpr.uncheck] at run <;> cases run <;> rfl

private def normalizedObserver (C : Contract) (P : SProg C) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt s => fun sc st memo => match s with
    | .opAssign .addW (.name "x") (.num 1) =>
      if sc.unchecked && !sc.top then
        .ok ((P, ([], st.2 + 1)),
          {memo with starts := ("normalized", st.2) :: memo.starts})
      else .error "wrong unchecked reader"
    | _ => .error "callback received unprepared syntax"
  | _ => throw "unexpected entry"

/-- The actual public functional reaches the upstream computation: normalized
syntax and reader, restored context, and retained callback counter/memo effects. -/
example [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) (counter : Nat)
    (memo : CallMemo) (P : SProg C) :
    (UncheckedPublicEntryV2.step C (fromKnot C (normalizedObserver C P))).statement
      (.unchecked [.opAssign .add (.name "x") (.num 1)]) sc (Γ,counter) memo =
      .ok ((P, (Γ,counter + 1)),
        {memo with starts := ("normalized",counter) :: memo.starts}) := by
  change toKnot C (UncheckedPublicEntryV2.step C (fromKnot C (normalizedObserver C P)))
    (.stmt (.unchecked [.opAssign .add (.name "x") (.num 1)])) sc (Γ,counter) memo = _
  rw [step_correspondence, toKnot_fromKnot, modifiedKnotF_uncheckedBranch]
  unfold uncheckedBranchAction uncheckedActionWith
  dsimp only
  cases run : uncheckStmts [.opAssign .add (.name "x") (.num 1)] <;>
    simp only [uncheckStmts, RawExpr.uncheck] at run
  · cases run
  · cases run
    change Except.ok (ε := String) ((P ++ [], (Γ,counter + 1)),
      {memo with starts := ("normalized",counter) :: memo.starts}) = _
    simp only [List.append_nil]

private def allocationFailure (C : Contract) (err : String) :
    UncheckedPublicEntryV2.Callbacks C where
  hoistCall := fun _ => throw err
  statement := fun _ => throw "unexpected allocation statement"
  callRet := fun _ _ _ _ _ _ _ _ => throw "unexpected allocation call-return"

/-- The actual operand error precedes even an invalid allocation type. -/
example [FreshNames] (C : Contract) (err f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (allocationFailure C err)).hoistCall
      (.newArr (.named "uint") (.call f args)) sc st memo = .error err := by
  have h := congrFun (step_correspondence C (allocationFailure C err))
    (.hoist (.newArr (.named "uint") (.call f args)))
  change toKnot C (UncheckedPublicEntryV2.step C (allocationFailure C err))
    (.hoist (.newArr (.named "uint") (.call f args))) sc st memo = _
  rw [h, modifiedKnotF_allocationCall]
  rfl

namespace Allocation
local instance : FreshNames := .ofPrefixes "tmp" "ref" "idx" "mref"
private def C0 : Contract := { vars := [] }
private def observer : UncheckedPublicEntryV2.Callbacks C0 where
  hoistCall := fun e _ st memo => match e with
    | .call f args => .ok ((([], .num 3), ([], 7)),
        {memo with starts := (f, args.length + st.2) :: memo.starts})
    | _ => .error "unexpected allocation operand"
  statement := fun _ => throw "unexpected allocation statement"
  callRet := fun _ _ _ _ _ _ _ _ => throw "unexpected allocation call-return"

private def allocatesThree : SProg C0 → Prop
  | [⟨_, _, .declMem R x (some (.newArr (.lit n _) _)) _ _⟩] =>
      R = .array (.prim .uint) ∧ x = .fresh "mv" 7 ∧ n = 3
  | _ => False

/-- A real allocation consumes the operand's changed locals, counter and memo. -/
example (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) : ∃ P : SProg C0,
    (UncheckedPublicEntryV2.step C0 observer).hoistCall
      (.newArr (.array (.named "uint")) (.call f args)) sc st memo =
      .ok (((P, .name "mref7"),
        ([("mref7", .mem (.array (.prim .uint)))], 8)),
        {memo with starts := (f, args.length + st.2) :: memo.starts}) ∧
      allocatesThree P := by
  have h := congrFun (step_correspondence C0 observer)
    (.hoist (.newArr (.array (.named "uint")) (.call f args)))
  change ∃ P, toKnot C0 (UncheckedPublicEntryV2.step C0 observer)
    (.hoist (.newArr (.array (.named "uint")) (.call f args))) sc st memo = _ ∧ _
  rw [h, modifiedKnotF_allocationCall]
  refine ⟨[.of [] (.declMem (.array (.prim .uint)) (.fresh "mv" 7)
    (some (.newArr (.lit 3 (by decide)) rfl)) rfl rfl)], ?_, ?_⟩
  · have hn : narrowTy? "uint" = none := by
      unfold narrowTy?
      rw [Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk "uint".data "uint".data]
      simp only [show decide ("uint".data.take "uint".data.length = "uint".data) = true from rfl, ↓reduceIte]
      rw [Correctness.Lowering.Total.FunctionTypeParserLaws.Str.drop_mk "uint".data 4]
      rfl
    have hTy : elabTyW C0 (.array (.named "uint")) =
        .ok (.ref (.array (.prim .uint)), []) := by
      simp only [elabTyW, valueRows?, hn]
      rfl
    simp only [allocationCallAction, allocationWithSize, elabNewTy, hTy]
    conv => lhs; whnf
    simp only [elabSize, simpleOf, nctx, checkIn, bind, ReaderT.bind, StateT.bind,
      Except.bind, get, getThe, MonadStateOf.get, liftM, MonadLift.monadLift,
      MonadLiftT.monadLift, StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure]
    rw [check.eq_def]
    conv => lhs; whnf
    rw [exprShape, hTy]
    rfl
  · exact ⟨rfl, rfl, rfl⟩
end Allocation

/-- The suffix's internally constructed height certificate transfers to the
actual functional for arbitrary size syntax and callback families. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (T : RawTy) (n : RawExpr) (sc : ElabScope) (st st' : ECtx × Nat)
    (memo memo' : CallMemo) (out : SProg C × RawExpr)
    (h : (UncheckedPublicEntryV2.step C k).hoistCall (.newArr T n) sc st memo =
      .ok ((out, st'), memo')) : ElabCallHeight.height out.2 = 1 := by
  change toKnot C (UncheckedPublicEntryV2.step C k) (.hoist (.newArr T n))
    sc st memo = _ at h
  rw [step_correspondence, modifiedKnotF_newArr] at h
  exact allocationWithSize_height C T ((ElabAgree.callBodyRec C (toKnot C k)).hoist n)
    sc st memo out st' memo' h

/-- Missing callee syntax is rejected before the tuple-target check, through
actual step.callRet with arbitrary callbacks, flags, reader and states. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (res : Option (Var × PrimTy)) (w : Nat) (resNew selfFrame : Bool)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C k).callRet callValueName [] res w true false
      resNew selfFrame sc st memo =
      .error "internal: a call through a value with no callee" := by
  change toKnot C (UncheckedPublicEntryV2.step C k)
    (.callRet callValueName [] res w true false resNew selfFrame) sc st memo = _
  rw [step_correspondence, modifiedKnotF_callValueTargets]
  rfl

/-- A present arbitrary callee gives the exact tuple-target refusal, before
function-type lookup or recursive dispatch can invoke a supplied callback. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (h : RawExpr) (args : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (resNew selfFrame : Bool) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C k).callRet callValueName (h :: args) res w true false
      resNew selfFrame sc st memo =
      .error s!"{h.toStr}(…): a call through a function value in a tuple assignment" := by
  change toKnot C (UncheckedPublicEntryV2.step C k)
    (.callRet callValueName (h :: args) res w true false resNew selfFrame) sc st memo = _
  rw [step_correspondence, modifiedKnotF_callValueTargets]
  rfl


/-- Actual revert elaboration succeeds, preserving all state and emitting revert. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C k).statement .revert sc st memo =
      .ok (([.of (ECtx.toNCtx st.1) .revert], st), memo) := by
  change toKnot C (UncheckedPublicEntryV2.step C k)
    (.stmt TerminalStatement.revert.raw) sc st memo = _
  rw [step_correspondence, modifiedKnotF_terminalStatement]
  rfl

/-- Assuming away execution is still successful, state-preserving elaboration. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C k).statement .assumeFalse sc st memo =
      .ok (([.of (ECtx.toNCtx st.1) .assumeFalse], st), memo) := by
  change toKnot C (UncheckedPublicEntryV2.step C k)
    (.stmt TerminalStatement.assumeFalse.raw) sc st memo = _
  rw [step_correspondence, modifiedKnotF_terminalStatement]
  rfl

/-- Either reader flag retains the exact encoded literal reason; neither flag
retains only revert. Both branches preserve context, counter and memo. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (message : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C k).statement (.revertMsg message) sc st memo =
      .ok (([.of (ECtx.toNCtx st.1)
        (if sc.selfFrame || sc.retainFailureData then
          .revertData [.bytes (Semantics.encodeError message.toUTF8.toList)] else .revert)], st), memo) := by
  change toKnot C (UncheckedPublicEntryV2.step C k)
    (.stmt (TerminalStatement.revertMsg message).raw) sc st memo = _
  rw [step_correspondence, modifiedKnotF_terminalStatement]
  simp only [terminalStatementAction, read, readThe, MonadReaderOf.read,
    ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind,
    pure, StateT.pure, Except.pure]
  cases sc.selfFrame || sc.retainFailureData <;> rfl


/-- A field base's actual callback error propagates before field inspection. -/
example [FreshNames] (C : Contract) (err f g : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (allocationFailure C err)).hoistCall
      (.field (.call g args) f) sc st memo = .error err := by
  change toKnot C (UncheckedPublicEntryV2.step C (allocationFailure C err))
    (.hoist (.field (.call g args) f)) sc st memo = _
  rw [step_correspondence, modifiedKnotF_fieldCall]
  rfl

private def fieldObserver (C : Contract) (P : SProg C) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .hoist (.call g args) => fun sc st memo =>
      .ok (((P, .name g), ([], st.2 + args.length)),
        {memo with starts := (g, if sc.unchecked then 1 else 0) :: memo.starts})
  | _ => throw "unexpected field base"

/-- The descended field call retains the base's program, changed context,
counter and memo, and supplies its original reader and argument list. -/
example [FreshNames] (C : Contract) (P : SProg C) (f g : String)
    (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (fromKnot C (fieldObserver C P))).hoistCall
      (.field (.call g args) f) sc st memo =
      .ok (((P, .field (.name g) f), ([], st.2 + args.length)),
        {memo with starts := (g, if sc.unchecked then 1 else 0) :: memo.starts}) := by
  change toKnot C (UncheckedPublicEntryV2.step C (fromKnot C (fieldObserver C P)))
    (.hoist (.field (.call g args) f)) sc st memo = _
  rw [step_correspondence, toKnot_fromKnot, modifiedKnotF_fieldCall]
  simp only [fieldCallAction, fieldWithBase, fieldObserver, bind, ReaderT.bind,
    StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure,
    RawExpr.hasIndex, RawExpr.any, Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte]


/-- The stateful field observer supplies its bound internally; actual step
preserves that certificate without a caller output-bound hypothesis. -/
example [FreshNames] (C : Contract) (P : SProg C) (f g : String) (args : List RawExpr) :
    ElabControlProof.Obs
      ((UncheckedPublicEntryV2.step C (fromKnot C (fieldObserver C P))).hoistCall
        (.field (.call g args) f))
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height (.field (.name g) f)) := by
  change ElabControlProof.Obs (toKnot C
    (UncheckedPublicEntryV2.step C (fromKnot C (fieldObserver C P)))
      (.hoist (.field (.call g args) f))) _
  rw [step_correspondence, toKnot_fromKnot, modifiedKnotF_field, callBodyRec_hoist_call]
  apply fieldWithBase_height C f (.name g)
  intro sc st memo out st' memo' h
  cases h
  exact Nat.le_refl _


namespace Named
private def C0 : Contract := {vars := [], structs := [("S", "Pair")]}
private def expectedRequest : RawExpr → Bool
  | .call "S" [.num 2, .num 1] => true
  | _ => false
private def observer (P : SProg C0) : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0)
  | .hoist e => fun sc st memo =>
      if expectedRequest e then
        .ok (((P, .bool sc.unchecked), ([], st.2 + 1)),
          {memo with starts := ("named", st.2) :: memo.starts})
      else .error "incorrect named request"
  | _ => throw "incorrect named request"

/-- Actual step reorders the complete argument list and preserves callback effects. -/
example [FreshNames] (P : SProg C0) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C0 (fromKnot C0 (observer P))).hoistCall
      (.named "S" ["b", "a"] [.num 1, .num 2]) sc st memo =
      .ok (((P, .bool sc.unchecked), ([], st.2 + 1)),
        {memo with starts := ("named", st.2) :: memo.starts}) := by
  change toKnot C0 (UncheckedPublicEntryV2.step C0 (fromKnot C0 (observer P)))
    (.hoist (.named "S" ["b", "a"] [.num 1, .num 2])) sc st memo = _
  rw [step_correspondence, toKnot_fromKnot, modifiedKnotF_named]
  simp [namedAction, C0, Contract.structFields, Contract.structName?,
    Semantics.structDef, Semantics.lookupBy, RawExpr.hasIncDec, RawExpr.any, observer, expectedRequest] <;> rfl

/-- The descended ordinary-call callback's exact error survives the valid guards. -/
example [FreshNames] (err : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C0 (allocationFailure C0 err)).hoistCall
      (.named "S" ["a", "b"] [.num 1, .num 2]) sc st memo = .error err := by
  change toKnot C0 (UncheckedPublicEntryV2.step C0 (allocationFailure C0 err))
    (.hoist (.named "S" ["a", "b"] [.num 1, .num 2])) sc st memo = _
  rw [step_correspondence, modifiedKnotF_named]
  simp [namedAction, C0, Contract.structFields, Contract.structName?,
    Semantics.structDef, Semantics.lookupBy, RawExpr.hasIncDec, RawExpr.any] <;> rfl

/-- Reordered effectful arguments are refused before any arbitrary callback. -/
example [FreshNames] (k : UncheckedPublicEntryV2.Callbacks C0)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C0 k).hoistCall
      (.named "S" ["b", "a"] [.incDec .postInc (.name "x"), .num 2]) sc st memo =
      .error "S({…}): an argument with an effect, out of the members' order" := by
  change toKnot C0 (UncheckedPublicEntryV2.step C0 k)
    (.hoist (.named "S" ["b", "a"] [.incDec .postInc (.name "x"), .num 2])) sc st memo = _
  rw [step_correspondence, modifiedKnotF_named]
  simp [namedAction, C0, Contract.structFields, Contract.structName?,
    Semantics.structDef, Semantics.lookupBy, RawExpr.hasIncDec, RawExpr.any] <;> rfl
/-- The stateful named-request observer constructs its own output certificate. -/
private def certifiedObserver (P : SProg C0) : CertifiedKnot (OutputBound C0) := by
  intro i sc
  refine ⟨observer P i sc, ?_⟩
  cases i with
  | stmt => trivial
  | callRet => trivial
  | hoist e =>
    intro _ st memo out st' memo' run
    change observer P (.hoist e) sc st memo = .ok ((out, st'), memo') at run
    unfold observer at run
    dsimp only at run
    split at run
    · cases run
      exact ElabCallHeight.height_pos _
    · cases run

/-- The certified constructor preserves the actual reordered callback's effects. -/
example (P : SProg C0) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (namedCertified C0 "S" ["b", "a"] [.num 1, .num 2] sc
      (fun i sc' _ => certifiedObserver P i sc')).val st memo =
      .ok (((P, .bool sc.unchecked), ([], st.2 + 1)),
        {memo with starts := ("named", st.2) :: memo.starts}) := by
  change namedAction C0 "S" ["b", "a"] [.num 1, .num 2] sc
    (fun i sc' _ => observer P i sc') st memo = _
  simp [namedAction, C0, Contract.structFields, Contract.structName?,
    Semantics.structDef, Semantics.lookupBy, RawExpr.hasIncDec, RawExpr.any, observer, expectedRequest] <;> rfl

/-- The actual functional inherits the internally constructed output certificate. -/
example [FreshNames] (P : SProg C0) (sc : ElabScope) :
    OutputBound C0 (.hoist (.named "S" ["b", "a"] [.num 1, .num 2])) sc
      (toKnot C0 (UncheckedPublicEntryV2.step C0
        (fromKnot C0 (erase (OutputBound C0) (certifiedObserver P))))
        (.hoist (.named "S" ["b", "a"] [.num 1, .num 2])) sc) := by
  rw [step_correspondence, toKnot_fromKnot, modifiedKnotF_namedCertified]
  exact (namedCertified C0 "S" ["b", "a"] [.num 1, .num 2] sc
    (fun i sc' _ => certifiedObserver P i sc')).property

end Named

namespace CertifiedLeaves

/-- Packaging an atomic action preserves its complete returned value and both states. -/
example (C : Contract) (a : AtomicHoist) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    (atomicHoistCertified C a sc).val st memo = .ok ((([], a.expr), st), memo) := rfl

/-- The actual public functional carries the internally constructed atomic certificate. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (a : AtomicHoist) (sc : ElabScope) :
    OutputBound C (.hoist a.expr) sc
      (toKnot C (UncheckedPublicEntryV2.step C k) (.hoist a.expr) sc) := by
  rw [step_correspondence, modifiedKnotF_atomicCertified]
  exact (atomicHoistCertified C a sc).property

/-- A tuple certificate does not turn the production refusal into success. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C k).hoistCall (.tuple args) sc st memo =
      .error "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
  change toKnot C (UncheckedPublicEntryV2.step C k) (.hoist (.tuple args)) sc st memo = _
  rw [step_correspondence, modifiedKnotF_tupleCertified]
  rfl

/-- Packaging retains size-callback error priority over the invalid allocation type. -/
example [FreshNames] (C : Contract) (err f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (allocationCallCertified C (.named "uint") f args sc
      (fun i sc' _ => toKnot C (allocationFailure C err) i sc')).val st memo = .error err := rfl

/-- Actual allocation establishes its output certificate for arbitrary callbacks. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (T : RawTy) (f : String) (args : List RawExpr) (sc : ElabScope) :
    OutputBound C (.hoist (.newArr T (.call f args))) sc
      (toKnot C (UncheckedPublicEntryV2.step C k) (.hoist (.newArr T (.call f args))) sc) := by
  rw [step_correspondence, modifiedKnotF_allocationCertified]
  exact (allocationCallCertified C T f args sc (fun i sc' _ => toKnot C k i sc')).property

end CertifiedLeaves

namespace Unary

private def expectedRequest : RawExpr → Bool
  | .call "source" [.num 7] => true
  | _ => false

private def observer (C : Contract) (P : SProg C) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .hoist e => fun sc st memo =>
      if expectedRequest e then
        .ok (((P, .bool sc.unchecked), ([], st.2 + 1)),
          {memo with starts := ("unary", st.2) :: memo.starts})
      else .error "unexpected unary operand"
  | _ => throw "unexpected unary operand"

/-- Actual unary dispatch requests the exact source call before its suffix. -/
example [FreshNames] (C : Contract) (P : SProg C)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (fromKnot C (observer C P))).hoistCall
      (.unop .not (.call "source" [.num 7])) sc st memo =
      .ok (((P, .unop .not (.bool sc.unchecked)), ([], st.2 + 1)),
        {memo with starts := ("unary", st.2) :: memo.starts}) := by
  change toKnot C (UncheckedPublicEntryV2.step C (fromKnot C (observer C P)))
    (.hoist (.unop .not (.call "source" [.num 7]))) sc st memo = _
  rw [step_correspondence, toKnot_fromKnot, modifiedKnotF_unaryCall]
  simp [unaryCallAction, unaryWithOperand, observer, expectedRequest, narrowCapture, checkedNarrow?,
    ctx, get, getThe, MonadStateOf.get,
    bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  change (Except.ok (((P ++ [], .unop .not (.bool sc.unchecked)), ([], st.2 + 1)),
    {memo with starts := ("unary", st.2) :: memo.starts}) :
    Except String (((SProg C × RawExpr) × (ECtx × Nat)) × CallMemo)) = _
  rw [List.append_nil]

/-- Operand errors propagate through actual dispatch before narrow capture. -/
example [FreshNames] (C : Contract) (err f : String) (op : UnOp)
    (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (allocationFailure C err)).hoistCall
      (.unop op (.call f args)) sc st memo = .error err := by
  change toKnot C (UncheckedPublicEntryV2.step C (allocationFailure C err))
    (.hoist (.unop op (.call f args))) sc st memo = _
  rw [step_correspondence, modifiedKnotF_unaryCall]
  rfl

private def certifiedObserver (C : Contract) (P : SProg C) :
    CertifiedKnot (OutputBound C) := by
  intro i sc
  refine ⟨observer C P i sc, ?_⟩
  cases i with
  | stmt => trivial
  | callRet => trivial
  | hoist e =>
    intro _ st memo out st' memo' run
    change observer C P (.hoist e) sc st memo = .ok ((out, st'), memo') at run
    unfold observer at run
    dsimp only at run
    split at run
    · cases run
      exact ElabCallHeight.height_pos _
    · cases run

/-- The actual functional inherits the observer's internally derived certificate. -/
example [FreshNames] (C : Contract) (P : SProg C) (op : UnOp) (sc : ElabScope) :
    OutputBound C (.hoist (.unop op (.call "source" [.num 7]))) sc
      (toKnot C (UncheckedPublicEntryV2.step C
        (fromKnot C (erase (OutputBound C) (certifiedObserver C P))))
        (.hoist (.unop op (.call "source" [.num 7]))) sc) := by
  rw [step_correspondence, toKnot_fromKnot]
  unfold erase
  rw [modifiedKnotF_unaryCertified]
  exact (unaryCallCertified C op "source" [.num 7] sc
    (fun i sc' _ => certifiedObserver C P i sc')).property

end Unary

namespace UnaryCapture
local instance : FreshNames := .ofPrefixes "tmp" "ref" "idx" "mref"
private def C0 : Contract := { vars := [] }
private def observer : UncheckedPublicEntryV2.Callbacks C0 where
  hoistCall := fun e sc st memo => match e with
    | .call "signed" [] => .ok ((([], .name "x"), ([("x", .val .int 8)], 7)),
        {memo with starts := ("signed", if sc.unchecked then st.2 + 1 else st.2) :: memo.starts})
    | _ => .error "unexpected signed operand"
  statement := fun _ => throw "unexpected signed statement"
  callRet := fun _ _ _ _ _ _ _ _ => throw "unexpected signed call-return"

private def expectedProg : SProg C0 :=
  [.of [(.user "x", .val .int)]
      (.declLocal .int (.fresh "se" 7) (some (.unop .neg rfl rfl (.simple (.local .here))))),
    .of [(.fresh "se" 7, .val .int), (.user "x", .val .int)]
      (.require (Checked.andB
        (Checked.cmpI .le rfl rfl (Checked.litI (-128) (by decide)) (.simple (.local .here)))
        (Checked.cmpI .le rfl rfl (.simple (.local .here)) (Checked.litI 127 (by decide)))))]

/-- Actual unary dispatch emits this exact negation capture and signed range
guard, retaining operand memo effects and advancing the fresh counter. -/
theorem capturedNegation (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C0 observer).hoistCall
      (.unop .neg (.call "signed" [])) {funs := []} st memo =
      .ok (((expectedProg, .name "tmp7"), ([("tmp7", .val .int 8), ("x", .val .int 8)], 8)),
        {memo with starts := ("signed", st.2) :: memo.starts}) := by
  change toKnot C0 (UncheckedPublicEntryV2.step C0 observer)
    (.hoist (.unop .neg (.call "signed" []))) {funs := []} st memo = _
  rw [step_correspondence, modifiedKnotF_unaryCall]
  unfold expectedProg
  have value : check C0 [(.user "x", .val .int)] .int (.unop .neg (.name "x")) =
      .ok (.unop .neg rfl rfl (.simple (.local .here))) := by
    rw [check, checkVia, synth, synth] <;> first | rfl | simp
  have condition := Correctness.Panic.int_narrow_condition_check (C := C0) [(.user "x", .val .int)] "tmp7" 8 (by decide) (by decide)
  simp only [unaryCallAction, unaryWithOperand, toKnot, observer, narrowCapture,
    ctx, nctx, checkIn, bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure,
    StateT.pure, get, getThe, MonadStateOf.get, StateT.get,
    liftM, MonadLift.monadLift, MonadLiftT.monadLift, Except.bind, Except.pure]
  rw [show checkedNarrow? C0 [("x", .val .int 8)] (.unop .neg (.name "x")) =
    some (.int, 8) from rfl]
  simp only [bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure,
    StateT.get, Except.bind, Except.pure]
  have context : ECtx.toNCtx [("x", .val .int 8)] = [(.user "x", .val .int)] := by decide
  rw [context, value]
  simp only [narrowCheck, bind, nctx, checkIn, pure, get, getThe, MonadStateOf.get,
    liftM, MonadLift.monadLift, MonadLiftT.monadLift]
  simp only [captureAs, freshCapture, declare, bind, ReaderT.bind, StateT.bind,
    pure, ReaderT.pure, StateT.pure, get, getThe, MonadStateOf.get, StateT.get,
    set, MonadStateOf.set, StateT.set, Except.bind, Except.pure,
    liftM, MonadLift.monadLift, MonadLiftT.monadLift, ElabM.lift, StateT.lift, checkFresh]
  have spelling : toString (Var.fresh "se" 7) = "tmp7" := rfl
  have fresh : ((Semantics.lookupBy "tmp7" [("x", LocalTy.val .int 8)]).isSome ||
    (C0.rootType "tmp7").isSome) = false := by decide
  simp only [spelling, fresh, Bool.false_eq_true, ↓reduceIte,
    show ¬256 ≤ 8 by decide, bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure,
    StateT.pure, StateT.get, Except.bind, Except.pure]
  have capturedContext : ECtx.toNCtx [("tmp7", .val .int 8), ("x", .val .int 8)] =
    [(Var.ofName "tmp7", .val .int), (.user "x", .val .int)] := by decide
  rw [capturedContext, condition]
  rfl

end UnaryCapture

/-- Certified empty blocks preserve both mutable layers without requesting a child. -/
example [FreshNames] (C : Contract) (sc : ElabScope) (k : CertifiedKnot (OutputBound C))
    (st : ECtx × Nat) (memo : CallMemo) :
    modifiedKnotF C (erase (OutputBound C) k) (.stmt (.block [])) sc st memo =
      .ok (([], st), memo) := by
  rw [modifiedKnotF_blockCertified]
  cases st
  rfl

namespace FieldPath
private def request : RawExpr → Bool
  | .call "pathLeaf" [.num 7] => true
  | _ => false
private def observer (C : Contract) (P : SProg C) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .hoist e => fun sc st memo =>
      if request e then
        .ok (((P, .name "base"), ([], st.2 + 1)),
          {memo with starts := ("path", if sc.unchecked then 1 else 0) :: memo.starts})
      else .error "incorrect path request"
  | _ => throw "incorrect path request"

/-- Actual step preserves exact leaf arguments, inner-to-outer fields and effects. -/
example [FreshNames] (C : Contract) (P : SProg C) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (fromKnot C (observer C P))).hoistCall
      (fieldPathExpr (.call "pathLeaf" [.num 7]) ["outer", "inner"]) sc st memo =
      .ok (((P, .field (.field (.name "base") "inner") "outer"), ([], st.2 + 1)),
        {memo with starts := ("path", if sc.unchecked then 1 else 0) :: memo.starts}) := by
  change toKnot C (UncheckedPublicEntryV2.step C (fromKnot C (observer C P)))
    (.hoist (fieldPathExpr (.call "pathLeaf" [.num 7]) ["outer", "inner"])) sc st memo = _
  rw [step_correspondence, toKnot_fromKnot, modifiedKnotF_fieldPath]
  simp only [fieldPathCallAction, fieldPathAction, fieldWithBase, observer, request,
    bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
    Except.pure, RawExpr.hasIndex, RawExpr.any, Bool.false_or, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

/-- Leaf errors pass through every structural suffix without synthetic success. -/
example [FreshNames] (C : Contract) (err : String) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (allocationFailure C err)).hoistCall
      (fieldPathExpr (.call "pathLeaf" [.num 7]) ["outer", "inner"]) sc st memo =
      .error err := by
  change toKnot C (UncheckedPublicEntryV2.step C (allocationFailure C err))
    (.hoist (fieldPathExpr (.call "pathLeaf" [.num 7]) ["outer", "inner"])) sc st memo = _
  rw [step_correspondence, modifiedKnotF_fieldPath]
  rfl

private def certifiedObserver (C : Contract) (P : SProg C) :
    CertifiedKnot (OutputBound C) := fun i sc => ⟨observer C P i sc, by
  cases i
  case hoist e =>
    intro _ st memo out nextState nextMemo run
    change (if request e then .ok (((P, .name "base"), ([], st.2 + 1)),
      {memo with starts := ("path", if sc.unchecked then 1 else 0) :: memo.starts})
      else .error "incorrect path request" :
        Except String (((SProg C × RawExpr) × (ECtx × Nat)) × CallMemo)) =
          .ok ((out, nextState), nextMemo) at run
    split at run
    · cases run
      exact ElabCallHeight.height_pos e
    · cases run
  all_goals trivial⟩

/-- The selected leaf supplies its bound internally before path certification. -/
example [FreshNames] (C : Contract) (P : SProg C) (sc : ElabScope) :
    OutputBound C (.hoist (fieldPathExpr (.call "pathLeaf" [.num 7]) ["outer", "inner"])) sc
      (modifiedKnotF C (erase (OutputBound C) (certifiedObserver C P))
        (.hoist (fieldPathExpr (.call "pathLeaf" [.num 7]) ["outer", "inner"])) sc) := by
  rw [modifiedKnotF_fieldPathCertified]
  exact (fieldPathCallCertified C "outer" ["inner"] "pathLeaf" [.num 7] sc
    (fun i scope _ => certifiedObserver C P i scope)).property
end FieldPath

namespace AllocationPath
local instance : FreshNames := .ofPrefixes "tmp" "ref" "idx" "mref"
private def C0 : Contract := { vars := [] }
private def request : RawExpr → Bool
  | .call "sizeLeaf" [.num 7] => true
  | _ => false
private def observer (P : SProg C0) : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0)
  | .hoist e => fun sc st memo =>
      if request e then
        .ok (((P, .name "arr"), ([("arr", .mem (.fixed (.prim .uint) 3))], 7)),
          {memo with starts := ("allocationPath", if sc.unchecked then st.2 else 0) :: memo.starts})
      else .error "incorrect allocation path"
  | _ => throw "incorrect allocation path"
private theorem boolRows : valueRows? "bool" = none := by
  have hn : narrowTy? "bool" = none := by
    rw [Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk "bool".data]
    rfl
  simp only [valueRows?, hn]
  rfl
private theorem boolType : elabTyW C0 (.named "bool") = .ok (.bool, []) := by
  simp only [elabTyW, boolRows]
  rfl
private theorem arraySynth : synth C0
    (ECtx.toNCtx [("arr", LocalTy.mem (.fixed (.prim .uint) 3))]) (.name "arr") =
    .ok (.mpath (.ref (.fixed (.prim .uint) 3)) (.var .here rfl)) := by
  rw [synth.eq_def]
  simp [ECtx.toNCtx, LocalTy.toLTy, NCtx.lookupTy, NCtx.idx, NCtx.find,
    Except.map, Ty.mapFree]
  rfl
private theorem bindOk {α β : Type} (a : α) (f : α → Except String β) :
    (Except.ok a >>= f) = f a := rfl
private theorem fixedLengthAction (C : Contract) (Γ : NCtx) (e : RawExpr) (n : Nat)
    (b : MPath C Γ.ctx (.ref (.fixed (.prim .uint) n)))
    (he : enumLit? C Γ e "length" = none) (hi : e.hasIndex = false)
    (hs : synth C Γ e = .ok (.mpath (.ref (.fixed (.prim .uint) n)) b)) :
    synth C Γ (.field e "length") = (do
      return .val .uint (.simple (← litAt C Γ .uint n))) := by
  rw [synth.eq_def]
  simp only [he, hs, hi]
  simp only [pure_bind]
  rw [bindOk]
  simp
private theorem literalThree (C : Contract) (Γ : NCtx) :
    litAt C Γ .uint 3 = .ok (.lit 3 (by decide)) := by
  have fits : PrimTy.uint.inRange 3 = true := by decide
  simp only [litAt, fits]
  rfl
private theorem lengthSynth : synth C0
    (ECtx.toNCtx [("arr", LocalTy.mem (.fixed (.prim .uint) 3))])
    (.field (.name "arr") "length") = .ok (.val .uint (.simple (.lit 3 (by decide)))) := by
  have he : enumLit? C0
      (ECtx.toNCtx [("arr", LocalTy.mem (.fixed (.prim .uint) 3))]) (.name "arr") "length" = none := by
    simp [enumLit?, ECtx.toNCtx, LocalTy.toLTy, NCtx.lookupTy]
  have hi : (RawExpr.name "arr").hasIndex = false := by
    simp [RawExpr.hasIndex, RawExpr.any]
  rw [fixedLengthAction C0 (ECtx.toNCtx [("arr", LocalTy.mem (.fixed (.prim .uint) 3))]) (.name "arr") 3 (.var .here rfl) he hi arraySynth]
  change (litAt C0 (ECtx.toNCtx [("arr", LocalTy.mem (.fixed (.prim .uint) 3))]) .uint 3 >>= _) = _
  rw [literalThree]
  rfl
private theorem sizeCheck : check C0
    (ECtx.toNCtx [("arr", LocalTy.mem (.fixed (.prim .uint) 3))])
    .uint (.field (.name "arr") "length") =
    .ok (.simple (.lit 3 (by decide))) := by
  rw [check.eq_def]
  simp only [checkVia]
  rw [lengthSynth]
  rfl

private def allocation : SProg C0 :=
  [.of [(.user "arr", .mem (.fixed (.prim .uint) 3))]
    (.declMem (.array (.prim .bool)) (.fresh "mv" 7)
      (some (.newArr (.lit 3 (by decide)) rfl)) rfl rfl)]

/-- The nonempty size path folds fixed-array length and retains exact allocation effects. -/
theorem successfulAllocation (P : SProg C0) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C0 (fromKnot C0 (observer P))).hoistCall
      (.newArr (.array (.named "bool"))
        (fieldPathExpr (.call "sizeLeaf" [.num 7]) ["length"])) sc st memo =
      .ok (((P ++ allocation, .name "mref7"),
        ([("mref7", .mem (.array (.prim .bool))), ("arr", .mem (.fixed (.prim .uint) 3))], 8)),
        {memo with starts := ("allocationPath", if sc.unchecked then st.2 else 0) :: memo.starts}) := by
  change toKnot C0 (UncheckedPublicEntryV2.step C0 (fromKnot C0 (observer P)))
    (.hoist (.newArr (.array (.named "bool"))
      (fieldPathExpr (.call "sizeLeaf" [.num 7]) ["length"]))) sc st memo = _
  rw [step_correspondence, toKnot_fromKnot, modifiedKnotF_allocationPath]
  have hTy : elabTyW C0 (.array (.named "bool")) = .ok (.ref (.array (.prim .bool)), []) := by
    rw [elabTyW, boolType]
    rfl
  simp only [allocationPathAction, fieldPathAction, fieldWithBase, observer, request,
    allocationWithSize, elabNewTy, hTy]
  conv => lhs; whnf
  simp only [elabSize, simpleOf, nctx, checkIn, bind, ReaderT.bind, StateT.bind,
    Except.bind, get, getThe, MonadStateOf.get, liftM, MonadLift.monadLift,
    MonadLiftT.monadLift, StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure,
    RawExpr.hasIndex, RawExpr.any, Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  conv => lhs; whnf
  rw [sizeCheck]
  conv => lhs; whnf
  rw [exprShape, hTy]
  simp only [List.append_nil]
  rfl

/-- A leaf failure precedes path traversal and allocation-type rejection. -/
example (err : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C0 (allocationFailure C0 err)).hoistCall
      (.newArr (.named "bool") (fieldPathExpr (.call "sizeLeaf" [.num 7]) ["length"]))
      sc st memo = .error err := by
  change toKnot C0 (UncheckedPublicEntryV2.step C0 (allocationFailure C0 err))
    (.hoist (.newArr (.named "bool") (fieldPathExpr (.call "sizeLeaf" [.num 7]) ["length"])))
      sc st memo = _
  rw [step_correspondence, modifiedKnotF_allocationPath]
  rfl

/-- Successful path evaluation reaches the later, exact allocation-type refusal. -/
example (P : SProg C0) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C0 (fromKnot C0 (observer P))).hoistCall
      (.newArr (.named "bool") (fieldPathExpr (.call "sizeLeaf" [.num 7]) ["length"]))
      sc st memo = .error "`new` of a value type" := by
  change toKnot C0 (UncheckedPublicEntryV2.step C0 (fromKnot C0 (observer P)))
    (.hoist (.newArr (.named "bool") (fieldPathExpr (.call "sizeLeaf" [.num 7]) ["length"])))
      sc st memo = _
  rw [step_correspondence, toKnot_fromKnot, modifiedKnotF_allocationPath]
  simp only [allocationPathAction, fieldPathAction, fieldWithBase, observer, request,
    allocationWithSize, elabNewTy, boolType, bind, ReaderT.bind, StateT.bind, Except.bind,
    pure, ReaderT.pure, StateT.pure, Except.pure, RawExpr.hasIndex, RawExpr.any,
    Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl
end AllocationPath

/-- Actual step inherits the constructed allocation bound without a child invariant. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (T : RawTy) (fs : List String) (f : String) (args : List RawExpr) (sc : ElabScope) :
    OutputBound C (.hoist (.newArr T (fieldPathExpr (.call f args) fs))) sc
      ((UncheckedPublicEntryV2.step C k).hoistCall (.newArr T (fieldPathExpr (.call f args) fs)) sc) := by
  change OutputBound C _ sc (toKnot C (UncheckedPublicEntryV2.step C k)
    (.hoist (.newArr T (fieldPathExpr (.call f args) fs))) sc)
  rw [step_correspondence, modifiedKnotF_allocationPathCertified]
  exact (allocationPathCertified C T fs f args sc (fun i scope _ => toKnot C k i scope)).property

namespace ModeCertified
private def failure (C : Contract) (err : String) : CertifiedKnot (OutputBound C) :=
  fun i _ => by
    refine ⟨fun _ _ => .error err, ?_⟩
    cases i <;> try trivial
    intro _ st memo out nextState nextMemo run
    cases run

/-- The selected child error survives certificate erasure and actual step routing. -/
theorem checkedChildError [FreshNames] (C : Contract) (o : OFMode) (err : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (fromKnot C (erase (OutputBound C) (failure C err)))).statement
      (.checked o [.eval [.num 0]]) {sc with overflow := none} st memo = .error err := by
  change toKnot C (UncheckedPublicEntryV2.step C (fromKnot C (erase (OutputBound C) (failure C err))))
    (.stmt (.checked o [.eval [.num 0]])) _ _ _ = _
  rw [step_correspondence, toKnot_fromKnot, modifiedKnotF_checkedCertified]
  rfl

/-- Conflicting modes refuse before any arbitrary certified child action. -/
theorem checkedModeRefusal [FreshNames] (C : Contract) (k : CertifiedKnot (OutputBound C))
    (ss : List RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (fromKnot C (erase (OutputBound C) k))).statement
      (.checked .checking ss) {sc with overflow := some .ignoring} st memo =
    .error "`checked { … }` and `ignoringOverflow { … }` do not nest in each other" := by
  change toKnot C (UncheckedPublicEntryV2.step C (fromKnot C (erase (OutputBound C) k)))
    (.stmt (.checked .checking ss)) _ _ _ = _
  rw [step_correspondence, toKnot_fromKnot, modifiedKnotF_checkedCertified]
  rfl
/-- Actual preprocessing refusal precedes every arbitrary certified callback. -/
theorem uncheckedPreprocessRefusal [FreshNames] (C : Contract) (k : CertifiedKnot (OutputBound C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (fromKnot C (erase (OutputBound C) k))).statement
      (.unchecked [.checked .checking []]) sc st memo =
    .error "`checked { … }` inside `unchecked { … }`: its operations wrap there" := by
  change toKnot C (UncheckedPublicEntryV2.step C (fromKnot C (erase (OutputBound C) k)))
    (.stmt (.unchecked [.checked .checking []])) _ _ _ = _
  rw [step_correspondence, toKnot_fromKnot, modifiedKnotF_uncheckedCertified]
  unfold uncheckedCertified uncheckedBranchAction uncheckedActionWith
  dsimp only
  cases run : uncheckStmts [.checked .checking []] <;>
    simp only [uncheckStmts] at run <;> cases run <;> rfl

/-- After real preprocessing, a certified child still returns its exact error. -/
theorem uncheckedChildError [FreshNames] (C : Contract) (err : String) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C (fromKnot C (erase (OutputBound C) (failure C err)))).statement
      (.unchecked [.eval [.num 0]]) sc st memo = .error err := by
  change toKnot C (UncheckedPublicEntryV2.step C (fromKnot C (erase (OutputBound C) (failure C err))))
    (.stmt (.unchecked [.eval [.num 0]])) _ _ _ = _
  rw [step_correspondence, toKnot_fromKnot, modifiedKnotF_uncheckedCertified]
  unfold uncheckedCertified uncheckedBranchAction uncheckedActionWith
  dsimp only
  cases run : uncheckStmts [.eval [.num 0]] <;>
    simp only [uncheckStmts, RawExpr.uncheck] at run <;> cases run <;> rfl
end ModeCertified

/-- Certified terminal routing retains exact reason bytes and both mutable layers. -/
theorem terminalCertifiedReason [FreshNames] (C : Contract)
    (k : UncheckedPublicEntryV2.Callbacks C) (message : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (UncheckedPublicEntryV2.step C k).statement (.revertMsg message) sc st memo =
      .ok (([.of (ECtx.toNCtx st.1)
        (if sc.selfFrame || sc.retainFailureData then
          .revertData [.bytes (Semantics.encodeError message.toUTF8.toList)]
        else .revert)], st), memo) := by
  change toKnot C (UncheckedPublicEntryV2.step C k)
    (.stmt (TerminalStatement.revertMsg message).raw) sc st memo = _
  rw [step_correspondence, modifiedKnotF_terminalCertified]
  change terminalStatementAction C (.revertMsg message) sc st memo = _
  simp only [terminalStatementAction, read, readThe, MonadReaderOf.read,
    ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind,
    pure, StateT.pure, Except.pure]
  cases sc.selfFrame || sc.retainFailureData <;> rfl

namespace MeasuredClosure

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- At every measure, with no stability premise, the measured triple routes the
guarded unchecked negation to the callback-free leaf with exact state and memo. -/
theorem measuredNegationLeaf [FreshNames] (C : Contract) (μ : ElabV2.Call → ElabScope → α)
    (Γ : ECtx) (dst arg : String) (dstWidth argWidth counter : Nat)
    (dstMeta argMeta : List (String × Nat)) (sc : ElabScope) (memo : CallMemo)
    (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy dst Γ = some (.val .int dstWidth dstMeta))
    (ha : Semantics.lookupBy arg Γ = some (.val .int argWidth argMeta)) :
    (measuredPublic μ C).statement (.assign (.name dst) (.unop .neg (.name arg)))
      sc (Γ,counter) memo = negationLeaf C argWidth dst arg sc (Γ,counter) memo := by
  change ((ElabV2.fix μ (modifiedKnotF C)
    (.stmt (.assign (.name dst) (.unop .neg (.name arg))))).run sc) (Γ,counter) memo = _
  rw [ElabV2.fix_eq]
  simp only [ReaderT.run, modifiedKnotF, ha, hd, unc, if_true]

/-- Original-knot stability at the measured modified knot closes the public
triple under the published rank; the stability premise is still open. -/
example [FreshNames] (C : Contract)
    (h : ElabV2.Stable (ElabV2.rank C) (knotF C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))) :
    measuredPublic (ElabV2.rank C) C =
      UncheckedPublicEntryV2.step C (measuredPublic (ElabV2.rank C) C) :=
  measuredPublic_closed _ C (modified_stable_of_stable C _ _ h)

/-- A closed triple stable under the original functional is the measured one. -/
example [FreshNames] (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (hk : k = UncheckedPublicEntryV2.step C k)
    (h : ElabV2.Stable (ElabV2.rank C) (knotF C) (toKnot C k)) :
    k = measuredPublic (ElabV2.rank C) C :=
  measuredPublic_unique _ C k hk (modified_stable_of_stable C _ _ h)

/-- Closure from the original arms outside the guarded leaf, at the measured
modified knot; the arm premises are the open stability obligation. -/
example [FreshNames] (C : Contract)
    (hoistArm : ∀ e sc, (knotF C (ElabV2.cut (ElabV2.rank C) (ElabV2.rank C (.hoist e) sc)
        (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))) (.hoist e)).run sc =
      (knotF C (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C)) (.hoist e)).run sc)
    (stmtArm : ∀ s sc Γ n memo, ¬ Guarded s sc Γ →
      knotF C (ElabV2.cut (ElabV2.rank C) (ElabV2.rank C (.stmt s) sc)
          (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))) (.stmt s) sc (Γ,n) memo =
        knotF C (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C)) (.stmt s) sc (Γ,n) memo)
    (callArm : ∀ f args res w t c rn sf sc,
      (knotF C (ElabV2.cut (ElabV2.rank C) (ElabV2.rank C (.callRet f args res w t c rn sf) sc)
          (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))) (.callRet f args res w t c rn sf)).run sc =
        (knotF C (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
          (.callRet f args res w t c rn sf)).run sc) :
    measuredPublic (ElabV2.rank C) C =
      UncheckedPublicEntryV2.step C (measuredPublic (ElabV2.rank C) C) :=
  measuredPublic_closed _ C (modified_stable_of_arms C _ _ hoistArm stmtArm callArm)

/-- The guarded unchecked negation is excluded from the statement-arm premise. -/
example (dst arg : String) (sc : ElabScope) (Γ : ECtx) (dw aw : Nat)
    (dm am : List (String × Nat)) (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy dst Γ = some (.val .int dw dm))
    (ha : Semantics.lookupBy arg Γ = some (.val .int aw am)) :
    Guarded (.assign (.name dst) (.unop .neg (.name arg))) sc Γ :=
  ⟨dst, arg, aw, dw, am, dm, rfl, unc, ha, hd⟩

section GenericHoist
variable [FreshNames] (C : Contract)

/-- The generic nonrecursive hoist assembly discharges the hoist premise at the
measured modified knot under the published rank, for an actual literal. -/
example (sc : ElabScope) :
    (knotF C (ElabV2.cut (ElabV2.rank C) (ElabV2.rank C (.hoist (.num 7)) sc)
        (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))) (.hoist (.num 7))).run sc =
      (knotF C (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C)) (.hoist (.num 7))).run sc :=
  Generic.modified_nonrecursive_dispatch _ _ sc trivial

/-! Every generic refusal and leaf assembly instantiates at the modified knot. -/
example := @Generic.opAssign_refusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.numericUnary_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.decodeBadArity_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.erc7201Literal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.publicDecodeTuple_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.internalDecodeMalformed_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.leafUnary_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.leafBinary_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.leafShortCircuit_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.leafConditional_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.conversionBadArity_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.leafAccess_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.bytesPrefixRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.leafConversion_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.bytesPrefixTypeRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.leafModular_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.leafIncDec_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.namedRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.selectorEmptyRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.selectorCallBadArity_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.selectorCallCalleeRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.erc7201BadArity_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.zeroModulus_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.hashTupleRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.tuple_refused C _ (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.selectorCallFieldRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))

/-- A tuple-field receiver of `abi.encodeCall` is refused at the empty context. -/
example : encodeSelector? C ([] : ECtx) "abi.encodeCall" [.field (.tuple []) "f", .tuple []] =
    .error "abi.encodeCall: an external function member is required" :=
  Generic.badField_refused C [] _ _ trivial
example := @Generic.packedTupleRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.standardTupleRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @Generic.selectorTupleRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))

/-- At the modified knot, a single tuple argument list refuses with the structural message. -/
example : (ElabAgree.callBodyRec C (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))).hoistArgs
    [.tuple [.num 1]] = throw Generic.tupleRefusal :=
  Generic.tuple_args_refused _ _
example := @GenericRefusal.bytesIndexTupleRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.bytesIndexTupleIndexRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.callValueRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.sliceAtTupleRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.sliceCopyTupleRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.sliceDecodeTupleRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.sliceLengthTupleRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.structBadArity_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.sliceIndexTupleRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.selectorPayloadTupleRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.signaturePayloadTupleRefusal_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.sliceDescriptorLength_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.sliceDescriptorNumericLength_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.sliceDescriptorLeafLength_dispatch C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
example := @GenericRefusal.opAssign_entry_cut C _ ElabV2.Rank _ _ (ElabV2.rank C) (ElabV2.fix (ElabV2.rank C) (modifiedKnotF C))
end GenericHoist

end MeasuredClosure

end Solidity.ModifiedCallbackClosureV2.Controls

/-! ## The closing construction and the refinement of the arms

Over muted callbacks, each run of an arm is that refusal or unchanged. -/

namespace Solidity.ElabRefine.Controls

open Solidity Semantics ElabAgree ElabV2 Stratified

/-- A functional that observes its own refusal: it answers where the callback
refuses, and refuses where the callback answers. -/
def liar (K : Knot Unit fun _ => Unit) : Knot Unit fun _ => Unit := fun i sc st m =>
  match K i sc st m with
  | .ok _ => .error "answered"
  | .error _ => .ok (((), st), m)

/-- It has no closed knot, so the premise of `close` can fail. -/
theorem liar_open (K : Knot Unit fun _ => Unit) : K ≠ liar K := by
  intro h
  have e := congrFun (congrFun (congrFun (congrFun h ()) { funs := [] }) ([], 0)) {}
  unfold liar at e
  cases hk : K () { funs := [] } ([], 0) {} <;> rw [hk] at e <;> cases e

example : ¬Steps (α := Nat) (fun _ _ => 0) liar := fun h => liar_open _ (close_eq h)

/-- The premise can hold: the identity functional steps at one level. -/
example : Steps (ι := Unit) (β := fun _ => Unit) (α := Nat) (fun _ _ => 0) (fun K => K) :=
  fun _ _ i sc _ h st m => h i sc rfl st m

variable {C : Contract} [FreshNames] (b : String) (sc : ElabScope) (rd : ElabRec C)

/-- The record whose expression callback refuses with `b`. -/
def muted : ElabRec C := { rd with hoist := fun _ => throw b }

omit [FreshNames] in
theorem muted_up : RecUp C b sc (muted b rd) rd := by
  constructor <;> intros <;> first | exact fun _ _ => .inl rfl | exact up_refl _ _ _

/-- Each arm over the muted record refuses with `b` or answers unchanged. -/
example (e : RawExpr) (s : RawStmt) :
    Up b sc (hoistWith C (muted b rd) e) (hoistWith C rd e) ∧
      Up b sc (hoistStmtWith C (muted b rd) s) (hoistStmtWith C rd s) ∧
      Up b sc (elabStmt1With C (muted b rd) s) (elabStmt1With C rd s) ∧
      Up b sc (elabStmtPWith C (muted b rd) s) (elabStmtPWith C rd s) :=
  ⟨hoistWith_up (muted_up ..) e, hoistStmtWith_up (muted_up ..) s,
    elabStmt1With_up (muted_up ..) s, elabStmtPWith_up (muted_up ..) s⟩

/-- For the expression arm both cases occur: a name asks no callback, a complement asks for its operand. -/
example (st : ECtx × Nat) (m : CallMemo) :
    hoistWith C (muted b rd) (.name "x") sc st m = .ok ((([], .name "x"), st), m) := by
  unfold hoistWith
  rfl

example (st : ECtx × Nat) (m : CallMemo) :
    hoistWith C (muted b rd) (.unop .bnot (.name "x")) sc st m = .error b := by
  unfold hoistWith
  rfl

/-- The call arm: with the dispatch callbacks muted and the bodies kept. -/
example (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (t c n sf : Bool) :
    Up b sc
      (elabCallRetWith C { rd with
          callValue := fun _ _ _ _ _ => throw b
          fnDispatch := fun _ _ _ _ _ _ => throw b
          fnMemoryDispatch := fun _ _ _ => throw b } f args res w t c n sf)
      (elabCallRetWith C rd f args res w t c n sf) :=
  elabCallRetCore_up (fun _ _ _ _ _ _ => .inl rfl) (fun _ _ _ _ _ => .inl rfl)
    (fun _ _ _ _ => .inl rfl) (fun _ _ _ _ _ => agree_refl _ _)
    (fun _ _ _ _ _ _ _ _ => agree_refl _ _)

/-- The knot that keeps only the inlined self-calls and refuses all else with `b`. -/
def mutedKnot (K : Knot Call (Call.Res C)) : Knot Call (Call.Res C)
  | .hoist _ => throw b
  | .stmt _ => throw b
  | .callRet f as res w t c n sf => if sf then K (.callRet f as res w t c n sf) else throw b

omit [FreshNames] in
theorem mutedKnot_up (K : Knot Call (Call.Res C)) : KnotUp C b sc (mutedKnot b K) K where
  hoist _ _ _ := fun _ _ => .inl rfl
  stmt _ _ _ := fun _ _ => .inl rfl
  call _ _ _ _ _ _ _ sf _ _ _ := by
    cases sf
    · exact fun _ _ => .inl rfl
    · exact up_refl _ _ _
  self _ _ _ _ _ _ := agree_refl _ _

/-- The records assembled over the two knots refine, and an arm over them does. -/
example (K : Knot Call (Call.Res C)) (e : RawExpr) :
    Up b sc (hoistWith C (recOf (fun e => mutedKnot b K (.hoist e)) (mutedKnot b K)) e)
      (hoistWith C (recOf (fun e => K (.hoist e)) K) e) :=
  hoistWith_up ((mutedKnot_up b sc K).recOf fun _ _ _ => .inl rfl) e

end Solidity.ElabRefine.Controls
