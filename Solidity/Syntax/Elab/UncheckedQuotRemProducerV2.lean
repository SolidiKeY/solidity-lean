import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Correctness.Elab.KnotStable.HoistConversionConditional

/-!
# Unchecked quotient/remainder producer v2 — candidate under review

H8184/H8210 additive closed-entry prerequisite. This is not a frozen or
approved semantic interface. Both the binding consumer and diagram owner
require changes before approval; successor adoption remains separate.
Every existing producer, Source semantics, accepted-input obligation and
registered goal remains unchanged. No universal-goal completion is claimed.

## Executable boundary

`callbackRecord` reuses existing closed producer bodies. `hoistDepth` exposes
call layers; its depth-zero fallback is the unchanged public hoister.
`hoistDepth_conversion` factors a selected conversion through argument
hoisting and the original capture, retaining the entire result. Its selector
condition is a LOCAL helper condition, to be derived for every generated cast
in a final receipt. It is not a new premise for the parent theorem.

`step` selects actual plain integer locals of identical supported signedness
and width (8 through 256, in steps of 8), allowing all destination/operand
aliases. The source conversion family is Arithmetic.quotientBlock's three
identity conversions. Mixed-width promotion needs separate production laws.
Selected unchecked assignments use closed bodies and divisor guards;
nonselected arms retain the public hoister. `elabStmtP` recurses through
strictly smaller statement-rank callbacks and retains the old producer for
other requests. `elabStmtsP` sequences that entry. These are candidate
computations, not acceptance, coverage or arithmetic preservation proofs.

The public entry retains UncheckedEntryV2.prepareEntry, preserving its
caller-mode wrapping. That pass can reject signed loop conditions admitted
by v1. H8248 preserves this behavior for this partial delivery; admission
reconciliation remains a separate prerequisite, with the original parent
obligation open and no exclusion. Explicit regions reuse the existing arm's
preprocessing and both reader fields, unchecked and overflow. Coverage must
include plain blocks, branches, loops, checked/unchecked nesting and generated
callbacks; falling back to a public producer does not prove agreement or
repair coverage. Partial v1 has no asserted defining equation here.

## Required receipt and preservation contract

Receipt is the conjunction of the actual additive public run
returning the full (emitted program, ECtx/counter, CallMemo) tuple and
SProg.chain returning the actual final context/program. Production laws must
derive emitted guards/captures/assignment from supported typed local lookups,
not assume the desired program, successful Source run, nonzero divisor,
destination distinctness, producer agreement or global knot stability.

Full-state mapping is relative to the selected closed action. It alone proves
neither public acceptance nor runtime agreement. Signed captures may enlarge
the final context: placement, capture values, embedding, original-variable
and frame preservation must account for the complete success/failure state.
The frozen same-context arithmetic simulations do not erase those captures.
The new receipt does not establish frozen Checker.ElaborationReceipt or
ProductionV2. Their actual adapter/linkage, retaining Accepted and SameInput,
is separate consumer work; copying their shape is not that proof.

`guardStmt` preserves code-0x12 guard order before its original statement.
It is deliberately nonrecursive. Safety must be proved on actual emitted
statements: filtering can drop code-0x11 touches protecting earlier failures.
Use Checked.divPG/panicStmt, not wholesale Prog.withPanics. Prove exact zero
payloads, success, signed minimum divided by -1 including width256, operand order,
aliasing and complete errors/states. Preserve locals, counter and BOTH memo
fields separately from target execution-state correctness. Enum-before-cast
selection and sufficient transparent depth must be derived, not excluded.

Public-route controls in the leased Examples module must cover widths8/256,
both operations/signs, zero, minimum divided by -1, aliases and nested modes. General
laws quantify all supported widths; controls cannot replace them. Remaining
obligations include these laws, unconditional acceptance/mode preservation,
renewed two-owner review, unchanged gates and H71 delivery.

Preserve diagnostic 8aa48110c80e292dbbc6ef8fcf50f65af6dc3775: externally
materialized uint256 quotient/remainder at17/0 yields empty target revert,
while converted Source yields panicData divZero. Its quoted execution is
kernel checked; it is neither an unconditional producer receipt nor a
refutation of loweringBySimulationV3. Historical evidence may be UNVERIFIABLE.
-/

namespace Solidity.UncheckedQuotRemProducerV2

variable (C : Contract) [FreshNames]

/-- Assemble existing bodies around explicit expression and statement callbacks.
The ordinary call-return boundary remains the unchanged public producer. -/
def callbackRecord (h : RawExpr → ElabM (SProg C × RawExpr))
    (stmt : RawStmt → ElabM (SProg C)) : ElabRec C :=
  elabRecWithProducers C
    (elabRecWithCallbacks C h stmt (@Solidity.elabCallRet C _))
    (panicProducerWithCallbacks C stmt (@Solidity.elabCallRet C _))

/-- Transparent call layers around the existing structural hoister. Exhaustion
uses the existing producer at depth zero; this is not an acceptance theorem
for the whole route. No equality with partial v1
is asserted; selected-kernel proofs must show that its fallback is not used. -/
def hoistDepth (stmt : RawStmt → ElabM (SProg C)) :
    Nat → RawExpr → ElabM (SProg C × RawExpr)
  | 0 => Solidity.hoist C
  | n + 1 => hoistWithCallbacks C
      (hoistWith C (callbackRecord C (hoistDepth stmt n) stmt))
      stmt (@Solidity.elabCallRet C _)

/-- The budget is read after the existing preprocessing, from the expression
actually passed to hoisting. Primitive casts still use the original arm. -/
def hoist (stmt : RawStmt → ElabM (SProg C)) (e : RawExpr) :
    ElabM (SProg C × RawExpr) := hoistDepth C stmt (e.nodes + 1) e

/-- A transparent selected statement body. Recursive statement callbacks are
explicit; this helper takes the recursive dispatcher as a callback. -/
def closedStmtPWith (stmt : RawStmt → ElabM (SProg C)) (s : RawStmt) :
    ElabM (SProg C) :=
  elabStmtPClosedWith C (callbackRecord C (hoist C stmt) stmt) s

/-- Full-action linkage to the existing closed body, with no output premise. -/
theorem closedStmtPWith_eq (stmt : RawStmt → ElabM (SProg C)) (s : RawStmt) :
    closedStmtPWith C stmt s =
      elabStmtPClosedWith C (callbackRecord C (hoist C stmt) stmt) s := rfl

/-- A call-layer successor is the original structural wrapper and hoist body,
with the shallower expression callback and identical statement/call hooks. -/
theorem hoistDepth_succ (stmt : RawStmt → ElabM (SProg C)) (n : Nat) :
    hoistDepth C stmt (n + 1) = hoistWithCallbacks C
      (hoistWith C (callbackRecord C (hoistDepth C stmt n) stmt))
      stmt (@Solidity.elabCallRet C _) := rfl

/-- A raw call reaches the transparent original hoist body at the next layer,
not the private partial fallback used by the public v1 hoister. -/
theorem hoistDepth_succ_call (stmt : RawStmt → ElabM (SProg C)) (n : Nat)
    (f : String) (args : List RawExpr) :
    hoistDepth C stmt (n + 1) (.call f args) =
      hoistWith C (callbackRecord C (hoistDepth C stmt n) stmt) (.call f args) := by
  simp only [hoistDepth_succ, hoistWithCallbacks, ElabHoist.namedStructural,
    ElabHoist.hoistStructural, RawExpr.nodes]
  rw [Nat.add_comm 1 (RawExpr.nodesList args), ElabHoist.hoistFuel]
  rfl

/-- Exact conversion callback equation, retaining the complete result. Selection
is explicit here and must be derived for generated casts in the final receipt;
this helper neither supplies a cast-selection premise to that receipt nor
establishes sufficient depth or independence from the depth-zero fallback. -/
theorem hoistDepth_conversion (stmt : RawStmt → ElabM (SProg C)) (n : Nat)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (a : RawExpr) (arm : ElabAgree.Conversion.Arm)
    (hsel : ElabAgree.Conversion.select C sc f [a] = some arm) :
    hoistDepth C stmt (n + 1) (.call f [a]) sc st memo = (do
      let (P, a) ← hoistDepth C stmt n a
      let (Q, e) ← arm.capture C f a
      pure (P ++ Q, e)) sc st memo := by
  rw [hoistDepth_succ_call]
  exact ElabAgree.Conversion.hoistWith_conversion_single C
    (callbackRecord C (hoistDepth C stmt n) stmt) sc st memo f a arm hsel

/-- Transform only the returned program. The transformation is a parameter;
no panic insertion or arithmetic contract is selected by this helper. -/
def mapProgram (f : SProg C → SProg C) (action : ElabM (SProg C)) :
    ElabM (SProg C) := f <$> action

omit [FreshNames] in
/-- Exact preservation of the error or the entire success-state tuple,
including locals, fresh counter and both fields of the elaboration memo. -/
theorem mapProgram_run (f : SProg C → SProg C) (action : ElabM (SProg C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    mapProgram C f action sc st memo =
      (action sc st memo).map
        (fun ((P, after), memoAfter) => ((f P, after), memoAfter)) := by
  change (do
    let ((P, after), memoAfter) ← action sc st memo
    pure ((f P, after), memoAfter)) = _
  cases action sc st memo with
  | error err => rfl
  | ok out =>
    rcases out with ⟨⟨P, after⟩, memoAfter⟩
    rfl

/-- Candidate divisor-only instrumentation in original guard order. Its safety
for the generated family remains a semantic proof obligation, not a general
filtering theorem. Container contents are handled by their own callbacks. -/
def guardStmt (s : SStmt C) : SProg C :=
  (s.s.panics.filter (fun kg => kg.1 == 0x12)).map
    (fun (code, condition) => SStmt.of s.Γ (panicStmt code condition)) ++ [s]

def guardProg (P : SProg C) : SProg C := P.flatMap (guardStmt C)

/-- Membership in the plain supported integer-local family, not a refusal.
Other local kinds and widths enter the nonselected body with its original hoister. -/
def integerLocal (Γ : ECtx) (x : String) : Option (PrimTy × Nat) :=
  match Semantics.lookupBy x Γ with
  | some (.val p n []) =>
    if (p = .uint ∨ p = .int) ∧ n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256 then some (p, n)
    else none
  | _ => none

/-- Select actual same-type locals, not names that may resolve to storage.
Aliases of the destination with either operand remain selected. -/
def selected (sc : ElabScope) (Γ : ECtx) : RawStmt → Bool
  | .assign (.name d) (.binop .div (.name a) (.name b))
  | .assign (.name d) (.binop .mod (.name a) (.name b)) =>
    match integerLocal Γ d, integerLocal Γ a, integerLocal Γ b with
    | some t, some u, some v => sc.unchecked && decide (t = u ∧ u = v)
    | _, _, _ => false
  | _ => false

/-- Candidate one-step public body. Only selected arithmetic uses transparent
cast hoisting and divisor guards. All other arms retain the public hoister. -/
def step (stmt : RawStmt → ElabM (SProg C)) (s : RawStmt) : ElabM (SProg C) := do
  if selected (← read) (← ctx) s then
    mapProgram C (guardProg C) (closedStmtPWith C stmt s)
  else
    Solidity.elabStmtPClosedWith C (callbackRecord C (Solidity.hoist C) stmt) s

/-- Candidate recursive entry, not an approved semantic interface. Smaller
structural/lowered-loop callbacks recurse; other requests retain the old
producer. Coverage must prove the selected family never escapes this route. -/
def elabStmtP (s : RawStmt) : ElabM (SProg C) :=
  step C (fun t =>
    if _h : WellFoundedRelation.rel (ElabLoopMeasure.stmtRank t)
        (ElabLoopMeasure.stmtRank s) then elabStmtP t
    else Solidity.elabStmtP C t) s
termination_by ElabLoopMeasure.stmtRank s
decreasing_by exact _h

/-- Candidate public list entry with the existing caller-mode prepass.
Its known v1 acceptance gap remains unresolved; it is not a new exclusion. -/
def elabStmtsP (ss : List RawStmt) : ElabM (SProg C) := do
  let sc ← read
  elabStmtsPWith C (elabStmtP C) (UncheckedEntryV2.prepareEntry sc.unchecked ss)

omit [FreshNames] in
private theorem prepareExpr_name (x : String) :
    UncheckedEntryV2.prepareExpr (.name x) = .name x := by
  unfold UncheckedEntryV2.prepareExpr RawExpr.mapM
  have hp : 0 < RawExpr.mapMSlack + (RawExpr.name x).fuel := by
    unfold RawExpr.mapMSlack
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [hn, RawExpr.mapMFuel]
  rfl

omit [FreshNames] in
/-- The existing caller prepass leaves named quotient/remainder inputs intact. -/
theorem prepareEntry_quotrem (unc rem : Bool) (d a b : String) :
    UncheckedEntryV2.prepareEntry unc
      [.assign (.name d) (.binop (if rem then .mod else .div) (.name a) (.name b))] =
      [.assign (.name d) (.binop (if rem then .mod else .div) (.name a) (.name b))] := by
  have hd := UncheckedEntryV2.prepareExpr_binop .div (.name a) (.name b) (by rfl)
  have hm := UncheckedEntryV2.prepareExpr_binop .mod (.name a) (.name b) (by rfl)
  cases unc <;> cases rem <;>
    simp only [UncheckedEntryV2.prepareEntry, Bool.false_eq_true, ↓reduceIte,
      UncheckedEntryV2.prepareList, UncheckedEntryV2.prepareStmt, Bool.not_true,
      RawStmt.mapExprsM, Function.comp_apply, hd, hm, prepareExpr_name,
      UncheckedEntryV2.wrapOp] <;> rfl

omit [FreshNames] in
/-- Selection supplies prepass stability, never a receipt premise. -/
theorem prepareEntry_selected (sc : ElabScope) (Γ : ECtx) (s : RawStmt)
    (hs : selected sc Γ s = true) :
    UncheckedEntryV2.prepareEntry sc.unchecked [s] = [s] := by
  unfold selected at hs
  split at hs
  · rename_i d a b
    exact prepareEntry_quotrem sc.unchecked false d a b
  · rename_i d a b
    exact prepareEntry_quotrem sc.unchecked true d a b
  · contradiction

/-- Exact one-step dispatch, retaining the complete result on both branches.
This is not an equality to the partial public v1 producer. -/
theorem step_run (stmt : RawStmt → ElabM (SProg C)) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    step C stmt s sc st memo =
      if selected sc st.1 s then
        (closedStmtPWith C stmt s sc st memo).map
          (fun ((P, after), memoAfter) => ((guardProg C P, after), memoAfter))
      else Solidity.elabStmtPClosedWith C
        (callbackRecord C (Solidity.hoist C) stmt) s sc st memo := by
  change ((if selected sc st.1 s then mapProgram C (guardProg C)
    (closedStmtPWith C stmt s) else Solidity.elabStmtPClosedWith C
      (callbackRecord C (Solidity.hoist C) stmt) s) sc st memo) = _
  split
  · exact mapProgram_run C _ _ sc st memo
  · rfl

omit [FreshNames] in
/-- Success exposes an actual input run and its mapped output; no expected
emission is a premise, and both state layers are retained. -/
theorem mapProgram_success (f : SProg C → SProg C) (action : ElabM (SProg C))
    (sc : ElabScope) (st after : ECtx × Nat) (memo memoAfter : CallMemo)
    (out : SProg C) :
    mapProgram C f action sc st memo = .ok ((out, after), memoAfter) ↔
      ∃ P, action sc st memo = .ok ((P, after), memoAfter) ∧ f P = out := by
  rw [mapProgram_run]
  cases h : action sc st memo with
  | error err => simp [Except.map]
  | ok result =>
    rcases result with ⟨⟨P, st'⟩, m'⟩
    simp [Except.map, Prod.mk.injEq, and_assoc, and_comm]

/-- The exact callback selected by the recursive public entry. -/
def next (s t : RawStmt) : ElabM (SProg C) :=
  if WellFoundedRelation.rel (ElabLoopMeasure.stmtRank t) (ElabLoopMeasure.stmtRank s)
  then elabStmtP C t else Solidity.elabStmtP C t

/-- Full-action equation of the actual candidate public entry. -/
theorem elabStmtP_eq (s : RawStmt) :
    elabStmtP C s = step C (next C s) s := by
  rw [elabStmtP]
  rfl

theorem elabStmtsP_single (s : RawStmt) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo)
    (hp : UncheckedEntryV2.prepareEntry sc.unchecked [s] = [s]) :
    elabStmtsP C [s] sc st memo = elabStmtP C s sc st memo := by
  change elabStmtsPWith C (elabStmtP C)
    (UncheckedEntryV2.prepareEntry sc.unchecked [s]) sc st memo = _
  rw [hp]
  simp [elabStmtsPWith]

/-- Actual public success yields the closed run and its emitted guards, with
both complete state layers. Determining that closed program remains separate. -/
theorem public_single_selected (s : RawStmt) (sc : ElabScope)
    (st after : ECtx × Nat) (memo memoAfter : CallMemo) (out : SProg C)
    (hs : selected sc st.1 s = true) :
    elabStmtsP C [s] sc st memo = .ok ((out, after), memoAfter) ↔
      ∃ P, closedStmtPWith C (next C s) s sc st memo =
        .ok ((P, after), memoAfter) ∧ guardProg C P = out := by
  rw [elabStmtsP_single C s sc st memo (prepareEntry_selected sc st.1 s hs),
    elabStmtP_eq, step_run, if_pos hs]
  simpa only [mapProgram_run] using
    mapProgram_success C (guardProg C) (closedStmtPWith C (next C s) s)
      sc st after memo memoAfter out

/-- Candidate versioned receipt at the actual entry and placement boundary.
It is not the frozen goal-side receipt and does not assert its own existence. -/
def Receipt (names : List Var) (initial : Ctx) (raw : List RawStmt)
    (sc : ElabScope) (before after : ECtx × Nat) (memoBefore memoAfter : CallMemo)
    (emitted : SProg C) (program : Blk C initial) : Prop :=
  elabStmtsP C raw sc before memoBefore = .ok ((emitted, after), memoAfter) ∧
    SProg.chain names initial emitted = .ok program

/-- The real singleton receipt exposes actual guard production and placement.
No expected assignment or successful source execution is assumed. -/
theorem receipt_single_selected (names : List Var) (initial : Ctx)
    (s : RawStmt) (sc : ElabScope) (before after : ECtx × Nat)
    (memoBefore memoAfter : CallMemo) (emitted : SProg C) (program : Blk C initial)
    (hs : selected sc before.1 s = true) :
    Receipt C names initial [s] sc before after memoBefore memoAfter emitted program ↔
      ∃ P, closedStmtPWith C (next C s) s sc before memoBefore =
        .ok ((P, after), memoAfter) ∧ guardProg C P = emitted ∧
        SProg.chain names initial (guardProg C P) = .ok program := by
  unfold Receipt
  rw [public_single_selected C s sc before after memoBefore memoAfter emitted hs]
  constructor
  · rintro ⟨⟨P, hp, he⟩, hc⟩
    exact ⟨P, hp, he, by simpa only [he] using hc⟩
  · rintro ⟨P, hp, he, hc⟩
    exact ⟨⟨P, hp, he⟩, by simpa only [he] using hc⟩

end Solidity.UncheckedQuotRemProducerV2

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistDepth_succ_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistDepth_succ_call

/-- info: 'Solidity.UncheckedQuotRemProducerV2.mapProgram_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.mapProgram_run

/-- info: 'Solidity.UncheckedQuotRemProducerV2.hoistDepth_conversion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.hoistDepth_conversion

/-- info: 'Solidity.UncheckedQuotRemProducerV2.receipt_single_selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.receipt_single_selected
/-- info: 'Solidity.UncheckedQuotRemProducerV2.step_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.UncheckedQuotRemProducerV2.step_run
