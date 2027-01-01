import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch

/-! The call-tail payment bound with an added root for push power assignment.

`request_no_power` covers the statements generated while preparing a conversion,
an argument or the push receiver, and the statements requested directly by the
tail. It traverses both branches of every memory dispatch test, through the
terminal revert. `loops_stays` uses that absence to carry the landed bound to
any payment with the transfer supplied by `EntryWritesCharge.loops_transfer`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryPowerTail
open Semantics ElabV2 ElabAgree.HoistCallTailDecreases ElabV3.StructLiterals
open TailLexLift (TailRequest)

variable {root : RawStmt → List RawExpr} {C : Contract} {R : RawExpr → RawExpr → Prop}
  {sc : ElabScope} {f : String} {args : List RawExpr} {i : Call} {s : RawStmt}

/-- Only a push power assignment can contribute an added root. -/
def Supported (root : RawStmt → List RawExpr) : Prop :=
  ∀ s, (∀ b r, s ≠ .pushOpAssign .pow b r) → root s = []

private theorem generated_no_power (supported : Supported root) {e : RawExpr}
    (h : Generated R e s) : s.flatMapDeep root = [] := by
  unfold Supported at supported
  cases h
  case power hs =>
    simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, supported]
  case shortCircuit hs | ternary hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, supported]
  all_goals simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, supported]

private theorem requests_no_power (supported : Supported root) {a : RawExpr}
    (h : Requests C R a (.stmt s)) : s.flatMapDeep root = [] := by
  generalize eq : Call.stmt s = i at h
  induction h with
  | call | named => cases eq
  | operand _ _ ih => exact ih eq
  | generated h => cases eq; exact generated_no_power supported h

private theorem memoryChain_no_power (supported : Supported root)
    (tag : RawExpr) (dst : String) (values : List RawExpr) (sc : ElabScope)
    (cands : List (String × Nat)) :
    (CallArm.memoryChain tag dst values
      (if sc.selfFrame || sc.retainFailureData then CallArm.panicRevert else .revert)
      cands).flatMapDeep root = [] := by
  unfold Supported at supported
  induction cands with
  | nil =>
    simp only [CallArm.memoryChain, List.foldr_nil]
    split <;> simp [CallArm.panicRevert, RawStmt.flatMapDeep_eq, RawStmt.blocks, supported]
  | cons c cs ih =>
    simp only [CallArm.memoryChain, List.foldr_cons]
    rw [RawStmt.flatMapDeep_eq root (.ite ..)]
    simpa [CallArm.memoryChain, RawStmt.blocks, RawStmt.flatMapDeep_eq root (.assign ..),
      supported] using ih

/-- Every statement requested by the call tail has an empty added-root traversal. -/
theorem request_no_power (supported : Supported root)
    (request : TailRequest C R sc f args (.stmt s)) : s.flatMapDeep root = [] := by
  have empty := supported
  unfold Supported at empty
  cases request with
  | conversion _ _ h | argument _ _ _ h | base _ h => exact requests_no_power supported h
  | lateCopy => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, empty]
  | structCapture =>
    unfold ElabV3.StructLiterals.capture
    split <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, empty]
  | structWrite _ _ hs =>
    simp only [writes, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨m, _, rfl⟩ <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, empty]
  | push => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, empty]
  | dispatchCapture _ _ hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, empty]
  | dispatchTree dst => exact memoryChain_no_power supported _ dst _ sc _

/-- Adding the push power charge does not raise the payment of a call-tail request
above its parent. The transfer compares the new payment with the free-call
payment, with equality at entries whose statements have no added root. -/
theorem loops_stays {loops : Call → ElabScope → Nat} (supported : Supported root)
    (transfer : ∀ i sc, DispatchReserve.base (fun _ _ => 0) .payment i sc ≤ loops i sc ∧
      ((∀ s, i = .stmt s → s.flatMapDeep root = []) →
        loops i sc = DispatchReserve.base (fun _ _ => 0) .payment i sc))
    (keep : ∀ e a, R e a → OutputsPayment.powers a ≤ OutputsPayment.powers e)
    (request : TailRequest C R sc f args i) :
    loops i sc ≤ loops (.hoist (.call f args)) sc := by
  have child := (transfer i sc).2 fun s eq => by
    subst i
    exact request_no_power supported request
  have parent := (transfer (.hoist (.call f args)) sc).1
  have baseline : DispatchReserve.base (fun _ _ => 0) .payment = EntryTailDispatch.loops :=
    DispatchReserve.value_payment _
  rw [baseline] at child parent
  rw [child]
  exact Nat.le_trans (EntryTailDispatch.loops_stays keep request) parent

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTail.request_no_power' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request_no_power
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerTail.loops_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loops_stays
end Solidity.ElabKnotLaws.RankClosed.EntryPowerTail
