import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryWritesCharge
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementOwn
import Solidity.Correctness.Elab.KnotStable.RankClosed.SelfCallHeads
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementPushPopReserve

/-! Transfer the charge comparisons for the pushed argument and direct late copies at the
original statement and reader. `requests_no_roots` covers all emitted statements, including
nested branches and the power loop. `push_value` and `runs_pushed` keep the getter run and its
storage-array result. `own_late_copy` and `empty_late_copy` cover the direct copy edges. -/

namespace Solidity.ElabKnotLaws.RankClosed.WriteGeneratedCharges
open ElabV2 ElabAgree
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.ReceiverPushDecreases (Received StorageArray getterCall pushOn)
open DispatchReserve (Light Scheme scheme_light value)
open SelfCallHeads (rootsV2 selfRoots valueV2 valueV2_eq)
open EntryStatementValue (entryValue entryValue_eq errorRoots valueAt valueAt_le)
open EntryStatementWrites (headed)
open EntryWritesCharge (free loops loops_transfer powerRoots)
open StatementAnyRank (EmptyEdge OwnEdge OwnField)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S T : ElabScope → Scheme}
  {i : Call} {s : RawStmt} {sc : ElabScope}

/-- The extra root readers are empty throughout a generated child. -/
structure NoAddedRoots (i : Call) : Prop where
  self : ∀ t, i = .stmt t → t.flatMapDeep selfRoots = []
  error : ∀ t, i = .stmt t → t.flatMapDeep errorRoots = []
  power : ∀ t, i = .stmt t → t.flatMapDeep powerRoots = []

/-- The structural classification covers every request of hoisting an expression. -/
theorem requests_no_roots {a : RawExpr} (request : Requests C R a i) : NoAddedRoots i := by
  rcases RaisedStatementOwn.requests_shape request with ⟨_, rfl⟩ | ⟨t, rfl, emitted⟩
  · exact ⟨nofun, nofun, nofun⟩
  · constructor <;> intro other eq <;> cases eq <;>
      exact RaisedStatementOwn.emitted_none (fun st plain => by cases st <;> first | rfl | cases plain) emitted

/-- The argument preparer copies an existing value by name. -/
theorem copy_no_roots (U : RawTy) (y x : String) : NoAddedRoots (.stmt (.declMemory U y (some (.name x)))) := by
  constructor <;> intro other eq <;> cases eq <;> rw [RawStmt.flatMapDeep_eq] <;> rfl

/-- The comparisons before adding self calls, error calls and the write power charge. -/
def PlainComparisons (S T : ElabScope → Scheme) (i : Call) (sc : ElabScope) (s : RawStmt) : Prop :=
  value S i sc ≤ value S (.stmt s) sc ∧ value T i sc ≤ value T (.stmt s) sc ∧
    value (headed free .payment) i sc ≤ value (headed free .payment) (.stmt s) sc

/-- The comparisons after adding self calls and error calls to the schemes and power roots to loops. -/
def Comparisons (S T : ElabScope → Scheme) (i : Call) (sc : ElabScope) (s : RawStmt) : Prop :=
  entryValue rootsV2 S i sc ≤ entryValue rootsV2 S (.stmt s) sc ∧
    entryValue rootsV2 T i sc ≤ entryValue rootsV2 T (.stmt s) sc ∧
    loops i sc ≤ loops (.stmt s) sc

private theorem entry_le (quiet : NoAddedRoots i) (low : value S i sc ≤ value S (.stmt s) sc) :
    entryValue rootsV2 S i sc ≤ entryValue rootsV2 S (.stmt s) sc := by
  have same (j : Call) : valueAt rootsV2 S j sc = valueV2 S j sc := by cases j <;> rfl
  rw [entryValue_eq quiet.error, same i, valueV2_eq i sc quiet.self]
  calc
    value S i sc ≤ value S (.stmt s) sc := low
    _ ≤ valueV2 S (.stmt s) sc := SelfCallHeads.value_le _ _
    _ ≤ entryValue rootsV2 S (.stmt s) sc := by rw [← same]; exact valueAt_le _ _

/-- With no extra root in the child, the old bounds carry to the three extended components. -/
theorem transfer (quiet : NoAddedRoots i) (low : PlainComparisons S T i sc s) : Comparisons S T i sc s :=
  ⟨entry_le quiet low.1, entry_le quiet low.2.1, by
    rw [(loops_transfer i sc).2 quiet.power]
    exact Nat.le_trans low.2.2 (loops_transfer (.stmt s) sc).1⟩

section Pushed
open StatementPushPopReserve (Asks Keeps asks_le)
variable [FreshNames] {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))] {p : Call → ElabScope → α}
  {b a r x x' : RawExpr} {Γ : ECtx} {g : String} {as : List RawExpr}

/-- The three charge comparisons on the exact request of `PushValueBounds.pushed`. -/
theorem push_value (leading : Keeps C R S sc) (payment : Keeps C R T sc)
    (loopPayment : Keeps C R (headed free .payment) sc)
    (prep : Prepared C sc Γ (pushOn b a) (pushOn r x)) (received : Received R x r g as x')
    (st memo result next nextMemo)
    (run : knotWith (ElabV3.weightedRank C p) C (getterCall g as) sc st memo =
      .ok ((result, next), nextMemo)) (storage : StorageArray result.1)
    (request : Requests C R x' i) : Comparisons S T i sc (pushOn b a) := by
  let Returned (f : String) (args : List RawExpr) : Prop :=
    ∃ st memo result next nextMemo,
      knotWith (ElabV3.weightedRank C p) C (getterCall f args) sc st memo =
        .ok ((result, next), nextMemo) ∧ StorageArray result.1
  have returned : Returned g as := ⟨st, memo, result, next, nextMemo, run, storage⟩
  have asks : Asks C R sc Returned "push" r [x] i := .pushed rfl rfl received returned request
  have plain : PlainComparisons S T i sc (pushOn b a) :=
    ⟨asks_le leading (.inl rfl) prep asks, asks_le payment (.inl rfl) prep asks,
      asks_le loopPayment (.inl rfl) prep asks⟩
  exact transfer (requests_no_roots request) plain

/-- The same charge comparisons with the source receiver guard of `StatementAnyRank.Runs.pushed`. -/
theorem runs_pushed (leading : Keeps C R S sc) (payment : Keeps C R T sc)
    (loopPayment : Keeps C R (headed free .payment) sc) (_nonCall : ∀ f args, b ≠ .call f args)
    (prep : Prepared C sc Γ (pushOn b a) (pushOn r x)) (received : Received R x r g as x')
    (st memo result next nextMemo)
    (run : knotWith (ElabV3.weightedRank C p) C (getterCall g as) sc st memo =
      .ok ((result, next), nextMemo)) (storage : StorageArray result.1)
    (request : Requests C R x' i) : Comparisons S T i sc (pushOn b a) :=
  push_value leading payment loopPayment prep received st memo result next nextMemo run storage request
end Pushed

section LateCopy

/-- A direct copy costs no more than its parent in the old scheme. -/
private theorem copy_plain (light : Light (S sc)) (U : RawTy) (y x : String) :
    value S (.stmt (.declMemory U y (some (.name x)))) sc ≤ value S (.stmt s) sc :=
  Nat.le_trans (DispatchReserve.capture_le light (args := [])
    ⟨.name x, U, y, .inr ⟨x, rfl⟩, .inr (.inl rfl)⟩) (Nat.zero_le _)

/-- A direct copy lies below its original parent in each weak charge comparison. -/
theorem late_copy (leading : Light (S sc)) (payment : Light (T sc)) (U : RawTy) (y x : String) :
    Comparisons S T (.stmt (.declMemory U y (some (.name x)))) sc s :=
  transfer (copy_no_roots U y x) ⟨copy_plain leading U y x, copy_plain payment U y x,
    copy_plain (scheme_light _ _ .payment) U y x⟩

/-- The direct late-copy fields for storage initialization, slice-base initialization,
receiver push, single push and multiple push. -/
theorem own_late_copy [FreshNames] (leading : Light (S sc)) (payment : Light (T sc))
    {f : OwnField} (selected : f = .storageLateCopy ∨ f = .sliceLateCopy ∨ f = .receiverLate ∨
      f = .pushValueLateCopy ∨ f = .pushManyLateCopy) (edge : OwnEdge (C := C) (R := R) f i sc s sc) :
    Comparisons S T i sc s := by
  rcases selected with rfl | rfl | rfl | rfl | rfl <;> cases edge <;> exact late_copy leading payment _ _ _

/-- The direct late-copy edge of empty push and pop at the original parent and reader. -/
theorem empty_late_copy [FreshNames] (leading : Light (S sc)) (payment : Light (T sc))
    {m : String} (edge : EmptyEdge (C := C) (R := R) s m .lateCopy i sc s sc) :
    Comparisons S T i sc s := by
  cases edge
  exact late_copy leading payment _ _ _
end LateCopy

end Solidity.ElabKnotLaws.RankClosed.WriteGeneratedCharges
