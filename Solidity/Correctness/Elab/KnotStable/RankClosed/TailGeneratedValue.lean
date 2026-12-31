import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.SelfCallHeads
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementOwn

/-! # Self-call and custom-error charges at call-tail requests

`request_no_added_roots` covers the statements of nested conversion, argument and base
requests, as well as late copies, struct captures and writes, push captures, dispatch
captures and memory chains. `request_values_eq` and `lowers_iff` carry the comparisons at
the original parent and scope. -/
namespace Solidity.ElabKnotLaws.RankClosed.TailGeneratedValue
open Semantics ElabV2 ElabV3.StructLiterals CallArm ElabAgree
open ElabAgree.HoistCallTailDecreases
open DispatchReserve (Scheme value)
open SelfCallHeads (rootsV2 selfRoots valueV2 valueV2_eq)
open EntryStatementValue (entryValue entryValue_eq errorRoots)
open TailLexLift (TailRequest)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f : String} {args : List RawExpr} {i : Call}

private abbrev NoAddedRoots (s : RawStmt) : Prop :=
  s.flatMapDeep selfRoots = [] ∧ s.flatMapDeep errorRoots = []

private theorem requests_none {e : RawExpr} (h : Requests C R e i) :
    ∀ s, i = .stmt s → NoAddedRoots s := by
  rintro s rfl
  rcases RaisedStatementOwn.requests_shape h with ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩, emitted⟩
  exact ⟨RaisedStatementOwn.emitted_none (fun t plain => by cases t <;> first | rfl | cases plain) emitted,
    RaisedStatementOwn.emitted_none (fun t plain => by cases t <;> first | rfl | cases plain) emitted⟩

private theorem captured_none [FreshNames] {E : RawExpr → Prop} {s : RawStmt} (h : Capture E s) :
    NoAddedRoots s :=
  ⟨SelfCallHeads.dispatch_none.1 E s h, EntryStatementValue.dispatch_none.1 E s h⟩

private theorem writes_none {values : List RawExpr} {x : String} {s : RawStmt}
    (h : s ∈ writes C f values x) : NoAddedRoots s := by
  simp only [writes, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨⟨m, a⟩, _, rfl⟩ <;> simp [NoAddedRoots, RawStmt.flatMapDeep, selfRoots, errorRoots]

/-- Every statement requested by the call tail has neither kind of added root at any depth. -/
theorem request_no_added_roots [FreshNames] (h : TailRequest C R sc f args i) :
    ∀ s, i = .stmt s → s.flatMapDeep selfRoots = [] ∧ s.flatMapDeep errorRoots = [] := by
  cases h with
  | conversion _ _ h | argument _ _ _ h | base _ h => exact requests_none h
  | declaredResult | valueResult | redirect => intro _ eq; cases eq
  | lateCopy | push =>
    intro _ eq
    cases eq
    simp [RawStmt.flatMapDeep, selfRoots, errorRoots]
  | @structCapture _ _ m n y _ _ _ _ =>
    intro _ eq
    cases eq
    unfold ElabV3.StructLiterals.capture
    split <;> simp [RawStmt.flatMapDeep, selfRoots, errorRoots]
  | structWrite _ _ hs =>
    intro _ eq
    cases eq
    exact writes_none hs
  | @dispatchCapture _ _ _ _ T y e _ _ _ hs =>
    intro _ eq
    cases eq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact captured_none (E := fun a => a = e) ⟨e, T, y, rfl, .inl rfl⟩
    · exact captured_none (E := fun a => a = e) ⟨e, T, y, rfl, .inr (.inl rfl)⟩
    · exact captured_none (E := fun a => a = e) ⟨e, T, y, rfl, .inr (.inr rfl)⟩
    · exact ⟨SelfCallHeads.dispatch_none.2.1 T y,
        (EntryStatementValue.dispatch_none.2.1 T y none).2⟩
  | dispatchTree =>
    intro _ eq
    cases eq
    have fail : (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) =
        .revert ∨ (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) =
        panicRevert := by split <;> simp
    exact ⟨SelfCallHeads.dispatch_none.2.2.2.1 _ _ _ _ _ fail,
      (EntryStatementValue.dispatch_none.2.2.2.1 _ _ _ _ [] _ fail).1⟩

private theorem values_eq (S : ElabScope → Scheme) (i : Call) (sc : ElabScope)
    (none : ∀ s, i = .stmt s → NoAddedRoots s) :
    entryValue rootsV2 S i sc = value S i sc := by
  calc
    entryValue rootsV2 S i sc = valueV2 S i sc :=
      entryValue_eq fun s eq => (none s eq).2
    _ = value S i sc := valueV2_eq i sc fun s eq => (none s eq).1

/-- Adding both charges preserves the statement value at the request and its parent. -/
theorem request_values_eq [FreshNames] (S : ElabScope → Scheme) (h : TailRequest C R sc f args i) :
    entryValue rootsV2 S i sc = value S i sc ∧
    entryValue rootsV2 S (.hoist (.call f args)) sc = value S (.hoist (.call f args)) sc :=
  ⟨values_eq S i sc (request_no_added_roots h),
    values_eq S _ sc (fun _ eq => by cases eq)⟩

/-- The comparison at the same parent and reader is preserved when a rank uses the extended value. -/
theorem lowers_iff [FreshNames] {α : Type} [WellFoundedRelation α] (S : ElabScope → Scheme)
    (rank : Nat → Call → ElabScope → α) (h : TailRequest C R sc f args i) :
    Lowers (fun j reader => rank (entryValue rootsV2 S j reader) j reader) sc f args i ↔
      Lowers (fun j reader => rank (value S j reader) j reader) sc f args i := by
  rcases request_values_eq S h with ⟨child, parent⟩
  simp only [Lowers, child, parent]

end Solidity.ElabKnotLaws.RankClosed.TailGeneratedValue
