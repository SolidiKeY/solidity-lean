import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEnumNames
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementSend
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSendReserve

/-!
# Outcome assignments of an all-gas send

`final_targets` certifies the production continuation after the receiver and amount hoists. Each
direct outcome write and each branch write in this certificate has a guarded target. The two
`StatementClosed.Own` inputs are broader. `own_iff` gives exactly what they still ask for from
`EntryStatementSend.Arm`, at the statement reader and at the reader with `top := false`.

`prepared_write_le` bounds a prepared write by the source target's charge, and `entry_write_le`
instantiates this at both entry charges. `EntryStatementSend.send_value` charges a declaration only
for its receiver and amount.
`odd_components` gives a prepared non-name declaration whose write raises the leading count
from 0 to 1 and the payment from 0 to 3 in either reader. `odd_front_iff` therefore asks
for a strict front drop, independent of the inserted and last components. `odd_depth_fails` rules
out the raw-slice depth front on that witness, at any charges. `Transfer` is the exact residual at
the repaired entry rank with a front. The final core supplies its instance.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SendWriteTargets
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases
open DispatchReserve (Part value)
open EntryStatementSend (Arm Meets priced)
open StatementAnyRank (Holds OwnEdge)
open StatementClosed (Lower)
open StatementSendReserve (Target odd part price)

variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {T : Option RawTy} {x r a x' r' a' : RawExpr} {sc sc' : ElabScope}
  {Γ : ECtx}

/-- Site shapes in the final arm. The statement reader serves success and panic writes.
The branch reader serves the error and catch-all writes. -/
inductive FinalSite (T : Option RawTy) (x v : RawExpr) (sc : ElabScope) : DecodeSite → Prop
  | receive {d st memo} : Target T x →
      sc.funs.find? (·.1 == "receive") = some ("receive", d) →
      (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
      FinalSite T x v sc ⟨.callRet "receive" [v] none 256 true false false true, receiveReader d sc, st, memo⟩
  | write {b st memo} : Target T x →
      FinalSite T x v sc ⟨.stmt (.assign x (.bool b)), sc, st, memo⟩
  | nested {st memo} : Target T x →
      FinalSite T x v sc ⟨.stmt (.assign x (.bool false)), {sc with top := false}, st, memo⟩

/-- The final production arm has a trace containing only the guarded sites.
`send_route` passes the prepared target unchanged to this arm after the operand hoists. -/
theorem final_targets [FreshNames] {k : DecodeKnot C} (T : Option RawTy)
    (x e v : RawExpr) (sc st memo) :
    Below C k (FinalSite T x v sc)
      (fun K => (callBodyRec C K).elabStmt1 (.send T x e v true)) sc st memo := by
  by_cases target : Target T x
  · exact gas_final T x e v sc st memo
      ⟨fun _ found plain _ _ => .receive target found plain, fun _ _ _ => .write target,
        fun _ _ => .nested target⟩
  · cases T with
    | none => exact (target (.inl rfl)).elim
    | some U => exact StatementSendReserve.refused U (fun n eq => target (.inr ⟨n, eq⟩)) e v sc st memo

/-! ## The two inputs of `Own` -/

variable [FreshNames]

/-- The direct writes still needed for a prepared target outside the production guard. -/
def WriteResidual (C : Contract) (P : Call → ElabScope → RawStmt → ElabScope → Prop) : Prop :=
  ∀ T x r a sc Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
    ¬ Target T x' → ∀ b, P (.stmt (.assign x' (.bool b))) sc (.send T x r a true) sc

/-- The branch write still needed for a prepared target outside the production guard. -/
def NestedResidual (C : Contract) (P : Call → ElabScope → RawStmt → ElabScope → Prop) : Prop :=
  ∀ T x r a sc Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
    ¬ Target T x' → P (.stmt (.assign x' (.bool false))) {sc with top := false} (.send T x r a true) sc

/-- At any rank, once the guarded arm is supplied, these are precisely the two residual inputs
of `Own`, using its `OwnEdge` presentation. -/
theorem own_iff {α : Type} [WellFoundedRelation α] {m : Call → ElabScope → α}
    (guarded : ∀ T x r a sc, Arm C R T x r a sc (fun i sc' => Lower m i sc' (.send T x r a true) sc)) :
    (Holds (OwnEdge C R .sendWrite) m ∧ Holds (OwnEdge C R .sendNested) m) ↔
      (WriteResidual C (Lower m) ∧ NestedResidual C (Lower m)) := by
  constructor
  · rintro ⟨write, nested⟩
    exact ⟨fun _ _ _ _ _ _ _ _ _ prep _ _ => write _ _ _ _ (.sendWrite prep),
      fun _ _ _ _ _ _ _ _ _ prep _ => nested _ _ _ _ (.sendNested prep)⟩
  · rintro ⟨write, nested⟩
    constructor
    · intro i sc' s sc edge
      cases edge with
      | sendWrite prep =>
        exact (Classical.em (Target _ _)).elim
          (fun yes => (guarded _ _ _ _ _).write _ _ _ _ prep yes _)
          (fun no => write _ _ _ _ _ _ _ _ _ prep no _)
    · intro i sc' s sc edge
      cases edge with
      | sendNested prep =>
        exact (Classical.em (Target _ _)).elim
          (fun yes => (guarded _ _ _ _ _).nested _ _ _ _ prep yes)
          (fun no => nested _ _ _ _ _ _ _ _ _ prep no)

/-! ## Charges at the two readers -/

variable {c : ElabScope → String → Nat} {p : Part}

omit [FreshNames] in
private theorem passes (h : Meets c) (sc : ElabScope) (p : Part) :
    StatementSendReserve.Passes (c sc) p := by
  cases p with
  | leading => exact TryPushCodings.count_conditions (h.free sc)
  | payment => exact ⟨⟨fun f written _ => h.free sc f written⟩, h.free sc bytesLitName (.fixed (by decide))⟩

private theorem write_le (ok : StatementSendReserve.Passes (c sc) p) (same : c sc' = c sc)
    (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true)) (b : Bool) :
    value (priced c p) (.stmt (.assign x' (.bool b))) sc' ≤ price (c sc) p x := by
  change part c c p _ _ ≤ _
  rw [StatementSendReserve.write_eq, same]
  exact (StatementSendReserve.prepared_le ok prep).1

/-- At either writer, preparation bounds the write by the source target's charge. -/
theorem prepared_write_le (h : Meets c)
    (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true))
    (reader : sc' = sc ∨ sc' = {sc with top := false}) (b : Bool) :
    value (priced c p) (.stmt (.assign x' (.bool b))) sc' ≤ price (c sc) p x :=
  write_le (passes h sc p) (reader.elim (congrArg c) (fun eq => (congrArg c eq).trans (h.branch sc))) prep b

private noncomputable abbrev leadCharge (sc : ElabScope) :=
  DispatchReserve.charge (RaisedEntry.Raised sc) 1 (DecodeDeclaredSlice.leadV2 sc)

private noncomputable abbrev payCharge (sc : ElabScope) :=
  DispatchReserve.charge (RaisedEntry.Raised sc) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call)

/-- Both entry components bound the write by the corresponding charge of the source target. -/
theorem entry_write_le
    (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true))
    (reader : sc' = sc ∨ sc' = {sc with top := false}) (b : Bool) :
    value EntryRank.leading (.stmt (.assign x' (.bool b))) sc' ≤ exprPotential (EntryRank.leading sc).w x ∧
    value RaisedEntry.payment (.stmt (.assign x' (.bool b))) sc' ≤ exprPotential (RaisedEntry.payment sc).w x := by
  have same (u : ElabScope → String → Nat) (branch : u {sc with top := false} = u sc) : u sc' = u sc :=
    reader.elim (congrArg u) (fun eq => (congrArg u eq).trans branch)
  exact ⟨write_le (c := leadCharge) (p := .leading) (EntryRank.conditions sc) (same leadCharge rfl) prep b,
    write_le (c := payCharge) (p := .payment)
      ⟨(RaisedEntry.final_conditions sc).1, (EntryRank.written_free sc (.fixed (by decide))).2⟩
      (same payCharge rfl) prep b⟩

/-! ## The residual at the entry rank -/

section Front
variable {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α} {mid q : Call → ElabScope → Nat}

/-- The repaired entry rank with a front before leading and an insertion before payment. -/
noncomputable abbrev rank (d : Call → ElabScope → α) (mid q : Call → ElabScope → Nat) :=
  TailLexLift.pair d (EntryEnumNames.repaired EntryRank.leading mid RaisedEntry.payment q)

/-- Strict drop of the first differing entry component. The comparison keeps each request's reader. -/
def Components (d : Call → ElabScope → α) (mid q : Call → ElabScope → Nat)
    (i : Call) (sc' : ElabScope) (s : RawStmt) (sc : ElabScope) : Prop :=
  WellFoundedRelation.rel (d i sc') (d (.stmt s) sc) ∨
    d i sc' = d (.stmt s) sc ∧
      (value EntryRank.leading i sc' < value EntryRank.leading (.stmt s) sc ∨
        value EntryRank.leading i sc' = value EntryRank.leading (.stmt s) sc ∧
          (mid i sc' < mid (.stmt s) sc ∨
            mid i sc' = mid (.stmt s) sc ∧
              (value RaisedEntry.payment i sc' < value RaisedEntry.payment (.stmt s) sc ∨
                value RaisedEntry.payment i sc' = value RaisedEntry.payment (.stmt s) sc ∧
                  q i sc' < q (.stmt s) sc)))

omit [FreshNames] in
theorem components_iff {i : Call} {s : RawStmt} :
    Lower (rank d mid q) i sc' s sc ↔ Components d mid q i sc' s sc := by
  change Prod.Lex (WellFoundedRelation.rel (α := α))
    (WellFoundedRelation.rel (α := ((Nat × Nat) × Nat) × Nat)) _ _ ↔ _
  rw [Prod.lex_def, Components]
  apply or_congr Iff.rfl (and_congr Iff.rfl ?_)
  change Prod.Lex (Prod.Lex (Prod.Lex (· < ·) (· < ·)) (· < ·)) (· < ·) _ _ ↔ _
  simp only [Prod.lex_def, Prod.mk.injEq]
  omega

/-- The named transfer conditions to be supplied by the final core, for the direct and branch writes. -/
structure Transfer (C : Contract) (d : Call → ElabScope → α) (mid q : Call → ElabScope → Nat) : Prop where
  write : WriteResidual C (Components d mid q)
  nested : NestedResidual C (Components d mid q)

/-- These conditions are necessary and sufficient for the two unguarded inputs, given the guarded arm. -/
theorem transfer_iff (guarded : ∀ T x r a sc, Arm C R T x r a sc
    (fun i sc' => Lower (rank d mid q) i sc' (.send T x r a true) sc)) :
    (Holds (OwnEdge C R .sendWrite) (rank d mid q) ∧
      Holds (OwnEdge C R .sendNested) (rank d mid q)) ↔ Transfer C d mid q := by
  rw [own_iff guarded]
  constructor
  · rintro ⟨write, nested⟩
    exact ⟨fun _ _ _ _ _ _ _ _ _ prep no b => components_iff.mp (write _ _ _ _ _ _ _ _ _ prep no b),
      fun _ _ _ _ _ _ _ _ _ prep no => components_iff.mp (nested _ _ _ _ _ _ _ _ _ prep no)⟩
  · intro h
    exact ⟨fun _ _ _ _ _ _ _ _ _ prep no b => components_iff.mpr (h.write _ _ _ _ _ _ _ _ _ prep no b),
      fun _ _ _ _ _ _ _ _ _ prep no => components_iff.mpr (h.nested _ _ _ _ _ _ _ _ _ prep no)⟩

/-- The prepared counterexample of `StatementSendReserve.odd_rises`, at the actual entry charges.
The send pays zero in both components, while either reader charges the write the respective reserve. -/
theorem odd_components (C : Contract) (sc sc' : ElabScope) (U : RawTy) (b : Bool) :
    Prepared C sc Γ (odd U) (odd U) ∧ ¬ Target (some U) (.call callValueName []) ∧
      value EntryRank.leading (.stmt (odd U)) sc = 0 ∧
      value RaisedEntry.payment (.stmt (odd U)) sc = 0 ∧
      value EntryRank.leading (.stmt (.assign (.call callValueName []) (.bool b))) sc' = 1 ∧
      value RaisedEntry.payment (.stmt (.assign (.call callValueName []) (.bool b))) sc' = 3 := by
  have ⟨prep, no, _, _⟩ := StatementSendReserve.odd_rises C sc sc' Γ U b
  refine ⟨prep, no, ?_, ?_, ?_, ?_⟩
  · change value (priced leadCharge .leading) (.stmt (odd U)) sc = 0
    rw [odd, EntryStatementSend.send_value] <;> rfl
  · change value (priced payCharge .payment) (.stmt (odd U)) sc = 0
    rw [odd, EntryStatementSend.send_value] <;> rfl
  · change value (priced leadCharge .leading) _ sc' = 1
    rw [EntryStatementSend.write_value]
    exact (EntryRank.callValue_reserve sc').1
  · change value (priced payCharge .payment) _ sc' = 3
    rw [EntryStatementSend.write_value]
    exact (EntryRank.callValue_reserve sc').2

/-- On the prepared witness of `odd_components`, a front drop is necessary as well as sufficient.
This applies to the direct writes with `sc' = sc` and the false branch write with `sc' = {sc with top := false}`. -/
theorem odd_front_iff (C : Contract) (sc sc' : ElabScope) (U : RawTy) (b : Bool) :
    Lower (rank d mid q) (.stmt (.assign (.call callValueName []) (.bool b))) sc' (odd U) sc ↔
      WellFoundedRelation.rel (d (.stmt (.assign (.call callValueName []) (.bool b))) sc') (d (.stmt (odd U)) sc) := by
  obtain ⟨_, _, l, _, lw, _⟩ := odd_components (Γ := []) C sc sc' U b
  simp only [components_iff, Components, l, lw, Nat.not_lt_zero, Nat.one_ne_zero,
    false_and, or_false, and_false]

/-- The raw-slice depth front cannot repair this write: its source costs zero at any charges.
This obstruction applies to both original writer scopes. -/
theorem odd_depth_fails (C : Contract) (U : RawTy) (b : Bool) (c h : ElabScope → String → Nat) :
    ¬ Lower (rank (EntryRawPrelude.depth c h) mid q)
      (.stmt (.assign (.call callValueName []) (.bool b))) sc' (odd U) sc := by
  intro low
  have front := (odd_front_iff C sc sc' U b).mp low
  change part c h .leading (.stmt (.assign (.call callValueName []) (.bool b))) sc' <
    part c h .leading (.stmt (odd U)) sc at front
  rw [StatementSendReserve.write_eq, odd, StatementSendReserve.send_value] at front
  exact Nat.not_lt_zero _ front

/-- Without a front component, the write fails at the entry rank at either reader. -/
theorem odd_rank_fails (C : Contract) (sc sc' : ElabScope) (U : RawTy) (b : Bool) :
    ¬ Lower (EntryRank.rank q) (.stmt (.assign (.call callValueName []) (.bool b))) sc' (odd U) sc := by
  intro low
  have front : Lower (rank (fun _ _ => (0 : Nat)) (fun _ _ => 0) q)
      (.stmt (.assign (.call callValueName []) (.bool b))) sc' (odd U) sc :=
    Prod.Lex.right _ (EntryEnumNames.insert low (.inr (Nat.le_refl _)))
  exact Nat.lt_irrefl 0 ((odd_front_iff C sc sc' U b).mp front)

/-- The witness refutes the direct input whenever the front fails to drop there. -/
theorem write_obstruction (U : RawTy) (b : Bool)
    (front : ¬ WellFoundedRelation.rel (d (.stmt (.assign (.call callValueName []) (.bool b))) sc)
      (d (.stmt (odd U)) sc)) : ¬ WriteResidual C (Lower (rank d mid q)) := by
  have ⟨prep, no, _⟩ := odd_components (Γ := []) C sc sc U b
  intro h
  exact front ((odd_front_iff C sc sc U b).mp (h _ _ _ _ _ _ _ _ _ prep no b))

/-- The same witness at the branch reader refutes the nested input whenever its own front fails. -/
theorem nested_obstruction (U : RawTy)
    (front : ¬ WellFoundedRelation.rel
      (d (.stmt (.assign (.call callValueName []) (.bool false))) {sc with top := false})
      (d (.stmt (odd U)) sc)) : ¬ NestedResidual C (Lower (rank d mid q)) := by
  have ⟨prep, no, _⟩ := odd_components (Γ := []) C sc {sc with top := false} U false
  intro h
  exact front ((odd_front_iff C sc {sc with top := false} U false).mp (h _ _ _ _ _ _ _ _ _ prep no))

end Front
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SendWriteTargets.final_targets' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final_targets
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SendWriteTargets.own_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SendWriteTargets.prepared_write_le' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_write_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SendWriteTargets.entry_write_le' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_write_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SendWriteTargets.components_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms components_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SendWriteTargets.transfer_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SendWriteTargets.odd_components' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms odd_components
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SendWriteTargets.odd_front_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms odd_front_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SendWriteTargets.odd_depth_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms odd_depth_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SendWriteTargets.odd_rank_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms odd_rank_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SendWriteTargets.write_obstruction' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms write_obstruction
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SendWriteTargets.nested_obstruction' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_obstruction

end Solidity.ElabKnotLaws.RankClosed.SendWriteTargets
