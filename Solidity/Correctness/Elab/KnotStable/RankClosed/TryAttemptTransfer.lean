import Solidity.Correctness.Elab.KnotStable.RankClosed.CallTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTryPaid
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTryRoom
import Solidity.Correctness.Elab.KnotStable.RankClosed.RankInsert
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank

/-!
The guarded self-framed attempt of a `try`, measured at the statement's reader.
The declared root covers its head charge and can strictly exceed it. The call
level counts the head even though the simple raw arguments have zero tally.
`inserted_holds` uses the last comparison only on ties in every preceding
component. `bounds` supplies the unchanged six-field interface to the statement arm.
-/

namespace Solidity.ElabKnotLaws.RankClosed.TryAttemptTransfer
open Semantics ElabV2 ElabAgree DispatchReserve StatementLexLift
open ElabAgree.TryDecreases (SimpleRaw TryBoundsV2)
open TryPushPaymentCharges (TryRequest)
open StatementAnyRank (Holds NoRise OwnEdge)
open EntryStatementValue (entryValue)
open EntryTryPaid (declaredRoots)
open EntryTryRoom (TryBase roomed tally)
open FreshCallValue (refined)
open RankPotential (Within)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {e : RawExpr} {g : String} {args raw : List RawExpr} {targets : Bool}
  {rets : List (RawTy × String)} {ok err pnc other : List RawStmt} {code : Option String}
  {S : ElabScope → Scheme} {ρ : List RawExpr → Nat} {t : Call → ElabScope → Nat}
local notation "parent" => RawStmt.tryCall e g args rets ok err code pnc other
local notation "child" => Call.callRet g raw none 256 targets false false true

private theorem simple_tally {a : RawExpr} (h : SimpleRaw a) (M : Nat) :
    CallTrailing.tally C M a = 0 := by
  unfold SimpleRaw at h
  split at h <;> first | rfl | exact h.elim

private theorem simple_tallies (simple : ∀ a ∈ raw, SimpleRaw a) (M : Nat) :
    CallTrailing.tallies C M raw = 0 := by
  induction raw with
  | nil => rfl
  | cons a rest ih =>
    rw [CallTrailing.tallies, simple_tally (simple a (.head _)),
      ih (fun b hb => simple b (.tail _ hb)), Nat.max_self]

/-- At the attempt the level depends on the head and the original argument count. -/
theorem attempt_level (len : raw.length = args.length) (simple : ∀ a ∈ raw, SimpleRaw a) :
    CallTrailing.level C (CallTrailing.params sc) child = 2 * CallTrailing.count g args.length := by
  rw [CallTrailing.level, CallTrailing.tally, simple_tallies simple, len, Nat.add_zero]

/-- The head is covered if the receiver and arguments already carry its tally.
The full statement level can also cover it through a nested statement. -/
theorem level_le_of_operands (len : raw.length = args.length) (simple : ∀ a ∈ raw, SimpleRaw a)
    (head : CallTrailing.count g args.length ≤ CallTrailing.tallies C (CallTrailing.params sc) (e :: args)) :
    CallTrailing.level C (CallTrailing.params sc) child ≤
      CallTrailing.level C (CallTrailing.params sc) (.stmt parent) := by
  rw [attempt_level len simple]
  apply Nat.le_trans (Nat.mul_le_mul_left 2 head)
  simp only [CallTrailing.level, RawStmt.flatMapDeep_eq]
  change 2 * CallTrailing.tallies C (CallTrailing.params sc) (e :: args) ≤ max _ _
  exact Nat.le_max_left _ _

variable [FreshNames]

private theorem request (declared : sc.funs.any (·.1 == g) = true) (entry : fnExternalEntry C g = true)
    (len : raw.length = args.length) (simple : ∀ a ∈ raw, SimpleRaw a) :
    TryRequest C R e g args rets ok err code pnc other sc child sc :=
  .attempt targets declared entry len simple

/-- The repaired tally and the roomed base at this exact request. -/
theorem base_comparisons (M : RaisedStatementEffects.Meets C R S sc parent)
    (same : S {sc with top := false} = S sc)
    (base : TryBase C R ρ t e g args rets ok err code pnc other sc)
    (declared : sc.funs.any (·.1 == g) = true) (entry : fnExternalEntry C g = true)
    (len : raw.length = args.length) (simple : ∀ a ∈ raw, SimpleRaw a) :
    tally S child sc ≤ tally S (.stmt parent) sc ∧ roomed ρ t child sc < roomed ρ t (.stmt parent) sc :=
  ⟨EntryTryRoom.tally_try M same (request declared entry len simple),
    EntryTryRoom.roomed_lt base (request declared entry len simple)⟩

omit [FreshNames] in
/-- At either declared entry charge, the request costs its head. The statement
also pays for the original arguments in its declared root. -/
theorem declared_charge (light : Light (S sc)) (unary : (S sc).w.unary = 0)
    (declared : sc.funs.any (·.1 == g) = true) (entry : fnExternalEntry C g = true)
    (simple : ∀ a ∈ raw, SimpleRaw a) :
    let V := entryValue (declaredRoots sc.funs) S
    V child sc ≤ V (.stmt parent) sc ∧
      (0 < ElabV3.exprPotentials (S sc).w args → V child sc < V (.stmt parent) sc) := by
  have own : ∀ funs : List (Name × FunDecl), funs.any (·.1 == g) = true →
      .call g args ∈ declaredRoots funs parent := by
    intro funs h
    simp [declaredRoots, h]
  have paid := EntryTryPaid.self_paid (C := C) (S := S) (sc := sc) own declared entry
  have childCost := RaisedStatementEffects.attempt_value (g := g)
    (EntryTryPaid.value_reads (R := fun _ _ => True) (EntryTryPaid.declared_base sc.funs))
    light unary simple targets
  have rootCost := EntryTryPaid.root_le (S := S) (sc := sc) (own sc.funs declared)
  dsimp only
  rw [childCost]
  exact ⟨paid, fun positive => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right positive) rootCost⟩

/-- The nonincrease at the declared-root component, in the edge interface. -/
theorem declared_noRise (light : ∀ sc, Light (S sc)) (unary : ∀ sc, (S sc).w.unary = 0) :
    NoRise (OwnEdge C R .tryAttempt) (fun i sc => entryValue (declaredRoots sc.funs) S i sc) := by
  intro i sc' s sc edge
  cases edge with
  | tryAttempt declared entry len simple =>
    exact (declared_charge (light _) (unary _) declared entry simple).1

/-- The nonincrease at the due-based component used in `EntryTryRoom.final`. -/
theorem paid_noRise (light : ∀ sc, Light (S sc)) (unary : ∀ sc, (S sc).w.unary = 0) :
    NoRise (OwnEdge C R .tryAttempt) (EntryStatementTry.paid C S) := by
  intro i sc' s sc edge
  cases edge with
  | tryAttempt declared entry len simple =>
    obtain ⟨V, reads, eq⟩ := EntryStatementTry.paid_follows (C := C) R S sc'.funs
    rw [eq _ _ rfl, RaisedStatementEffects.attempt_value reads (light _) (unary _) simple _]
    exact EntryStatementTry.paid_self declared entry

omit [FreshNames] in
/-- The attempt's tally is zero. A positive parent tally is therefore an
earlier strict drop independently of the trailing level. -/
theorem attempt_tally_zero (light : Light (S sc)) (unary : (S sc).w.unary = 0)
    (simple : ∀ a ∈ raw, SimpleRaw a) : tally S child sc = 0 := by
  have zero := RaisedStatementEffects.attempt_value (g := g)
    (RaisedStatementEffects.value_reads (fun _ _ => True) (RaisedStatementEffects.freed S))
    (sc := sc) ⟨light.atom, light.binary⟩ unary simple targets
  simpa only [tally, value, RaisedStatementEffects.freed, Nat.zero_add] using zero

/-- The tally comparison at the attempt in the edge interface. -/
theorem tally_noRise (meets : ∀ sc e g args rets ok err code pnc other,
    RaisedStatementEffects.Meets C R S sc (.tryCall e g args rets ok err code pnc other))
    (same : ∀ sc : ElabScope, S {sc with top := false} = S sc) :
    NoRise (OwnEdge C R .tryAttempt) (tally S) := by
  intro i sc' s sc edge
  cases edge with
  | tryAttempt declared entry len simple =>
    exact EntryTryRoom.tally_try (meets _ _ _ _ _ _ _ _ _ _) (same _)
      (request declared entry len simple)

/-- The guarded attempt already descends at the roomed rank before the
trailing charge is added. -/
theorem repaired_holds
    (within : ∀ a b, R a b → Within C a b) :
    Holds (OwnEdge C R .tryAttempt) (EntryTryRoom.final C) := by
  intro i sc' s sc edge
  have leading := paid_noRise (C := C) (R := R) (S := EntryRank.leading)
    (fun sc => (EntryRank.light sc).1) (fun _ => rfl) i sc' s sc edge
  have payment := paid_noRise (C := C) (R := R) (S := RaisedEntry.payment)
    (fun sc => (EntryRank.light sc).2) (fun _ => rfl) i sc' s sc edge
  have count : tally EntryRank.leading i sc' ≤ tally EntryRank.leading (.stmt s) sc := by
    cases edge with
    | tryAttempt declared entry len simple =>
      rw [attempt_tally_zero (EntryRank.light _).1 rfl simple]
      exact Nat.zero_le _
  unfold EntryTryRoom.final
  apply RankInsert.pair_iff.mpr
  refine ⟨RankInsert.pair_stays_iff.mpr ⟨RankInsert.pair_stays_iff.mpr
    ⟨stays_nat_iff.mpr leading, fun _ => stays_nat_iff.mpr payment⟩,
      fun _ => stays_nat_iff.mpr count⟩, fun _ => ?_⟩
  cases edge with
  | tryAttempt declared entry len simple =>
    exact EntryTryRoom.roomed_lt (EntryTryRoom.refined_base within) (request declared entry len simple)

/-- The residual charge comparison, with the room included on each side.
Both level and refined cost are evaluated at the unchanged reader. -/
def TrailingComparison (C : Contract) (ρ : List RawExpr → Nat) (t : Call → ElabScope → Nat)
    (i : Call) (sc : ElabScope) (s : RawStmt) : Prop :=
  roomed ρ t i sc + CallTrailing.charge C t (CallTrailing.level C (CallTrailing.params sc) i)
      (refined C i sc) <
    roomed ρ t (.stmt s) sc + CallTrailing.charge C t
      (CallTrailing.level C (CallTrailing.params sc) (.stmt s)) (refined C (.stmt s) sc)

omit [FreshNames] in
theorem trailing_iff {i : Call} {s : RawStmt} :
    roomed ρ (CallTrailing.last C t) i sc < roomed ρ (CallTrailing.last C t) (.stmt s) sc ↔
      TrailingComparison C ρ t i sc s := by
  simp only [TrailingComparison, roomed, CallTrailing.last, Nat.add_right_comm]

omit [FreshNames] in
/-- A nonincrease of both inputs of the trailing charge preserves the roomed drop. -/
theorem trailing_of_bounded (base : CallTrailing.Follows C t)
    (room : roomed ρ t child sc < roomed ρ t (.stmt parent) sc)
    (cost : refined C child sc ≤ refined C (.stmt parent) sc)
    (head : 2 * CallTrailing.count g args.length ≤ CallTrailing.level C (CallTrailing.params sc) (.stmt parent))
    (len : raw.length = args.length) (simple : ∀ a ∈ raw, SimpleRaw a) :
    TrailingComparison C ρ t child sc parent := by
  have level : CallTrailing.level C (CallTrailing.params sc) child ≤
      CallTrailing.level C (CallTrailing.params sc) (.stmt parent) :=
    by rw [attempt_level len simple]; exact head
  exact Nat.add_lt_add_of_lt_of_le room (CallTrailing.charge_mono base level cost)

section Inserted
variable {δ ε : Type} [WellFoundedRelation δ] [WellFoundedRelation ε]
  {D : Call → ElabScope → δ} {E : Call → ElabScope → ε}

/-- The two inserted comparisons at this edge. The second is needed only
after the front component and the declared leading charge tie. -/
def Insertions (C : Contract) (R : RawExpr → RawExpr → Prop)
    (D : Call → ElabScope → δ) (E : Call → ElabScope → ε) (A : Call → ElabScope → Nat) : Prop :=
  ∀ i sc' s sc, OwnEdge C R .tryAttempt i sc' s sc →
    Stays D i sc' (D (.stmt s) sc) ∧ (D i sc' = D (.stmt s) sc →
      A i sc' = A (.stmt s) sc → Stays E i sc' (E (.stmt s) sc))

/-- The final charge comparison at the guarded attempt when all earlier
components, including the tally, tie. -/
def TrailingOnTies (C : Contract) (R : RawExpr → RawExpr → Prop)
    (D : Call → ElabScope → δ) (E : Call → ElabScope → ε)
    (A B : Call → ElabScope → Nat) (S : ElabScope → Scheme)
    (ρ : List RawExpr → Nat) (t : Call → ElabScope → Nat) : Prop :=
  ∀ i sc' s sc, OwnEdge C R .tryAttempt i sc' s sc →
    D i sc' = D (.stmt s) sc → A i sc' = A (.stmt s) sc →
    E i sc' = E (.stmt s) sc → B i sc' = B (.stmt s) sc →
    tally S i sc' = tally S (.stmt s) sc → TrailingComparison C ρ t i sc s

/-- The remaining comparisons are exactly the insertions and the trailing
inequality on ties. A strict drop in either earlier charge avoids the latter,
including at a rising call level. -/
theorem inserted_holds {A B : Call → ElabScope → Nat}
    (leading : NoRise (OwnEdge C R .tryAttempt) A)
    (payment : NoRise (OwnEdge C R .tryAttempt) B)
    (tallyLow : NoRise (OwnEdge C R .tryAttempt) (tally S)) :
    Holds (OwnEdge C R .tryAttempt)
      (RankInsert.inserted D A E B (StatementLexLift.pair (tally S) (roomed ρ (CallTrailing.last C t)))) ↔
      Insertions C R D E A ∧ TrailingOnTies C R D E A B S ρ t := by
  constructor
  · intro holds
    refine ⟨fun i sc' s sc edge => ?_, fun i sc' s sc edge d a m b k => ?_⟩
    · obtain ⟨front, rest⟩ := RankInsert.inserted_lex.mp (holds i sc' s sc edge)
      exact ⟨front, fun d a => ((rest d).2 a).1⟩
    · have low := RankInsert.inserted_lex.mp (holds i sc' s sc edge)
      have last := (((low.2 d).2 a).2 m).2 b
      cases edge
      exact trailing_iff.mp ((RankInsert.pair_iff.mp last).2 k)
  · rintro ⟨insertions, trailing⟩ i sc' s sc edge
    obtain ⟨front, middle⟩ := insertions i sc' s sc edge
    have lead := leading i sc' s sc edge
    have pay := payment i sc' s sc edge
    have tallyLe := tallyLow i sc' s sc edge
    have last := trailing i sc' s sc edge
    apply RankInsert.inserted_lex.mpr
    cases edge
    exact ⟨front, fun d => ⟨stays_nat_iff.mpr lead, fun a => ⟨middle d a, fun m =>
      ⟨stays_nat_iff.mpr pay, fun b => RankInsert.pair_iff.mpr
        ⟨stays_nat_iff.mpr tallyLe, fun k => trailing_iff.mpr (last d a m b k)⟩⟩⟩⟩⟩

/-- The unchanged `StatementClosed.Own.tryCall` field, from its six edges at
the chosen rank. -/
theorem bounds {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
    (attempt : Holds (OwnEdge C R .tryAttempt) p)
    (operand : Holds (OwnEdge C R .tryOperand) p)
    (check : Holds (OwnEdge C R .tryCheck) p)
    (own : Holds (OwnEdge C R .tryOwn) p)
    (clause : Holds (OwnEdge C R .tryClause) p)
    (binder : Holds (OwnEdge C R .tryBinder) p) :
    ∀ e g args rets ok err code pnc other sc,
      TryBoundsV2 C R p e g args rets ok err code pnc other sc
        (p (.stmt (.tryCall e g args rets ok err code pnc other)) sc) :=
  fun _ _ _ _ _ _ _ _ _ _ =>
    ⟨fun _ _ prep _ mem _ req => operand _ _ _ _ (.tryOperand prep mem req),
      fun declared entry _ _ len simple => attempt _ _ _ _ (.tryAttempt declared entry len simple),
      fun _ mem => check _ _ _ _ (.tryCheck mem),
      fun _ mem => own _ _ _ _ (.tryOwn mem),
      fun _ mem => clause _ _ _ _ (.tryClause mem),
      fun _ _ _ mem => binder _ _ _ _ (.tryBinder mem)⟩

end Inserted

section Witness

private def goDecl : Name × FunDecl := ("go", { params := [], body := [] })
private def goContract : Contract := { vars := [], funs := [goDecl] }
private def goReader : ElabScope := { funs := [goDecl] }
private def goTry : RawStmt := .tryCall (.env .selfAddress) "go" [] [] [] [] none [] []
private def goAttempt (targets : Bool) : Call := .callRet "go" [] none 256 targets false false true

omit [FreshNames] in
private theorem go_level (targets : Bool) :
    CallTrailing.level goContract (CallTrailing.params goReader) (goAttempt targets) = 2 := by
  rw [goAttempt, attempt_level (raw := []) (args := []) rfl nofun]
  simp [CallTrailing.count, RaisedEntry.unwritten (f := "go") rfl (by decide)]

omit [FreshNames] in
private theorem go_parent_level :
    CallTrailing.level goContract (CallTrailing.params goReader) (.stmt goTry) = 0 := by
  simp [goTry, CallTrailing.level, CallTrailing.top, RawStmt.flatMapDeep_eq,
    RawStmt.blocks, RawStmt.exprs, CallTrailing.tallies, CallTrailing.tally]

omit [FreshNames] in
private theorem go_declared_tie (targets : Bool) (light : Light (S goReader)) :
    entryValue (declaredRoots goReader.funs) S (goAttempt targets) goReader =
    entryValue (declaredRoots goReader.funs) S (.stmt goTry) goReader := by
  have declared : goReader.funs.any (·.1 == "go") = true := by decide
  simp [goAttempt, goTry, EntryStatementValue.valueAt, EntryStatementValue.withErrors,
    EntryStatementValue.errorRoots, declaredRoots, declared, RawStmt.flatMapDeep_eq, RawStmt.blocks,
    value, Scheme.root, ElabV3.exprPotential, ElabV3.exprPotentials, light.atom, LoopCodings.peak,
    LoopCodings.peaks, LoopCodings.most, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount]

omit [FreshNames] in
private theorem go_tally_tie (targets : Bool) (light : Light (S goReader)) :
    tally S (goAttempt targets) goReader = tally S (.stmt goTry) goReader := by
  simp [goAttempt, goTry, tally, value, Scheme.weight, ElabV3.exprPotential, ElabV3.exprPotentials,
    light.atom, LoopCodings.peak, LoopCodings.peaks, LoopCodings.most, roots,
    RawStmt.flatMapDeep_eq, RawStmt.blocks, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount]

/-- At the zero-argument external `go` declaration, the attempt raises the
level from zero to two while both declared charges and the tally tie. -/
theorem level_rise_on_ties (L P S : ElabScope → Scheme)
    (lightL : ∀ sc, Light (L sc)) (lightP : ∀ sc, Light (P sc)) (lightS : ∀ sc, Light (S sc))
    (targets : Bool) :
    ∃ C sc i s, OwnEdge C R .tryAttempt i sc s sc ∧
      entryValue (declaredRoots sc.funs) L i sc = entryValue (declaredRoots sc.funs) L (.stmt s) sc ∧
      entryValue (declaredRoots sc.funs) P i sc = entryValue (declaredRoots sc.funs) P (.stmt s) sc ∧
      tally S i sc = tally S (.stmt s) sc ∧
      CallTrailing.level C (CallTrailing.params sc) (.stmt s) <
        CallTrailing.level C (CallTrailing.params sc) i := by
  refine ⟨goContract, goReader, goAttempt targets, goTry,
    .tryAttempt (by decide) (by decide) rfl nofun,
    go_declared_tie targets (lightL _), go_declared_tie targets (lightP _),
    go_tally_tie targets (lightS _), ?_⟩
  rw [go_parent_level, go_level]
  decide

-- Reuse the private tower comparison from CallTrailing.
local elab "open_tower_high" : command =>
  Lean.Elab.Command.modifyScope fun s =>
    { s with openDecls := Lean.OpenDecl.explicit `tower_high (Lean.mkPrivateNameCore
        `Solidity.Correctness.Elab.KnotStable.RankClosed.CallTrailing
        `Solidity.ElabKnotLaws.RankClosed.CallTrailing.tower_high) :: s.openDecls }
open_tower_high

/-- At the same guarded request, the trailing comparison with the raw room
and refined base fails. The required inequality is
`4 + charge goContract (refined goContract) 2 4 < 836444`. -/
theorem trailing_fails_at_refined (targets : Bool) :
    ∃ C sc i s, OwnEdge C R .tryAttempt i sc s sc ∧
      ¬ TrailingComparison C (EntryTryRoom.raw C) (refined C) i sc s := by
  refine ⟨goContract, goReader, goAttempt targets, goTry,
    .tryAttempt (by decide) (by decide) rfl nofun, ?_⟩
  have childCost : refined goContract (goAttempt targets) goReader = 4 := rfl
  have childRoom : roomed (EntryTryRoom.raw goContract) (refined goContract)
      (goAttempt targets) goReader = 4 := childCost
  have parentRoom : roomed (EntryTryRoom.raw goContract) (refined goContract)
      (.stmt goTry) goReader = 836444 := by
    have rawRoom : EntryTryRoom.added (EntryTryRoom.raw goContract) (.stmt goTry) = 836436 := by
      simp only [EntryTryRoom.added, EntryStatementTry.deep, EntryStatementTry.makers, RawStmt.flatMapDeep_eq]
      rfl
    rw [roomed, rawRoom] <;> rfl
  simp only [TrailingComparison, go_level, go_parent_level, childCost, childRoom, parentRoom,
    CallTrailing.charge.eq_1, Nat.add_zero]
  have tower : 836444 ≤ refined goContract
      (.hoist (CallTrailing.tower (CallTrailing.grown goContract 1 4))) { funs := [] } := by
    rw [tower_high]
    decide
  have charge : 836444 ≤ CallTrailing.charge goContract (refined goContract) 2 4 := by
    rw [CallTrailing.charge.eq_2]
    exact Nat.le_trans tower (Nat.le_add_right _ _)
  exact Nat.not_lt.mpr (Nat.le_trans charge (Nat.le_add_left _ _))

end Witness

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryAttemptTransfer.repaired_holds' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms repaired_holds

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryAttemptTransfer.inserted_holds' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inserted_holds

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryAttemptTransfer.level_rise_on_ties' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms level_rise_on_ties

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryAttemptTransfer.trailing_fails_at_refined' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trailing_fails_at_refined

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryAttemptTransfer.bounds' depends on
axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds


end Solidity.ElabKnotLaws.RankClosed.TryAttemptTransfer
