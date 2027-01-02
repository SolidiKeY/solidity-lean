import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryWritesCharge
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopPrepareReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopLowerReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.PassPaymentCharges

/-!
# Unchecked push power payment at source loops

`powerRoots_prepared` and `prepared_stays` cover preparation of `while`, `for`
and `do … while`. `loop_drops` compares the original source loop with each
statement emitted by lowering its prepared form, at the scope read by
`StmtBoundsV2.loop`. The lowering comparison takes membership preservation
for the added roots. It covers initializers, updates and loop bodies at any
depth, including repeated occurrences of a root.
-/

namespace Solidity.ElabKnotLaws.RankClosed.EntryPowerSourceLoops
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases ElabLoopMeasure
open LoopCodings (most peak most_le lowers_peak)
open DispatchReserve (roots scheme)
open EntryStatementValue (valueAt)
open EntryStatementWrites (headed)
open EntryWritesCharge (powerRoots paidRoots free loops)

private theorem powerRoots_source {s : RawStmt} (source : sourceLoop s = true) :
    powerRoots s = [] := by
  cases s <;> first | rfl | cases source

/-- Constructor conditions of `RaisedStatementLoops.LoopRoots` at
`e2559ac6fbb7`, stated here before that module is imported by the final rank. -/
theorem powerRoots_loop_conditions :
    (∀ s, sourceLoop s = true → powerRoots s = []) ∧
    (∀ a c b, powerRoots (.loop a c b) = []) ∧
    (∀ b, powerRoots (.block b) = []) ∧
    (∀ b, powerRoots (.unchecked b) = []) ∧
    (∀ o b, powerRoots (.checked o b) = []) ∧
    (∀ c t e, powerRoots (.ite c t e) = []) ∧
    powerRoots .brk = [] ∧ powerRoots (.ret none) = [] ∧
    (∀ x b, powerRoots (.declBool x b) = []) ∧
    (∀ x b, powerRoots (.setBool x b) = []) ∧
    (∀ r g as rets ok err code pnc other ok' err' pnc' other',
      powerRoots (.tryCall r g as rets ok' err' code pnc' other') ⊆
        powerRoots (.tryCall r g as rets ok err code pnc other)) :=
  ⟨fun _ => powerRoots_source, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => List.Subset.refl _⟩

private theorem mem_paidRoots (s : RawStmt) (r : RawExpr) :
    r ∈ s.flatMapDeep paidRoots ↔ r ∈ s.flatMapDeep roots ∨ r ∈ s.flatMapDeep powerRoots := by
  generalize hs : CalleeKernel.stmtWeight s = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    have child b (hb : b ∈ s.blocks) t (ht : t ∈ b) :=
      ih _ (by have := (mem_le ht).2.2; have := (block_le hb).2.2; omega) t rfl
    rw [RawStmt.flatMapDeep_eq, RawStmt.flatMapDeep_eq roots, RawStmt.flatMapDeep_eq powerRoots]
    simp only [paidRoots, List.mem_append, List.mem_flatMap]
    grind

variable [FreshNames] {C : Contract} {Γ : ECtx} {sc : ElabScope}
  {s s' : RawStmt} {ss : List RawStmt}

/-- The preparing passes leave every added power root of a source loop in place. -/
theorem powerRoots_prepared (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    s'.flatMapDeep powerRoots = s.flatMapDeep powerRoots := by
  have source' := StatementLoopLowerReserve.prepared_loop source prep
  obtain ⟨_, _, named, fns, bytes⟩ := prep
  rw [RawStmt.flatMapDeep_eq powerRoots s', RawStmt.flatMapDeep_eq powerRoots s,
    powerRoots_source source', powerRoots_source source, RawStmt.bytesStmt_blocks C Γ _ _ bytes,
    RawStmt.mapExprsM_blocks _ _ _ fns, RawStmt.mapExprsM_blocks _ _ _ named]

/-- Preparing a source loop does not raise its power and source-loop payment. -/
theorem prepared_stays (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    loops (.stmt s') sc ≤ loops (.stmt s) sc := by
  let S := headed free .payment sc
  have peaks : peak (exprPotential S.w) s' ≤ peak (exprPotential S.w) s :=
    PassPaymentCharges.passes_keep (u := fun _ => 0) ⟨fun _ _ _ => rfl⟩ sc s s' prep
  have roots_le : most S.root (s'.flatMapDeep paidRoots) ≤ most S.root (s.flatMapDeep paidRoots) :=
    most_le.mpr fun r hr => (most_le.mp (Nat.le_refl _)) r (by
      rw [mem_paidRoots] at hr ⊢
      rwa [StatementLoopPrepareReserve.roots_prepared source prep, powerRoots_prepared source prep] at hr)
  change max (peak (exprPotential S.w) s') (most S.root (s'.flatMapDeep paidRoots)) + S.unit * stmtCount s' ≤
    max (peak (exprPotential S.w) s) (most S.root (s.flatMapDeep paidRoots)) + S.unit * stmtCount s
  rw [StatementLoopPrepareReserve.count_prepared prep]
  omega

/-- Lowering leaves at least one source-loop unit of payment to spare for each
emitted statement when its added roots belong to the source loop. The membership premise is the conclusion
of `RaisedStatementLoops.lowers_roots` at `powerRoots`. -/
theorem lowers_drop (source : sourceLoop s = true) (low : Lowers sc s ss)
    (powerRoots_kept : ∀ t ∈ ss, ∀ r ∈ t.flatMapDeep powerRoots, r ∈ s.flatMapDeep powerRoots) :
    ∀ t ∈ ss, loops (.stmt t) sc < loops (.stmt s) sc := by
  intro t ht
  let S := headed free .payment sc
  have peaks : peak (exprPotential S.w) t ≤ peak (exprPotential S.w) s :=
    lowers_peak (StatementLoopLowerReserve.scheme_terms (fun _ => 0) (fun _ => 0) .payment) low t ht
  have roots_le : most S.root (t.flatMapDeep paidRoots) ≤ most S.root (s.flatMapDeep paidRoots) :=
    most_le.mpr fun r hr => (most_le.mp (Nat.le_refl _)) r <| (mem_paidRoots s r).mpr <|
      ((mem_paidRoots t r).mp hr).imp (StatementLoopLowerReserve.lowers_roots low t ht r)
        (powerRoots_kept t ht r)
  obtain ⟨_, _, _, _, run⟩ := low
  have count := lowerLoops_single_count none s sc _ _ _ _ ss run
  have root : rootCount s = 1 := by cases s <;> first | rfl | cases source
  have member := (mem_le ht).1
  change max (peak (exprPotential S.w) t) (most S.root (t.flatMapDeep paidRoots)) + S.unit * stmtCount t <
    max (peak (exprPotential S.w) s) (most S.root (s.flatMapDeep paidRoots)) + S.unit * stmtCount s
  simp only [show S.unit = 1 from rfl, Nat.one_mul]
  omega

/-- Strict payment descent at the request of `StmtBoundsV2.loop`, from the
original loop at the same scope as the emitted statement. -/
theorem loop_drops (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s')
    (low : Lowers sc s' ss)
    (powerRoots_kept : ∀ t ∈ ss, ∀ r ∈ t.flatMapDeep powerRoots, r ∈ s'.flatMapDeep powerRoots) :
    ∀ t ∈ ss, loops (.stmt t) sc < loops (.stmt s) sc := fun t ht =>
  Nat.lt_of_lt_of_le
    (lowers_drop (StatementLoopLowerReserve.prepared_loop source prep) low powerRoots_kept t ht)
    (prepared_stays source prep)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerSourceLoops.powerRoots_loop_conditions'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms powerRoots_loop_conditions
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerSourceLoops.powerRoots_prepared'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms powerRoots_prepared
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerSourceLoops.prepared_stays'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerSourceLoops.lowers_drop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowers_drop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerSourceLoops.loop_drops'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_drops

end Solidity.ElabKnotLaws.RankClosed.EntryPowerSourceLoops
