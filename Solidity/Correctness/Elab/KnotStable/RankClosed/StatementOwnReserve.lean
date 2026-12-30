import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnNested

/-!
# Non-loop statement requests at the reserved components

At the seven sites of `StatementOwnNested.Sites` a statement requests what its prepared expressions
hoist, a holder of a hoisted value, or a generated revert. `leading_sites` and `payment_sites` show
that `DispatchReserve.value` at `DispatchReserve.leading` and at `DispatchReserve.payment` does not rise
there: the request at its own scope costs at most the statement at the scope of the statement.

* `holder_roots`, `revert_roots` and `requests_roots`: no holder, no revert that the arms write and no
  statement that hoisting requests makes a call by a call statement. So `value` charges them no head,
  and reads them as the unreserved components do, at the charges that hold the reserve
  (`value_rootless`). A head that the source statement pays only raises the bound.
* The passes keep the charges by `DispatchReserve.reserved_passes`: with `PassCodings.prepared_peak`, on
  the count along a path, and with `PassPaymentCharges.prepared_peak`.
* `leading_reserved` and `payment_reserved` are the same bounds for a reserve at any names outside
  `TryPushCodings.Written` and any charge of heads that does not read `ElabScope.top`,
  `DispatchReserve.raised` at `Callable` included.

Two hypotheses are named and not discharged for the final `R`, which `et3r-rank-open-discharge`
chooses: `LeadingKeeps` and `PaymentKeeps`, that a hoisted value costs no more than its source.

These are bounds (`≤`). Both components are equal at the empty literal reason
(`emptyReason_ties`), so there a last component has to drop; that is not shown here, and neither is
`Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementOwnReserve
open Semantics ElabV2 ElabAgree StmtDecreases HoistCallTailDecreases DispatchReserve
open ElabV3 (exprPotential)
open ElabLoopMeasure (stmtCount)
open LoopCodings (peak peak_le)
open LoopPayment (hoistWeights)
open OutputCodings (count)
open SlicePayment (sliced)
open StatementCodings (expr_le)
open StatementLexLift (stays_nat_iff)
open StatementOwnNested (Sites)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : RawStmt → Prop} {K : String → Prop}
  {A : ElabScope → Scheme} {sc : ElabScope}

/-! ## The calls that the requested statements make -/

/-- **A holder makes no call by a call statement.** -/
theorem holder_roots (T x : String) (v : RawExpr) : (holder T x v).flatMapDeep roots = [] := by
  rw [RawStmt.flatMapDeep_eq]; rfl

/-- **Nor do the reverts** that the message and the reason arm write. -/
theorem revert_roots (m : String) (e : RawExpr) :
    (RawStmt.revertMsg m).flatMapDeep roots = [] ∧ (RawStmt.revertReason e).flatMapDeep roots = [] := by
  constructor <;> rw [RawStmt.flatMapDeep_eq] <;> rfl

/-- The request is a hoist, or a statement in which no call statement makes a call. -/
def Rootless (i : Call) : Prop := (∃ e, i = .hoist e) ∨ ∃ s, i = .stmt s ∧ s.flatMapDeep roots = []

/-- **Nor does any statement that hoisting an expression requests.** -/
theorem requests_roots {e : RawExpr} {i : Call} (h : Requests C R e i) : Rootless i := by
  induction h with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g =>
    refine .inr ⟨_, rfl, ?_⟩
    cases g with
    | power _ _ _ _ _ hs | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;>
        simp [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks]
    | assign | opAssign => rw [RawStmt.flatMapDeep_eq]; rfl

/-- Without such a call a statement costs its expressions and its source loops. -/
theorem value_rootless {s : RawStmt} (h : s.flatMapDeep roots = []) :
    value A (.stmt s) sc = peak (exprPotential (A sc).w) s + (A sc).unit * stmtCount s := by
  simp only [value, Scheme.weight, h, LoopCodings.most, Nat.max_zero]

/-! ## The seven sites, for any scheme -/

/-- **The sites at a scheme** that reads nothing of `top`, if names are free, the passes do not raise
the largest charge, and neither hoisting nor its requests cost more than the expression. -/
private theorem sites [FreshNames] (top : ∀ sc : ElabScope, A {sc with top := false} = A sc)
    (atom : ∀ sc, (A sc).w.atom = 0)
    (passes : ∀ sc Γ s s', Prepared C sc Γ s s' →
      peak (exprPotential (A sc).w) s' ≤ peak (exprPotential (A sc).w) s)
    (listed : ∀ sc e, ∀ r ∈ requests C e, value A (.hoist r) sc ≤ value A (.hoist e) sc)
    (requested : ∀ sc e i, Requests C R e i → value A i sc ≤ value A (.hoist e) sc)
    (keep : ∀ sc e v, R e v → value A (.hoist v) sc ≤ value A (.hoist e) sc) :
    Sites C R S fun i sc s parent => value A i sc ≤ value A (.stmt s) parent := by
  have own {sc Γ s s'} (prep : Prepared C sc Γ s s') {e} (he : e ∈ s'.exprs) :
      value A (.hoist e) sc ≤ value A (.stmt s) sc :=
    Nat.le_trans (Nat.le_trans (expr_le he) (passes sc Γ s s' prep))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))
  have holds (T x v sc) : value A (.stmt (holder T x v)) sc = value A (.hoist v) sc := by
    rw [value_rootless (holder_roots T x v)]
    show max _ 0 + _ * 0 = _
    simp only [Nat.max_zero, Nat.mul_zero, Nat.add_zero]; rfl
  have reverts (e sc) : value A (.stmt (.revertReason e)) {sc with top := false} =
      value A (.hoist e) sc := by
    rw [value_rootless (revert_roots "" e).2, top]
    show max _ 0 + _ * 0 = _
    simp only [Nat.max_zero, Nat.mul_zero, Nat.add_zero]; rfl
  exact
    { own := fun s s' Γ sc _ prep e he _ r hr => Nat.le_trans (listed sc e r hr) (own prep he)
      hoistOwn := fun s s' Γ sc _ _ prep e he i req =>
        Nat.le_trans (requested sc e i req) (own prep he)
      message := fun c m sc => by
        rw [value_rootless (revert_roots m (.num 0)).1]; exact Nat.zero_le _
      reason := fun c c' m m' Γ sc prep _ =>
        Nat.le_trans (Nat.le_of_eq (reverts m' sc)) (own prep (by simp [RawStmt.exprs]))
      data := fun w form m m' v x Γ sc _ prep out =>
        Nat.le_trans (Nat.le_of_eq (holds _ x v sc)) (Nat.le_trans (keep sc m' v out)
          (own prep (by rcases form with rfl | rfl <;> simp [RawStmt.exprs])))
      held := fun c c' m m' v x Γ sc _ prep out =>
        Nat.le_trans (Nat.le_of_eq (holds _ x v sc)) (Nat.le_trans (keep sc m' v out)
          (own prep (by simp [RawStmt.exprs])))
      read := fun c m x sc _ => by
        rw [reverts]; exact Nat.le_trans (Nat.le_of_eq (atom sc)) (Nat.zero_le _) }

/-! ## The leading count -/

/-- **A hoisted value counts no more than its source**, with a reserve of one at `K`. Assumed where
it is used, not proved for the final `R`. -/
abbrev LeadingKeeps (K : String → Prop) (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ sc e v, R e v → count (charge K 1 (LeadingCount.lead sc)) v ≤
    count (charge K 1 (LeadingCount.lead sc)) e

/-- **The leading count with a reserve at `K`**, names that no pass writes, does not rise at the
seven sites, at any charge of heads that does not read `top`. -/
theorem leading_reserved [FreshNames] (out : ∀ f, TryPushCodings.Written f → ¬ K f)
    {h : ElabScope → String → Nat} (top : ∀ sc, h {sc with top := false} = h sc)
    (keep : LeadingKeeps K R) :
    let A := fun sc => scheme (charge K 1 (LeadingCount.lead sc)) (h sc) .leading
    Sites C R S fun i sc s parent => value A i sc ≤ value A (.stmt s) parent := by
  have meets (sc : ElabScope) := (reserved_passes (K := K) out sc).2
  refine sites (fun sc => by rw [top]; rfl) (fun _ => rfl)
    (fun sc _ _ _ prep => PassCodings.prepared_peak (meets sc) prep)
    (fun sc e r hr => PassCodings.requests_le (meets sc) e r hr) (fun sc e i req => ?_) keep
  refine Nat.le_trans (Nat.le_of_eq ?_) (TryPushCodings.requests_le (meets sc) (keep sc) req)
  rcases requests_roots req with ⟨_, rfl⟩ | ⟨_, rfl, none⟩
  · rfl
  · rw [value_rootless none]; exact (congrArg _ (Nat.zero_mul _)).trans (Nat.add_zero _)

/-- **`DispatchReserve.leading` does not rise at the seven sites.** -/
theorem leading_sites [FreshNames] (keep : LeadingKeeps (· = callValueName) R) :
    Sites C R S fun i sc s parent => value leading i sc ≤ value leading (.stmt s) parent :=
  leading_reserved (fun f w eq => callable_written f w (.inl eq)) (fun _ => rfl) keep

/-! ## The payment -/

/-- **A hoisted value pays no more than its source**, with a reserve of three at `K`. Assumed where
it is used, not proved for the final `R`. -/
abbrev PaymentKeeps (K : String → Prop) (R : RawExpr → RawExpr → Prop) : Prop :=
  LoopPaymentCharges.OutputsKeep (charge K 3 (sliced hoistWeights.call)) R

/-- **The payment with a reserve at `K`**, names that no pass writes, does not rise at the seven
sites, at any charge of heads that does not read `top`. -/
theorem payment_reserved [FreshNames] (out : ∀ f, TryPushCodings.Written f → ¬ K f)
    {h : ElabScope → String → Nat} (top : ∀ sc, h {sc with top := false} = h sc)
    (keep : PaymentKeeps K R) :
    let A := fun sc => scheme (charge K 3 (sliced hoistWeights.call)) (h sc) .payment
    Sites C R S fun i sc s parent => value A i sc ≤ value A (.stmt s) parent := by
  have free (sc : ElabScope) := (reserved_passes (K := K) out sc).1
  have literal : charge K 3 (sliced hoistWeights.call) bytesLitName = 0 :=
    (if_neg (out _ (.fixed (by decide)))).trans (by decide)
  refine sites (fun sc => by rw [top]) (fun _ => rfl)
    (fun sc _ _ _ prep => PassPaymentCharges.prepared_peak (free sc) prep)
    (fun sc e r hr => PassPaymentCharges.requests_cost e r hr) (fun sc e i req => ?_)
    (fun _ => keep)
  refine Nat.le_trans (Nat.le_of_eq ?_) (stays_nat_iff.mp
    (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc) literal keep req))
  rcases requests_roots req with ⟨_, rfl⟩ | ⟨_, rfl, none⟩
  · rfl
  · rw [value_rootless none]; exact congrArg _ (Nat.one_mul _)

/-- **`DispatchReserve.payment` does not rise at the seven sites.** -/
theorem payment_sites [FreshNames] (keep : PaymentKeeps (· = callValueName) R) :
    Sites C R S fun i sc s parent => value payment i sc ≤ value payment (.stmt s) parent :=
  payment_reserved (fun f w eq => callable_written f w (.inl eq)) (fun _ => rfl) keep

/-- The two bounds at the raised form, with the reserve at `Callable`. -/
example [FreshNames] (count : LeadingKeeps Callable R) (pay : PaymentKeeps Callable R) :
    let A := raised Callable 1 LeadingCount.lead .leading
    let B := raised Callable 3 (fun _ => sliced hoistWeights.call) .payment
    Sites C R S (fun i sc s parent => value A i sc ≤ value A (.stmt s) parent) ∧
      Sites C R S (fun i sc s parent => value B i sc ≤ value B (.stmt s) parent) :=
  ⟨leading_reserved callable_written (fun _ => rfl) count,
    payment_reserved callable_written (fun _ => rfl) pay⟩

/-- The outputs of every measured knot are in a relation that meets `LeadingKeeps`. -/
example [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract)
    (out : ∀ f, TryPushCodings.Written f → ¬ K f) :
    ∃ R, LeadingKeeps K R ∧ HoistBuiltinDecreases.OutputsWithin R (knotWith μ C) := by
  refine ⟨_, fun sc _ _ h => h.1 sc, SliceCodings.outputsWithin_count μ C
    (w := fun sc => charge K 1 (LeadingCount.lead sc)) fun sc f silent => ?_⟩
  refine (if_neg (out f ?_)).trans (LeadingCount.lead_silent sc f silent)
  rcases silent with h | rfl | h
  · exact .primitive (.inr (.inl h))
  · exact .fixed (by decide)
  · exact .primitive (.inl h)

/-! ## The tie -/

/-- **Both reserved components are equal at the empty literal reason**, whose site `reason` thus
leaves the whole drop to a last component. -/
theorem emptyReason_ties (sc : ElabScope) :
    let t := Call.stmt (.revertReason (.bytesLit []))
    let s := Call.stmt (.requireReason (.bool true) (.bytesLit []))
    value leading t {sc with top := false} = value leading s sc ∧
      value payment t {sc with top := false} = value payment s sc := by
  have none : (RawStmt.requireReason (.bool true) (.bytesLit [])).flatMapDeep roots = [] := by
    rw [RawStmt.flatMapDeep_eq]; rfl
  dsimp only
  constructor <;> rw [value_rootless (revert_roots "" _).2, value_rootless none]
  all_goals
    refine congrArg (· + _) ?_
    exact (Nat.zero_max _).symm

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnReserve.leading_reserved' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_reserved
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnReserve.leading_sites' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_sites
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnReserve.payment_reserved' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_reserved
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnReserve.payment_sites' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_sites
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnReserve.emptyReason_ties' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emptyReason_ties

end Solidity.ElabKnotLaws.RankClosed.StatementOwnReserve
