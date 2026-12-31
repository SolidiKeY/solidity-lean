import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.PassCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnCharges

/-!
# Non-loop statement requests at the nested rank

`pathBounds` uses the scoped path count of H14364. `paymentBounds` uses the sitewise
bounds at `LoopPaymentV2.paymentV2`. `decreases` transfers these bounds to the reserved
leading and payment components at each site. A strict last-component comparison
is required when both reserved components tie (`emptyReason_iff` for the empty
literal reason). `emptyReason_fails` exhibits the failure at the unreserved
components and the landed potential. `reservedEmptyReason_fails` and
`reservedTieDrops_fail` give the failure at `DispatchReserve.leading`,
`DispatchReserve.payment`, and `FreshCallValue.refined C`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementOwnNested

open Semantics ElabV2 ElabAgree StmtDecreases HoistCallTailDecreases RankPotential
open LoopCodings (peak)
open StatementLexLift (pair rel_iff stays_nat_iff)
open LoopPaymentV2 (paymentV2)
open TryPushCodings (asked)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : RawStmt → Prop}
variable {leading payment q : Call → ElabScope → Nat}

/-- The approved scoped path count before dispatch reserves. -/
abbrev pathCharge (i : Call) (sc : ElabScope) : Nat :=
  asked (OutputCodings.count (PassCodings.codingIn sc)) i

/-- The non-loop sites in the statement and hoist bounds, with their original premises. -/
structure Sites [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (S : RawStmt → Prop)
    (Below : Call → ElabScope → RawStmt → ElabScope → Prop) : Prop where
  own : ∀ s s' Γ sc, ownHoisted s = true → Prepared C sc Γ s s' →
    ∀ e ∈ s'.exprs, quiet e = true → ∀ r ∈ requests C e, Below (.hoist r) sc s sc
  hoistOwn : ∀ s s' Γ sc, S s → hoistOnly sc s = true → Prepared C sc Γ s s' →
    ∀ e ∈ s'.exprs, ∀ i, Requests C R e i → Below i sc s sc
  message : ∀ c m sc, Below (.stmt (.revertMsg m)) {sc with top := false} (.requireMsg c m) sc
  reason : ∀ c c' m m' Γ sc, Prepared C sc Γ (.requireReason c m) (.requireReason c' m') →
    m'.bytesLit?.isSome = true →
    Below (.stmt (.revertReason m')) {sc with top := false} (.requireReason c m) sc
  data : ∀ w, w = RawStmt.revertReason ∨ w = RawStmt.revertRaw → ∀ m m' v x Γ sc, S (w m) →
    Prepared C sc Γ (w m) (w m') → R m' v → Below (.stmt (holder "bytes" x v)) sc (w m) sc
  held : ∀ c c' m m' v x Γ sc, S (.requireReason c m) →
    Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → R m' v →
    Below (.stmt (holder "string" x v)) sc (.requireReason c m) sc
  read : ∀ c m x sc, S (.requireReason c m) →
    Below (.stmt (.revertReason (.name x))) {sc with top := false} (.requireReason c m) sc

/-- Each named site transfers its path comparison to the reserved scoped charge. -/
abbrev Transfers [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (S : RawStmt → Prop)
    (leading : Call → ElabScope → Nat) : Prop :=
  Sites C R S fun i sc s parent => pathCharge i sc ≤ pathCharge (.stmt s) parent →
    leading i sc ≤ leading (.stmt s) parent

/-- On a reserved leading tie, each site transfers its landed payment bound to the reserved payment. -/
abbrev PaymentTransfers [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)
    (S : RawStmt → Prop) (leading payment : Call → ElabScope → Nat) : Prop :=
  Sites C R S fun i sc s parent => leading i sc = leading (.stmt s) parent →
    paymentV2 i sc ≤ paymentV2 (.stmt s) parent → payment i sc ≤ payment (.stmt s) parent

/-- On a tie in both reserved components, the last component must strictly decrease. -/
abbrev TieDrops [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (S : RawStmt → Prop)
    (leading payment q : Call → ElabScope → Nat) : Prop :=
  Sites C R S fun i sc s parent => leading i sc = leading (.stmt s) parent →
    payment i sc = payment (.stmt s) parent → q i sc < q (.stmt s) parent

private theorem pathReads :
    StatementCodings.Reads pathCharge (fun sc => OutputCodings.count (PassCodings.codingIn sc)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem holder_peak (g : RawExpr → Nat) (T x : String) (v : RawExpr) :
    peak g (holder T x v) = g v := by
  show max (g v) 0 = g v
  simp only [Nat.max_zero]

section Sites
variable [FreshNames]

private theorem preparedExpr {sc : ElabScope} {Γ : ECtx} {s s' : RawStmt} {e : RawExpr}
    (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) :
    OutputCodings.count (PassCodings.codingIn sc) e ≤ pathCharge (.stmt s) sc :=
  Nat.le_trans (StatementCodings.expr_le he)
    (PassCodings.prepared_peak (PassCodings.codingIn_conditions sc) prep)

/-- Preprocessing and admitted hoist outputs preserve the path comparisons at the seven sites. -/
theorem pathBounds
    (keep : ∀ sc e v, R e v → OutputCodings.count (PassCodings.codingIn sc) v ≤
      OutputCodings.count (PassCodings.codingIn sc) e) :
    Sites C R S (fun i sc s parent => pathCharge i sc ≤ pathCharge (.stmt s) parent) where
  own _ _ _ sc _ prep e he _ r hr :=
    PassCodings.own_le (PassCodings.codingIn_conditions sc) prep e he r hr
  hoistOwn _ _ _ sc _ _ prep e he _ req :=
    Nat.le_trans (TryPushCodings.requests_le (PassCodings.codingIn_conditions sc) (keep sc) req)
      (preparedExpr prep he)
  message c m sc := stays_nat_iff.mp (StatementCodings.message pathReads c m sc)
  reason c c' m m' Γ sc prep lit := stays_nat_iff.mp <|
    StatementCodings.reason pathReads c c' m m' Γ sc
      (fun _ run => LoopCodings.most_le.mpr fun _ he => preparedExpr run he)
      prep lit
  data _ form _ m' v x _ sc _ prep out := by
    change peak _ (holder "bytes" x v) ≤ _
    rw [holder_peak]
    exact Nat.le_trans (keep sc m' v out)
      (preparedExpr prep (by rcases form with rfl | rfl <;> simp [RawStmt.exprs]))
  held _ _ _ m' v x _ sc _ prep out := by
    change peak _ (holder "string" x v) ≤ _
    rw [holder_peak]
    exact Nat.le_trans (keep sc m' v out) (preparedExpr prep (by simp [RawStmt.exprs]))
  read _ _ _ _ _ := Nat.zero_le _

/-- The landed payment is nonincreasing at each site when admitted hoist outputs keep it. -/
theorem paymentBounds (keep : LoopPaymentV2.OutputsKeep R) :
    Sites C R S (fun i sc s parent => paymentV2 i sc ≤ paymentV2 (.stmt s) parent) :=
  have passes (sc : ElabScope) (Γ : ECtx) (s : RawStmt) :
      StatementCodings.PassesKeep C (SlicePayment.cost LoopPaymentV2.charges) sc Γ s :=
    StatementOwnCharges.passes_of_peak fun _ prep => PassPaymentCharges.sliced_peak prep
  have fields := StatementOwnCharges.fieldStays (C := C) passes
  have holders := StatementOwnCharges.holderStays (C := C) (S := S) keep passes
  { own := fun _ _ _ _ _ prep e he _ r hr =>
      stays_nat_iff.mp (PassPaymentCharges.sliced_own prep e he r hr)
    hoistOwn := fun _ _ _ _ _ _ prep _ he _ req =>
      stays_nat_iff.mp (LoopPaymentV2.own_stays keep
        (PassPaymentCharges.sliced_peak prep) he req)
    message := fun c m sc => stays_nat_iff.mp (fields.message c m sc)
    reason := fun c c' m m' Γ sc prep lit => stays_nat_iff.mp (fields.reason c c' m m' Γ sc prep lit)
    data := fun w form m m' v x Γ sc chosen prep out =>
      stays_nat_iff.mp (holders.data w form m m' v x Γ sc chosen prep out)
    held := fun c c' m m' v x Γ sc chosen prep out =>
      stays_nat_iff.mp (holders.held c c' m m' v x Γ sc chosen prep out)
    read := fun c m x sc chosen => stays_nat_iff.mp (holders.read c m x sc chosen) }

/-- The nested rank comparison at a statement request. -/
abbrev Descends (leading payment q : Call → ElabScope → Nat)
    (i : Call) (sc : ElabScope) (s : RawStmt) (parent : ElabScope) : Prop :=
  WellFoundedRelation.rel (pair (pair leading payment) q i sc)
    (pair (pair leading payment) q (.stmt s) parent)

omit [FreshNames] in
private theorem lift {i : Call} {sc parent : ElabScope} {s : RawStmt}
    (first : leading i sc ≤ leading (.stmt s) parent)
    (second : leading i sc = leading (.stmt s) parent → payment i sc ≤ payment (.stmt s) parent)
    (tie : leading i sc = leading (.stmt s) parent →
      payment i sc = payment (.stmt s) parent → q i sc < q (.stmt s) parent) :
    Descends leading payment q i sc s parent := by
  apply rel_iff.mpr
  rcases Nat.lt_or_eq_of_le first with first | first
  · exact .first (rel_iff.mpr (.first first))
  rcases Nat.lt_or_eq_of_le (second first) with second | second
  · exact .first (rel_iff.mpr (.inr ⟨first, second⟩))
  · exact .inr ⟨Prod.ext first second, tie first second⟩

/-- Non-loop statement requests descend at `pair (pair leading payment) q`
using the sitewise transfers and the strict comparison at a tie. -/
theorem decreases
    (keepPath : ∀ sc e v, R e v → OutputCodings.count (PassCodings.codingIn sc) v ≤
      OutputCodings.count (PassCodings.codingIn sc) e)
    (keepPayment : LoopPaymentV2.OutputsKeep R)
    (transfer : Transfers C R S leading) (transferPayment : PaymentTransfers C R S leading payment)
    (tie : TieDrops C R S leading payment q) : Sites C R S (Descends leading payment q) := by
  have path := pathBounds (C := C) (S := S) keepPath
  have pay := paymentBounds (C := C) (S := S) keepPayment
  exact
    { own := fun s s' Γ sc one prep e he quiet r hr =>
        lift (transfer.own s s' Γ sc one prep e he quiet r hr (path.own s s' Γ sc one prep e he quiet r hr))
          (fun eq => transferPayment.own s s' Γ sc one prep e he quiet r hr eq
            (pay.own s s' Γ sc one prep e he quiet r hr))
          (tie.own s s' Γ sc one prep e he quiet r hr)
      hoistOwn := fun s s' Γ sc chosen one prep e he i req =>
        lift (transfer.hoistOwn s s' Γ sc chosen one prep e he i req
          (path.hoistOwn s s' Γ sc chosen one prep e he i req))
          (fun eq => transferPayment.hoistOwn s s' Γ sc chosen one prep e he i req eq
            (pay.hoistOwn s s' Γ sc chosen one prep e he i req))
          (tie.hoistOwn s s' Γ sc chosen one prep e he i req)
      message := fun c m sc => lift (transfer.message c m sc (path.message c m sc))
        (fun eq => transferPayment.message c m sc eq (pay.message c m sc)) (tie.message c m sc)
      reason := fun c c' m m' Γ sc prep lit =>
        lift (transfer.reason c c' m m' Γ sc prep lit (path.reason c c' m m' Γ sc prep lit))
          (fun eq => transferPayment.reason c c' m m' Γ sc prep lit eq (pay.reason c c' m m' Γ sc prep lit))
          (tie.reason c c' m m' Γ sc prep lit)
      data := fun w form m m' v x Γ sc chosen prep out =>
        lift (transfer.data w form m m' v x Γ sc chosen prep out
          (path.data w form m m' v x Γ sc chosen prep out))
          (fun eq => transferPayment.data w form m m' v x Γ sc chosen prep out eq
            (pay.data w form m m' v x Γ sc chosen prep out))
          (tie.data w form m m' v x Γ sc chosen prep out)
      held := fun c c' m m' v x Γ sc chosen prep out =>
        lift (transfer.held c c' m m' v x Γ sc chosen prep out (path.held c c' m m' v x Γ sc chosen prep out))
          (fun eq => transferPayment.held c c' m m' v x Γ sc chosen prep out eq
            (pay.held c c' m m' v x Γ sc chosen prep out))
          (tie.held c c' m m' v x Γ sc chosen prep out)
      read := fun c m x sc chosen => lift (transfer.read c m x sc chosen (path.read c m x sc chosen))
        (fun eq => transferPayment.read c m x sc chosen eq (pay.read c m x sc chosen))
        (tie.read c m x sc chosen) }

end Sites

/-- On the empty literal reason, ties in both reserved components leave exactly the strict
comparison of the last component. -/
theorem emptyReason_iff (sc : ElabScope)
    (tie : leading (.stmt (.revertReason (.bytesLit []))) {sc with top := false} =
      leading (.stmt (.requireReason (.bool true) (.bytesLit []))) sc)
    (pay : payment (.stmt (.revertReason (.bytesLit []))) {sc with top := false} =
      payment (.stmt (.requireReason (.bool true) (.bytesLit []))) sc) :
    Descends leading payment q (.stmt (.revertReason (.bytesLit []))) {sc with top := false}
        (.requireReason (.bool true) (.bytesLit [])) sc ↔
      q (.stmt (.revertReason (.bytesLit []))) {sc with top := false} <
        q (.stmt (.requireReason (.bool true) (.bytesLit []))) sc := by
  unfold Descends
  rw [rel_iff]
  unfold StatementLexLift.Falls
  rw [rel_iff]
  have irrefl : ∀ n : Nat, ¬ WellFoundedRelation.rel n n := Nat.lt_irrefl
  simp [StatementLexLift.Falls, pair, tie, pay, irrefl]

/-- The empty literal satisfies preparation and the literal guard. At the unreserved scoped path
count, `paymentV2` and the landed potential, the revert request fails to descend. -/
theorem emptyReason_fails [FreshNames] (C : Contract) (Γ : ECtx) (sc : ElabScope) :
    let s := RawStmt.requireReason (.bool true) (.bytesLit [])
    let t := RawStmt.revertReason (.bytesLit [])
    Prepared C sc Γ s s ∧ (RawExpr.bytesLit []).bytesLit?.isSome = true ∧
      ¬ Descends pathCharge paymentV2 (potential C) (.stmt t) {sc with top := false} s sc := by
  obtain ⟨prep, lit, fail⟩ := StatementOwnCharges.reason_fails (α := Nat) C LoopPaymentV2.charges Γ sc
  exact ⟨prep, lit, fail pathCharge (by change ¬ (0 : Nat) < 0; exact Nat.lt_irrefl _)⟩

/-- The corresponding regression at the landed coding count. -/
example (C : Contract) [FreshNames] (sc : ElabScope) :
    ¬ Descends (fun i sc => asked (OutputCodings.codings sc) i) paymentV2 (potential C)
      (.stmt (.revertReason (.bytesLit []))) {sc with top := false}
      (.requireReason (.bool true) (.bytesLit [])) sc :=
  StatementOwnCharges.reason_fails_codings C LoopPaymentV2.charges sc

private theorem reserved_empty_reason_eq (u : ElabScope → String → Nat) (r : Nat)
    (part : DispatchReserve.Part) (sc : ElabScope) (same : u {sc with top := false} = u sc) :
    DispatchReserve.value (DispatchReserve.held r u part) (.stmt (.revertReason (.bytesLit [])))
      {sc with top := false} =
      DispatchReserve.value (DispatchReserve.held r u part)
        (.stmt (.requireReason (.bool true) (.bytesLit []))) sc := by
  have held_same : DispatchReserve.held r u part {sc with top := false} =
      DispatchReserve.held r u part sc := by simp only [DispatchReserve.held, same]
  have no_atom : (DispatchReserve.held r u part sc).w.atom = 0 :=
    (DispatchReserve.scheme_light ..).atom
  simp only [DispatchReserve.value, held_same, DispatchReserve.Scheme.weight,
    RawStmt.flatMapDeep_eq, DispatchReserve.roots, RawStmt.blocks, List.flatMap_nil,
    List.nil_append, ElabLoopMeasure.stmtCount, LoopCodings.peak, RawStmt.exprs,
    LoopCodings.most, ElabV3.exprPotential, no_atom]
  omega

private theorem reserved_empty_reason_iff (C : Contract) (sc : ElabScope) :
    Descends (DispatchReserve.value DispatchReserve.leading)
      (DispatchReserve.value DispatchReserve.payment) (FreshCallValue.refined C)
      (.stmt (.revertReason (.bytesLit []))) {sc with top := false}
      (.requireReason (.bool true) (.bytesLit [])) sc ↔
    FreshCallValue.refined C (.stmt (.revertReason (.bytesLit []))) {sc with top := false} <
      FreshCallValue.refined C (.stmt (.requireReason (.bool true) (.bytesLit []))) sc :=
  emptyReason_iff sc
    (reserved_empty_reason_eq _ _ _ _ rfl) (reserved_empty_reason_eq _ _ _ _ rfl)

/-- At the dispatch reserves, the prepared empty reason ties twice and `refined C` does not drop. -/
theorem reservedEmptyReason_fails [FreshNames] (C : Contract) (Γ : ECtx) (sc : ElabScope) :
    let s := RawStmt.requireReason (.bool true) (.bytesLit [])
    let t := RawStmt.revertReason (.bytesLit [])
    Prepared C sc Γ s s ∧ (RawExpr.bytesLit []).bytesLit?.isSome = true ∧
      ¬ Descends (DispatchReserve.value DispatchReserve.leading)
        (DispatchReserve.value DispatchReserve.payment) (FreshCallValue.refined C)
        (.stmt t) {sc with top := false} s sc := by
  obtain ⟨prep, lit, bad⟩ := emptyReason_fails C Γ sc
  refine ⟨prep, lit, fun h => ?_⟩
  have low := (reserved_empty_reason_iff C sc).mp h
  have plain := (RefinedPotential.stmt_iff rfl).mp low
  have bare : potential C (.stmt (.revertReason (.bytesLit []))) {sc with top := false} <
      potential C (.stmt (.requireReason (.bool true) (.bytesLit []))) sc := by
    change potential C (.stmt (.revertReason (.bytesLit []))) {sc with top := false} <
      potential C (.stmt (.requireReason (.bool true) (.bytesLit []))) sc + 0 at plain
    simpa only [Nat.add_zero] using plain
  exact bad ((emptyReason_iff (leading := pathCharge) (payment := paymentV2)
    (q := potential C) sc rfl rfl).mpr bare)

/-- The empty literal satisfies the premises of the `reason` field and refutes this concrete
instantiation of `TieDrops`. -/
theorem reservedTieDrops_fail [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)
    (S : RawStmt → Prop) (Γ : ECtx) (sc : ElabScope) :
    ¬ TieDrops C R S (DispatchReserve.value DispatchReserve.leading)
      (DispatchReserve.value DispatchReserve.payment) (FreshCallValue.refined C) := by
  intro drops
  obtain ⟨prep, lit, bad⟩ := reservedEmptyReason_fails C Γ sc
  have low := drops.reason (.bool true) (.bool true) (.bytesLit []) (.bytesLit []) Γ sc prep lit
    (reserved_empty_reason_eq _ _ _ _ rfl) (reserved_empty_reason_eq _ _ _ _ rfl)
  exact bad ((reserved_empty_reason_iff C sc).mpr low)

end Solidity.ElabKnotLaws.RankClosed.StatementOwnNested
