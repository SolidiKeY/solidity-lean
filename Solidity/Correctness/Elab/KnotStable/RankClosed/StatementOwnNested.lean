import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.PassCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnCharges

/-!
# Non-loop statement requests at the nested rank

`pathBounds` uses the scoped path count of H14364. `paymentBounds` uses the sitewise
bounds at `LoopPaymentV2.paymentV2`. `decreases` combines them using a named transfer
at each site and a strict last-component comparison when the first two components tie.
The empty literal reason is a tie in both unreserved components (`emptyReason_iff`);
`emptyReason_fails` exhibits the failure at the landed potential.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementOwnNested

open Semantics ElabV2 ElabAgree StmtDecreases HoistCallTailDecreases RankPotential
open LoopCodings (peak)
open StatementLexLift (pair rel_iff stays_nat_iff)
open LoopPaymentV2 (paymentV2)
open TryPushCodings (asked)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : RawStmt → Prop}
variable {leading q : Call → ElabScope → Nat}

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

/-- On a tie in both earlier components, the last component must strictly decrease. -/
abbrev TieDrops [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (S : RawStmt → Prop)
    (leading q : Call → ElabScope → Nat) : Prop :=
  Sites C R S fun i sc s parent => leading i sc = leading (.stmt s) parent →
    paymentV2 i sc = paymentV2 (.stmt s) parent → q i sc < q (.stmt s) parent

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
abbrev Descends (leading q : Call → ElabScope → Nat)
    (i : Call) (sc : ElabScope) (s : RawStmt) (parent : ElabScope) : Prop :=
  WellFoundedRelation.rel (pair (pair leading paymentV2) q i sc)
    (pair (pair leading paymentV2) q (.stmt s) parent)

omit [FreshNames] in
private theorem lift {i : Call} {sc parent : ElabScope} {s : RawStmt}
    (first : leading i sc ≤ leading (.stmt s) parent)
    (second : paymentV2 i sc ≤ paymentV2 (.stmt s) parent)
    (tie : leading i sc = leading (.stmt s) parent →
      paymentV2 i sc = paymentV2 (.stmt s) parent → q i sc < q (.stmt s) parent) :
    Descends leading q i sc s parent := by
  apply rel_iff.mpr
  rcases Nat.lt_or_eq_of_le first with first | first
  · exact .first (rel_iff.mpr (.first first))
  rcases Nat.lt_or_eq_of_le second with second | second
  · exact .first (LoopPaymentV2.middle_drops (.inr first) second)
  · exact .inr ⟨Prod.ext first second, tie first second⟩

/-- Non-loop statement requests descend at `pair (pair leading paymentV2) q`
using the transfer and, on ties, the strict comparison at the same site. -/
theorem decreases
    (keepPath : ∀ sc e v, R e v → OutputCodings.count (PassCodings.codingIn sc) v ≤
      OutputCodings.count (PassCodings.codingIn sc) e)
    (keepPayment : LoopPaymentV2.OutputsKeep R)
    (transfer : Transfers C R S leading) (tie : TieDrops C R S leading q) :
    Sites C R S (Descends leading q) := by
  have path := pathBounds (C := C) (S := S) keepPath
  have pay := paymentBounds (C := C) (S := S) keepPayment
  exact
    { own := fun s s' Γ sc one prep e he quiet r hr =>
        lift (transfer.own s s' Γ sc one prep e he quiet r hr (path.own s s' Γ sc one prep e he quiet r hr))
          (pay.own s s' Γ sc one prep e he quiet r hr) (tie.own s s' Γ sc one prep e he quiet r hr)
      hoistOwn := fun s s' Γ sc chosen one prep e he i req =>
        lift (transfer.hoistOwn s s' Γ sc chosen one prep e he i req
          (path.hoistOwn s s' Γ sc chosen one prep e he i req))
          (pay.hoistOwn s s' Γ sc chosen one prep e he i req) (tie.hoistOwn s s' Γ sc chosen one prep e he i req)
      message := fun c m sc => lift (transfer.message c m sc (path.message c m sc))
        (pay.message c m sc) (tie.message c m sc)
      reason := fun c c' m m' Γ sc prep lit =>
        lift (transfer.reason c c' m m' Γ sc prep lit (path.reason c c' m m' Γ sc prep lit))
          (pay.reason c c' m m' Γ sc prep lit) (tie.reason c c' m m' Γ sc prep lit)
      data := fun w form m m' v x Γ sc chosen prep out =>
        lift (transfer.data w form m m' v x Γ sc chosen prep out
          (path.data w form m m' v x Γ sc chosen prep out))
          (pay.data w form m m' v x Γ sc chosen prep out) (tie.data w form m m' v x Γ sc chosen prep out)
      held := fun c c' m m' v x Γ sc chosen prep out =>
        lift (transfer.held c c' m m' v x Γ sc chosen prep out (path.held c c' m m' v x Γ sc chosen prep out))
          (pay.held c c' m m' v x Γ sc chosen prep out) (tie.held c c' m m' v x Γ sc chosen prep out)
      read := fun c m x sc chosen => lift (transfer.read c m x sc chosen (path.read c m x sc chosen))
        (pay.read c m x sc chosen) (tie.read c m x sc chosen) }

end Sites

/-- On the empty literal reason, a tied reserved leading component leaves exactly the strict
comparison of the last component, since the payment is equal. -/
theorem emptyReason_iff (sc : ElabScope)
    (tie : leading (.stmt (.revertReason (.bytesLit []))) {sc with top := false} =
      leading (.stmt (.requireReason (.bool true) (.bytesLit []))) sc) :
    Descends leading q (.stmt (.revertReason (.bytesLit []))) {sc with top := false}
        (.requireReason (.bool true) (.bytesLit [])) sc ↔
      q (.stmt (.revertReason (.bytesLit []))) {sc with top := false} <
        q (.stmt (.requireReason (.bool true) (.bytesLit []))) sc := by
  have pay : paymentV2 (.stmt (.revertReason (.bytesLit []))) {sc with top := false} =
      paymentV2 (.stmt (.requireReason (.bool true) (.bytesLit []))) sc := rfl
  unfold Descends
  rw [rel_iff]
  unfold StatementLexLift.Falls
  rw [rel_iff]
  have irrefl : ∀ n : Nat, ¬ WellFoundedRelation.rel n n := Nat.lt_irrefl
  simp [StatementLexLift.Falls, pair, tie, pay, irrefl]

/-- The empty literal satisfies preparation and the literal guard. At the scoped path count
and the landed potential, the revert request fails to descend. -/
theorem emptyReason_fails [FreshNames] (C : Contract) (Γ : ECtx) (sc : ElabScope) :
    let s := RawStmt.requireReason (.bool true) (.bytesLit [])
    let t := RawStmt.revertReason (.bytesLit [])
    Prepared C sc Γ s s ∧ (RawExpr.bytesLit []).bytesLit?.isSome = true ∧
      ¬ Descends pathCharge (potential C) (.stmt t) {sc with top := false} s sc := by
  obtain ⟨prep, lit, fail⟩ := StatementOwnCharges.reason_fails (α := Nat) C LoopPaymentV2.charges Γ sc
  exact ⟨prep, lit, fail pathCharge (by change ¬ (0 : Nat) < 0; exact Nat.lt_irrefl _)⟩

/-- The corresponding regression at the landed coding count. -/
example (C : Contract) [FreshNames] (sc : ElabScope) :
    ¬ Descends (fun i sc => asked (OutputCodings.codings sc) i) (potential C)
      (.stmt (.revertReason (.bytesLit []))) {sc with top := false}
      (.requireReason (.bool true) (.bytesLit [])) sc :=
  StatementOwnCharges.reason_fails_codings C LoopPaymentV2.charges sc

end Solidity.ElabKnotLaws.RankClosed.StatementOwnNested
