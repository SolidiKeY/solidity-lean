import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushPaymentCharges

/-!
# Try and receiver-push at the nested statement rank

`tryBounds` and `receiverPushBounds` assemble the guarded request comparisons into
`TryBoundsV2` and `ReceiverPushBoundsV2`. `tryCall` and `receiverPush` give the corresponding
fields of `StatementCasesV2.StatementFamilies`.

The coding peak uses the parent reader. The transfers compare the reserved ranks at the actual
request and parent readers, including the below-top reader of a catch clause or binder.
The payment transfer is needed only at a leading tie. The final component must drop only
when both earlier components tie.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TryPushNested

open Semantics ElabV2 ElabAgree StatementLexLift
open ElabAgree.HoistBuiltinDecreases (OutputsWithin)
open ElabAgree.TryDecreases (TryBoundsV2 tryCallV2)
open ElabAgree.ReceiverPushDecreases (pushOn)
open ElabAgree.ReceiverPushDecreasesV2 (ReceiverPushBoundsV2 receiverPushV2)
open LoopCodings (peak)
open LoopPaymentCharges (OutputsKeep)
open OutputCodings (codings)
open SlicePayment (paymentAt)
open StatementCasesV2 (Always)
open TryPushPaymentCharges (PreparedKeep TryRequest PushAsked)

variable {u : String → Nat} {leading payment q : Call → ElabScope → Nat}

/-- Transfer the landed coding and charge bounds at each guarded request. Where the reserved
leading and payment components tie, the last component supplies the strict comparison. -/
structure Transfers (u : String → Nat) (leading payment q : Call → ElabScope → Nat)
    (s : RawStmt) (sc : ElabScope) (Asked : Call → ElabScope → Prop) : Prop where
  leading_le : ∀ i sc', Asked i sc' → TryPushCodings.asked (codings sc) i ≤ peak (codings sc) s →
    leading i sc' ≤ leading (.stmt s) sc
  payment_le : ∀ i sc', Asked i sc' → leading i sc' = leading (.stmt s) sc →
    paymentAt u i sc' ≤ paymentAt u (.stmt s) sc → payment i sc' ≤ payment (.stmt s) sc
  last_lt : ∀ i sc', Asked i sc' → leading i sc' = leading (.stmt s) sc →
    payment i sc' = payment (.stmt s) sc → q i sc' < q (.stmt s) sc

private theorem request_lt {s : RawStmt} {sc sc' : ElabScope} {Asked : Call → ElabScope → Prop}
    (transfer : Transfers u leading payment q s sc Asked) {i : Call} (h : Asked i sc')
    (coding : TryPushCodings.asked (codings sc) i ≤ peak (codings sc) s)
    (charge : Stays (paymentAt u) i sc' (paymentAt u (.stmt s) sc)) :
    WellFoundedRelation.rel (pair (pair leading payment) q i sc')
      (pair (pair leading payment) q (.stmt s) sc) := by
  apply rel_iff.mpr
  rcases Nat.lt_or_eq_of_le (transfer.leading_le i sc' h coding) with drop | tie
  · exact .first (rel_iff.mpr (.first drop))
  rcases Nat.lt_or_eq_of_le (transfer.payment_le i sc' h tie (stays_nat_iff.mp charge)) with
    drop | same
  · exact .first (rel_iff.mpr (.inr ⟨tie, drop⟩))
  · exact .inr ⟨Prod.ext tie same, transfer.last_lt i sc' h tie same⟩

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}

section Try

variable {e : RawExpr} {g : String} {args : List RawExpr} {rets : List (RawTy × String)}
  {ok err : List RawStmt} {code : Option String} {pnc other : List RawStmt} {sc : ElabScope}

/-- The guarded try requests give all six fields, with the original preparation and scopes. -/
theorem tryBounds (codingOut : ∀ a b, R a b → codings sc b ≤ codings sc a)
    (literal : u bytesLitName = 0) (chargeOut : OutputsKeep u R)
    (passes : PreparedKeep u C sc (.tryCall e g args rets ok err code pnc other))
    (transfer : Transfers u leading payment q (.tryCall e g args rets ok err code pnc other)
      sc (TryRequest C R e g args rets ok err code pnc other sc)) :
    let s := RawStmt.tryCall e g args rets ok err code pnc other
    let p := pair (pair leading payment) q
    TryBoundsV2 C R p e g args rets ok err code pnc other sc (p (.stmt s) sc) := by
  have bounds := TryPushCodings.try_bounds (C := C) (TryPushCodings.codings_conditions sc)
    codingOut e g args rets ok err code pnc other sc
  have compare (i sc') (h : TryRequest C R e g args rets ok err code pnc other sc i sc')
      (coding : TryPushCodings.asked (codings sc) i <
        peak (codings sc) (.tryCall e g args rets ok err code pnc other) + 1) :=
    request_lt transfer h (Nat.le_of_lt_succ coding)
      (TryPushPaymentCharges.try_stays literal chargeOut passes i sc' h)
  exact
    { operand := fun s' Γ prep a ha i hi =>
        compare i sc (.operand prep ha hi) (bounds.operand s' Γ prep a ha i hi)
      attempt := fun declared entry raw targets len simple =>
        compare _ sc (.attempt targets declared entry len simple)
          (bounds.attempt declared entry raw targets len simple)
      check := fun t ht => compare _ sc (.check ht) (bounds.check t ht)
      own := fun t ht => compare _ sc (.own ht) (bounds.own t ht)
      clause := fun t ht => compare _ _ (.clause ht) (bounds.clause t ht)
      binder := fun T x k hk => compare _ _ (.binder hk) (bounds.binder T x k hk) }

end Try

/-- The guarded receiver-push requests give all four fields, including the late copy and both
requests with a `Received` premise. -/
theorem receiverPushBounds (codingOut : ∀ a b, R a b → OutputCodings.CodingsWithin a b)
    (literal : u bytesLitName = 0) (chargeOut : OutputsKeep u R)
    (passes : ∀ f args a sc, PreparedKeep u C sc (pushOn (.call f args) a))
    (transfer : ∀ f args a sc, Transfers u leading payment q (pushOn (.call f args) a) sc
      (fun i sc' => sc' = sc ∧ PushAsked C R f args a sc i)) :
    ReceiverPushBoundsV2 C R (pair (pair leading payment) q) := by
  have compare (f args a sc i) (h : PushAsked C R f args a sc i)
      (coding : TryPushCodings.asked (codings sc) i ≤ peak (codings sc) (pushOn (.call f args) a)) :=
    request_lt (transfer f args a sc) ⟨rfl, h⟩ coding
      (TryPushPaymentCharges.push_stays literal chargeOut (passes f args a sc) i h)
  have bounds (f args a sc Γ) :=
    TryPushCodings.push_bounds (C := C) (sc := sc) (Γ := Γ) (f := f) (args := args) (a := a)
      (TryPushCodings.codings_conditions sc) (fun e e' h => codingOut e e' h sc)
  exact
    { first := fun f args a sc Γ r b prep e he i hi =>
        compare f args a sc i (.request prep (.first he hi))
          ((bounds f args a sc Γ).1 r b prep |>.1 e he i hi)
      late := fun f args a sc T y x =>
        compare f args a sc _ (.late T y x) ((bounds f args a sc []).2 T y x)
      getter := fun f args a sc Γ r b g as b' prep received =>
        compare f args a sc _ (.request prep (.getter received))
          (((bounds f args a sc Γ).1 r b prep).2 g as b' received).1
      pushed := fun f args a sc Γ r b g as b' prep received i hi =>
        compare f args a sc i (.request prep (.pushed received hi))
          ((((bounds f args a sc Γ).1 r b prep).2 g as b' received).2 i hi) }

section Families

variable [DecidableRel (WellFoundedRelation.rel (α := (Nat × Nat) × Nat))]

/-- The `tryCall` statement family at the nested rank. -/
theorem tryCall (codingOut : ∀ a b, R a b → OutputCodings.CodingsWithin a b)
    (literal : u bytesLitName = 0) (chargeOut : OutputsKeep u R)
    (passes : ∀ e g args rets ok err code pnc other sc,
      PreparedKeep u C sc (.tryCall e g args rets ok err code pnc other))
    (transfer : ∀ e g args rets ok err code pnc other sc,
      Transfers u leading payment q (.tryCall e g args rets ok err code pnc other) sc
        (TryRequest C R e g args rets ok err code pnc other sc))
    (outputs : OutputsWithin R
      (knotWith (ElabV3.weightedRank C (pair (pair leading payment) q)) C)) :
    ∀ e g args rets ok err code pnc other,
      Always C (pair (pair leading payment) q) (.tryCall e g args rets ok err code pnc other) :=
  fun e g args rets ok err code pnc other sc st memo =>
    tryCallV2 (tryBounds (fun a b h => codingOut a b h sc) literal chargeOut
      (passes e g args rets ok err code pnc other sc)
      (transfer e g args rets ok err code pnc other sc)) outputs st memo

/-- The `receiverPush` statement family at the nested rank. -/
theorem receiverPush (codingOut : ∀ a b, R a b → OutputCodings.CodingsWithin a b)
    (literal : u bytesLitName = 0) (chargeOut : OutputsKeep u R)
    (passes : ∀ f args a sc, PreparedKeep u C sc (pushOn (.call f args) a))
    (transfer : ∀ f args a sc, Transfers u leading payment q (pushOn (.call f args) a) sc
      (fun i sc' => sc' = sc ∧ PushAsked C R f args a sc i))
    (outputs : OutputsWithin R
      (knotWith (ElabV3.weightedRank C (pair (pair leading payment) q)) C)) :
    ∀ f args a, Always C (pair (pair leading payment) q) (.call (.field (.call f args) "push") [a]) :=
  receiverPushV2 (receiverPushBounds codingOut literal chargeOut passes transfer) outputs

end Families

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushNested.tryBounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tryBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushNested.receiverPushBounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms receiverPushBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushNested.tryCall' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tryCall
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushNested.receiverPush' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms receiverPush

end Solidity.ElabKnotLaws.RankClosed.TryPushNested
