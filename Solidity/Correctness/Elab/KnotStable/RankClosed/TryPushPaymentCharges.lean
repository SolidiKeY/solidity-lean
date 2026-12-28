import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushFamilies

/-!
# Loop payment at `try`/`catch` and at the receiver push, at any charges of calls

`SlicePayment.paymentAt u` charges a call of `f` by `u f`. It does not rise at any request that the
fields of `TryPushFamilies.TryConditions` and `PushConditions` without `…Unpaid` range over:

* `try_stays`: the constructors of `TryRequest` (`operand`, `attempt`, `check`, `own`, `clause`,
  `binder`).
* `push_stays`: the constructors of `PushAsked`: `late`, and `request` at each constructor of
  `PushRequest` (`first`, `getter`, `pushed`).

`tryConditions_iff_stays` and `pushConditions_iff_stays` show that these are the fields without
`…Unpaid`, no more and no less: where `potential` drops at each request, so that the other fields
ask nothing, the conditions are that the component stays at each. Nothing is proved here about the
fields `…Unpaid`, which ask for a strict drop.

The only condition stated on `u` itself is `u bytesLitName = 0`: the marker of byte literals is
free. It is used where hoisting makes the request: `operand`, `first` and `pushed`. `attempt`,
`check`, `late` and `binder` are charged nothing at any `u`; `own`, `clause` and `getter` need no
condition. `sliced hoistWeights.call`, which charges `#slice` as `#sliceCopy`, meets it:
`sliced_try` and `sliced_push` state both results there, behind any component that stays.

Assumed, not proved:

* `OutputsKeep u R`: hoisted values are charged no more than their sources. The step
  `et3r-outputs-payment-any-charge` supplies it.
* `PreparedKeep u C sc s`: the pure passes before hoisting do not raise the largest charge of an
  expression in `s`. This can restrict `u` further, since the passes write calls themselves. The
  step `et3r-pass-payment-any-charge` supplies it.
* `LoopBounds u`: `nested_stays`, `own_stays` and `middle_stays` of `LoopPayment` at `u`.
  The step `et3r-loop-payment-general-charges` proves them, and `et3r-rank-closed-stmt` discharges
  the hypothesis. At the landed charges they hold (`loopBounds_landed`).

`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TryPushPaymentCharges
open Semantics ElabV2 ElabV3 ElabAgree RankPotential StatementLexLift
open LoopCodings (peak peak_le most)
open LoopPayment (hoistWeights)
open SlicePayment (cost paymentAt sliced withCalls)
open ElabLoopMeasure (stmtCount)
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.TryDecreases (SimpleRaw DecodeCheck)
open ElabAgree.ReceiverPushDecreases (pushOn getterCall hoistedFirst Received)
open ElabAgree.HoistCallTailDecreases (Requests Output)
open TryPushFamilies (TryConditions PushConditions PushRequest)

/-! ## What is assumed -/

/-- A hoisted value is charged no more than its source. This is assumed here, not proved. -/
def OutputsKeep (u : String → Nat) (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ e a, R e a → cost u a ≤ cost u e

/-- The pure passes before hoisting do not raise the largest charge of an expression in `s`.
This is assumed here, not proved. -/
def PreparedKeep [FreshNames] (u : String → Nat) (C : Contract) (sc : ElabScope) (s : RawStmt) :
    Prop :=
  ∀ Γ s', Prepared C sc Γ s s' → peak (cost u) s' ≤ peak (cost u) s

/-- **Three bounds of `LoopPayment` at the charges `u`**, under the names they have there. They are
assumed here, not proved, except at the landed charges (`loopBounds_landed`). -/
structure LoopBounds (u : String → Nat) : Prop where
  /-- From a statement to one in its blocks. -/
  nested_stays : ∀ {sc sc' : ElabScope} {s t : RawStmt} {b : List RawStmt}, b ∈ s.blocks → t ∈ b →
    Stays (paymentAt u) (.stmt t) sc' (paymentAt u (.stmt s) sc)
  /-- From a statement to what hoisting one of its prepared expressions requests, where byte
  literals are free. -/
  own_stays : ∀ {C : Contract} {R : RawExpr → RawExpr → Prop} {sc sc' : ElabScope},
    u bytesLitName = 0 → OutputsKeep u R → ∀ {s s' : RawStmt},
      peak (cost u) s' ≤ peak (cost u) s → ∀ {e : RawExpr}, e ∈ s'.exprs →
        ∀ {i : Call}, Requests C R e i → Stays (paymentAt u) i sc' (paymentAt u (.stmt s) sc)
  /-- Behind a component that stays. -/
  middle_stays : ∀ {α : Type} [WellFoundedRelation α] {c : Call → ElabScope → α} {i : Call}
    {sc : ElabScope} {m : α} {n : Nat}, Stays c i sc m → Stays (paymentAt u) i sc n →
      Stays (pair c (paymentAt u)) i sc (m, n)

/-- The three bounds hold at the landed charges, where they are those of `LoopPayment`. -/
theorem loopBounds_landed : LoopBounds hoistWeights.call where
  nested_stays := by rw [SlicePayment.paymentAt_landed]; exact LoopPayment.nested_stays
  own_stays _ keep _ _ passes _ he _ h := by
    rw [SlicePayment.paymentAt_landed]; exact LoopPayment.own_stays keep passes he h
  middle_stays := by rw [SlicePayment.paymentAt_landed]; exact LoopPayment.middle_stays

/-! ## The requests -/
section Requests
variable [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)

/-- What the fields of `TryConditions` without `…Unpaid` range over, with the reader of each. -/
inductive TryRequest (e : RawExpr) (g : String) (args : List RawExpr)
    (rets : List (RawTy × String)) (ok err : List RawStmt) (code : Option String)
    (pnc other : List RawStmt) (sc : ElabScope) : Call → ElabScope → Prop
  /-- Requests of a prepared operand. -/
  | operand {Γ s' a i} : Prepared C sc Γ (.tryCall e g args rets ok err code pnc other) s' →
      a ∈ s'.exprs → Requests C R a i → TryRequest e g args rets ok err code pnc other sc i sc
  /-- The attempted self call. -/
  | attempt {raw} (targets) : sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true →
      raw.length = args.length → (∀ a ∈ raw, SimpleRaw a) →
      TryRequest e g args rets ok err code pnc other sc
        (.callRet g raw none 256 targets false false true) sc
  /-- The generated decode checks. -/
  | check {t} : DecodeCheck rets t → TryRequest e g args rets ok err code pnc other sc (.stmt t) sc
  /-- The success block, and a `Panic` clause that binds no data. -/
  | own {t} : t ∈ ok ∨ (RawStmt.catchBinder? pnc).1 = none ∧ t ∈ pnc →
      TryRequest e g args rets ok err code pnc other sc (.stmt t) sc
  /-- The clauses, below the top. -/
  | clause {t} : t ∈ err ∨ t ∈ pnc ∨ t ∈ other →
      TryRequest e g args rets ok err code pnc other sc (.stmt t) {sc with top := false}
  /-- A clause's data binder as a bare declaration. -/
  | binder {T x k} : .declMemory T x (some (.name k)) ∈ err ++ pnc ++ other →
      TryRequest e g args rets ok err code pnc other sc (.stmt (.declMemory T x none))
        {sc with top := false}

/-- What the fields `late` and `request` of `PushConditions` range over. -/
inductive PushAsked (f : String) (args : List RawExpr) (a : RawExpr) (sc : ElabScope) : Call → Prop
  /-- The late copy of a storage argument. -/
  | late (T y x) : PushAsked f args a sc (.stmt (.declMemory T y (some (.name x))))
  /-- Every other request. -/
  | request {Γ r b i} : Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
      PushRequest C R r b i → PushAsked f args a sc i

variable {α : Type} [WellFoundedRelation α] {C R} {d : Call → ElabScope → α} {sc : ElabScope}
  {m : α} {n : Nat}

/-- **`TryRequest` lists exactly the requests of the fields without `…Unpaid`**: where `potential`
drops at each, so that the other fields ask nothing, `TryConditions` says that `d` stays at each. -/
theorem tryConditions_iff_stays {e g args rets ok err code pnc other}
    (paid : ∀ i sc', TryRequest C R e g args rets ok err code pnc other sc i sc' →
      potential C i sc' < n) :
    TryConditions C R d e g args rets ok err code pnc other sc m n ↔
      ∀ i sc', TryRequest C R e g args rets ok err code pnc other sc i sc' → Stays d i sc' m := by
  constructor
  · intro h i sc' q
    cases q with
    | operand prep ha hi => exact h.operand _ _ prep _ ha _ hi
    | attempt targets declared entry len simple =>
      exact h.attempt declared entry _ targets len simple
    | check ht => exact h.check _ ht
    | own ht => exact h.own _ ht
    | clause ht => exact h.clause _ ht
    | binder hk => exact h.binder _ _ _ hk
  · intro h
    exact
      { operand := fun _ _ prep _ ha _ hi => h _ _ (.operand prep ha hi)
        operandUnpaid := fun _ _ prep _ ha _ _ hi up => absurd (paid _ _ (.operand prep ha hi)) up
        attempt := fun declared entry _ targets len simple =>
          h _ _ (.attempt targets declared entry len simple)
        attemptUnpaid := fun _ declared entry _ targets len simple up =>
          absurd (paid _ _ (.attempt targets declared entry len simple)) up
        check := fun _ ht => h _ _ (.check ht)
        checkUnpaid := fun _ _ ht up => absurd (paid _ _ (.check ht)) up
        own := fun _ ht => h _ _ (.own ht)
        clause := fun _ ht => h _ _ (.clause ht)
        binder := fun _ _ _ hk => h _ _ (.binder hk) }

/-- **`PushAsked` lists exactly the requests of `late` and `request`**, in the same sense. -/
theorem pushConditions_iff_stays {f args a}
    (paid : ∀ i, PushAsked C R f args a sc i → potential C i sc < n) :
    PushConditions C R d f args a sc m n ↔
      ∀ i, PushAsked C R f args a sc i → Stays d i sc m := by
  constructor
  · intro h i q
    cases q with
    | late => exact h.late _ _ _
    | request prep q => exact h.request _ _ _ prep _ q
  · intro h
    exact ⟨fun T y x => h _ (.late T y x), fun _ _ _ prep _ q => h _ (.request prep q),
      fun _ _ _ prep _ _ q up => absurd (paid _ (.request prep q)) up⟩
end Requests

variable {u : String → Nat} {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}

/-! ## `try`/`catch` -/

/-- The attempted self call is charged nothing: its arguments are names and literals. -/
theorem attempt_free {raw : List RawExpr} (simple : ∀ a ∈ raw, SimpleRaw a) (g targets) :
    paymentAt u (.callRet g raw none 256 targets false false true) sc = 0 :=
  Nat.le_zero.mp <| potentials_le (withCalls u) raw 0 fun a ha => by
    have := simple a ha
    unfold SimpleRaw at this
    split at this <;> first | exact this.elim | exact Nat.le_refl 0

/-- A decode check is charged nothing: it compares a name with literals. -/
theorem check_free {rets : List (RawTy × String)} {t : RawStmt} (h : DecodeCheck rets t) :
    paymentAt u (.stmt t) sc = 0 := by
  cases h with
  | width p n => unfold inTyCond; split <;> rfl
  | member => rfl

/-- **`paymentAt u` does not rise at any request of a `try`**, where byte literals are free. -/
theorem try_stays [FreshNames] (literal : u bytesLitName = 0) (loop : LoopBounds u)
    (keep : OutputsKeep u R) {e g args rets ok err code pnc other}
    (passes : PreparedKeep u C sc (.tryCall e g args rets ok err code pnc other)) :
    ∀ i sc', TryRequest C R e g args rets ok err code pnc other sc i sc' →
      Stays (paymentAt u) i sc'
        (paymentAt u (.stmt (.tryCall e g args rets ok err code pnc other)) sc) := by
  intro i sc' q
  cases q with
  | operand prep ha hi => exact loop.own_stays literal keep (passes _ _ prep) ha hi
  | attempt targets _ _ _ simple =>
    exact stays_nat_iff.mpr (attempt_free simple g targets ▸ Nat.zero_le _)
  | check ht => exact stays_nat_iff.mpr (check_free ht ▸ Nat.zero_le _)
  | own ht =>
    rcases ht with ht | ⟨_, ht⟩ <;> exact loop.nested_stays (by simp [RawStmt.blocks]) ht
  | clause ht =>
    rcases ht with ht | ht | ht <;> exact loop.nested_stays (by simp [RawStmt.blocks]) ht
  | binder => exact stays_nat_iff.mpr (Nat.zero_le _)

/-! ## The receiver push -/
section Push
variable {f : String} {r b : RawExpr}

/-- No request of an expression is charged more than it: `own_stays` at `return e;`. -/
private theorem request_le (literal : u bytesLitName = 0) (loop : LoopBounds u)
    (keep : OutputsKeep u R) {e : RawExpr} {i : Call} (h : Requests C R e i) :
    paymentAt u i sc ≤ cost u e := by
  have := stays_nat_iff.mp (loop.own_stays (sc := sc) (sc' := sc) literal keep
    (s := .ret (some e)) (Nat.le_refl _) (List.mem_singleton.mpr rfl) h)
  have own : paymentAt u (.stmt (.ret (some e))) sc = cost u e := by
    simp [paymentAt, SlicePayment.stmtCost, peak, most, RawStmt.exprs, stmtCount]
  exact own ▸ this

/-- What is hoisted before the final arm is part of the prepared push. -/
private theorem first_le {e : RawExpr} (he : e ∈ hoistedFirst b r) :
    cost u e ≤ max (cost u r) (cost u b) := by
  unfold hoistedFirst at he
  split at he
  · exact Nat.le_trans (part_potential_le (withCalls u) (.call _ _) e he) (Nat.le_max_left _ _)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _

/-- The getter call is charged no more than the receiver that the passes leave. -/
theorem getter_le (keep : OutputsKeep u R) {as : List RawExpr} {b' : RawExpr}
    (h : Received R b r f as b') : paymentAt u (getterCall f as) sc ≤ cost u r := by
  refine potentials_le (withCalls u) as _ fun x hx => ?_
  cases h with
  | getter _ prep =>
    rcases prep x hx with hx | ⟨y, hy, ⟨_, rfl⟩ | out⟩
    · exact part_potential_le (withCalls u) (.call f _) x hx
    · exact Nat.zero_le _
    · exact Nat.le_trans (keep _ _ out) (part_potential_le (withCalls u) (.call f _) y hy)
  | value _ to _ =>
    exact Nat.le_trans (part_potential_le (withCalls u) (.call f as) x hx) (keep _ _ to)

/-- **`paymentAt u` does not rise at any request of a receiver push**, where byte literals are
free. -/
theorem push_stays [FreshNames] (literal : u bytesLitName = 0) (loop : LoopBounds u)
    (keep : OutputsKeep u R) {args : List RawExpr} {a : RawExpr}
    (passes : PreparedKeep u C sc (pushOn (.call f args) a)) :
    ∀ i, PushAsked C R f args a sc i →
      Stays (paymentAt u) i sc (paymentAt u (.stmt (pushOn (.call f args) a)) sc) := by
  intro i q
  refine stays_nat_iff.mpr ?_
  cases q with
  | late => exact Nat.zero_le _
  | @request Γ r b _ prep q =>
    have own := (peak_le.mp (passes Γ _ prep)).1
    have hr : cost u r ≤ paymentAt u (.stmt (pushOn (.call f args) a)) sc :=
      Nat.le_trans (part_potential_le (withCalls u) (.field r "push") r (.head _))
        (Nat.le_trans (own _ (.head _)) (Nat.le_add_right _ _))
    have hb : cost u b ≤ paymentAt u (.stmt (pushOn (.call f args) a)) sc :=
      Nat.le_trans (own b (.tail _ (.head _))) (Nat.le_add_right _ _)
    cases q with
    | first he hi =>
      exact Nat.le_trans (request_le literal loop keep hi)
        (Nat.le_trans (first_le he) (Nat.max_le.mpr ⟨hr, hb⟩))
    | getter h => exact Nat.le_trans (getter_le keep h) hr
    | pushed h hi =>
      refine Nat.le_trans (request_le literal loop keep hi) (Nat.le_trans ?_ hb)
      cases h with
      | getter => exact Nat.le_refl _
      | value _ _ low => exact keep _ _ low
end Push

/-! ## The charges that also charge `#slice`, behind a leading component -/
section Sliced
variable [FreshNames] {α : Type} [WellFoundedRelation α] {c : Call → ElabScope → α}

omit [FreshNames] in
/-- Byte literals are free at `sliced hoistWeights.call`. -/
theorem sliced_literal : sliced hoistWeights.call bytesLitName = 0 := by decide

/-- **`try` at the charges that also charge `#slice`**: behind a component `c` that stays at every
request of the `try`, the pair of `c` and the payment stays. -/
theorem sliced_try (loop : LoopBounds (sliced hoistWeights.call))
    (keep : OutputsKeep (sliced hoistWeights.call) R) {e g args rets ok err code pnc other}
    (passes : PreparedKeep (sliced hoistWeights.call) C sc
      (.tryCall e g args rets ok err code pnc other)) :
    let s := RawStmt.tryCall e g args rets ok err code pnc other
    (∀ i sc', TryRequest C R e g args rets ok err code pnc other sc i sc' →
      Stays c i sc' (c (.stmt s) sc)) →
    ∀ i sc', TryRequest C R e g args rets ok err code pnc other sc i sc' →
      Stays (pair c (paymentAt (sliced hoistWeights.call))) i sc'
        (pair c (paymentAt (sliced hoistWeights.call)) (.stmt s) sc) :=
  fun first i sc' q =>
    loop.middle_stays (first i sc' q) (try_stays sliced_literal loop keep passes i sc' q)

/-- **The receiver push at the same charges**, likewise. -/
theorem sliced_push (loop : LoopBounds (sliced hoistWeights.call))
    (keep : OutputsKeep (sliced hoistWeights.call) R) {f : String} {args : List RawExpr}
    {a : RawExpr}
    (passes : PreparedKeep (sliced hoistWeights.call) C sc (pushOn (.call f args) a)) :
    let s := pushOn (.call f args) a
    (∀ i, PushAsked C R f args a sc i → Stays c i sc (c (.stmt s) sc)) →
    ∀ i, PushAsked C R f args a sc i →
      Stays (pair c (paymentAt (sliced hoistWeights.call))) i sc
        (pair c (paymentAt (sliced hoistWeights.call)) (.stmt s) sc) :=
  fun first i q => loop.middle_stays (first i q) (push_stays sliced_literal loop keep passes i q)
end Sliced

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushPaymentCharges.try_stays' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms try_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushPaymentCharges.push_stays' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms push_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushPaymentCharges.sliced_try' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliced_try
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushPaymentCharges.sliced_push' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliced_push
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushPaymentCharges.loopBounds_landed' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loopBounds_landed
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushPaymentCharges.tryConditions_iff_stays'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tryConditions_iff_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushPaymentCharges.pushConditions_iff_stays'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushConditions_iff_stays

end Solidity.ElabKnotLaws.RankClosed.TryPushPaymentCharges
