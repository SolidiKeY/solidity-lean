import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushFamilies

/-!
# Loop payment at `try`/`catch` and at the receiver push

`LoopPayment.payment` does not rise at any request that `TryPushFamilies.TryConditions` and
`PushConditions` range over: `try_stays` and `push_stays` prove the fields without `…Unpaid`,
collected in `TryStays` and `PushStays`. Two hypotheses are assumed, not proved: `OutputsKeep R`,
which the step `et3r-rank-open-discharge` supplies, and `PreparedKeep`, that the pure passes before
hoisting do not raise the largest charge, which `et3r-rank-closed-pass-payment` supplies.

`tryConditions_iff` and `pushConditions_iff` give the conditions at `pair c payment`, for any
leading component `c`: they hold exactly when `c` stays and meets `TryUnpaid` or `PushUnpaid`.
These name what is left of the fields `…Unpaid`, where a strict drop is asked:

* `attemptUnpaid`, `checkUnpaid`: the requests are charged nothing (`attempt_zero`, `check_zero`),
  so `payment` drops when the statement is charged anything. Left: statements charged nothing.
* `operandUnpaid`: `payment` drops when a block of the `try` holds a source loop
  (`operand_drops`), or else when the request is charged less than the statement. Left: the rest.
* `requestUnpaid`: `payment` drops when the request is charged less than the push. Left: the rest.

What is left is not empty: `try this.g(1) {} catch {}` with `g` declared and external, and
`f().push(f(y++));` or `f().push(f(y++, y++));` with `f` declared, are charged nothing, and
`potential` does not drop at the attempt or at the pushed call (`Try.attempt_fails`,
`ReceiverPush.pushed_declared_fails`, under the premises stated there).
`try_family` and `push_family` are the resulting fields of `StatementCasesV2.StatementFamilies`.
The step `et3r-rank-closed-stmt` discharges what is left at the final measure; nothing here
claims it, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TryPushPayment
open Semantics ElabV2 ElabV3 ElabAgree RankPotential StatementLexLift LoopPayment
open LoopCodings (peak peak_le most_le)
open ElabLoopMeasure (stmtCount)
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.TryDecreases (SimpleRaw DecodeCheck)
open ElabAgree.ReceiverPushDecreases (pushOn getterCall hoistedFirst Received)
open ElabAgree.HoistCallTailDecreases (Requests)
open RankPotential.ReceiverPush (PushPaid)
open ElabAgree.HoistBuiltinDecreases (OutputsWithin)
open StatementCasesV2 (Always)
open TryPushFamilies (TryConditions PushConditions PushRequest)

/-- The pure passes before hoisting do not raise the largest charge of an expression in `s`.
This is assumed here, not proved. `LoopCodings.PassesKeep` is the same for the passes before
loop lowering, without the last one. -/
def PreparedKeep [FreshNames] (C : Contract) (sc : ElabScope) (s : RawStmt) : Prop :=
  ∀ Γ s', Prepared C sc Γ s s' → peak hoistLoops s' ≤ peak hoistLoops s

section Fields
variable {α : Type} [WellFoundedRelation α] [FreshNames] (C : Contract)
  (R : RawExpr → RawExpr → Prop) (d : Call → ElabScope → α)

/-- The fields of `TryConditions` that ask `d` only to stay. -/
structure TryStays (e : RawExpr) (g : String) (args : List RawExpr)
    (rets : List (RawTy × String)) (ok err : List RawStmt) (code : Option String)
    (pnc other : List RawStmt) (sc : ElabScope) (m : α) : Prop where
  /-- Requests of a prepared operand. -/
  operand : ∀ s' Γ, Prepared C sc Γ (.tryCall e g args rets ok err code pnc other) s' →
    ∀ a ∈ s'.exprs, ∀ i, Requests C R a i → Stays d i sc m
  /-- The attempted self call. -/
  attempt : sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true →
    ∀ raw targets, raw.length = args.length → (∀ a ∈ raw, SimpleRaw a) →
      Stays d (.callRet g raw none 256 targets false false true) sc m
  /-- The generated decode checks. -/
  check : ∀ t, DecodeCheck rets t → Stays d (.stmt t) sc m
  /-- The success block, and a `Panic` clause that binds no data. -/
  own : ∀ t, t ∈ ok ∨ (RawStmt.catchBinder? pnc).1 = none ∧ t ∈ pnc → Stays d (.stmt t) sc m
  /-- The clauses, below the top. -/
  clause : ∀ t, t ∈ err ∨ t ∈ pnc ∨ t ∈ other → Stays d (.stmt t) {sc with top := false} m
  /-- A clause's data binder as a bare declaration. -/
  binder : ∀ T x k, .declMemory T x (some (.name k)) ∈ err ++ pnc ++ other →
    Stays d (.stmt (.declMemory T x none)) {sc with top := false} m

/-- The fields of `PushConditions` that ask `d` only to stay. -/
structure PushStays (f : String) (args : List RawExpr) (a : RawExpr) (sc : ElabScope)
    (m : α) : Prop where
  /-- The late copy of a storage argument. -/
  late : ∀ T y x, Stays d (.stmt (.declMemory T y (some (.name x)))) sc m
  /-- Every other request. -/
  request : ∀ Γ r b, Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
    ∀ i, PushRequest C R r b i → Stays d i sc m

/-- **What `payment` leaves of the strict fields of `TryConditions`** to the component `d` before
it, for a `try` whose own values are `m` for `d` and `n` for `potential C`. -/
structure TryUnpaid (e : RawExpr) (g : String) (args : List RawExpr)
    (rets : List (RawTy × String)) (ok err : List RawStmt) (code : Option String)
    (pnc other : List RawStmt) (sc : ElabScope) (m : α) (n : Nat) : Prop where
  /-- `operandUnpaid`, at a request charged no less than the statement. -/
  operand : ∀ s' Γ, Prepared C sc Γ (.tryCall e g args rets ok err code pnc other) s' →
    ∀ a ∈ s'.exprs, ¬ potential C (.hoist a) sc < n → ∀ i, Requests C R a i →
      ¬ potential C i sc < n →
        stmtPayment (.tryCall e g args rets ok err code pnc other) ≤ payment i sc →
          WellFoundedRelation.rel (d i sc) m
  /-- `attemptUnpaid`, at a statement charged nothing. -/
  attempt : stmtPayment (.tryCall e g args rets ok err code pnc other) = 0 →
    ¬ Try.AttemptRoom C sc g args n → sc.funs.any (·.1 == g) = true →
      fnExternalEntry C g = true → ∀ raw targets, raw.length = args.length →
        (∀ a ∈ raw, SimpleRaw a) →
          ¬ potential C (.callRet g raw none 256 targets false false true) sc < n →
            WellFoundedRelation.rel (d (.callRet g raw none 256 targets false false true) sc) m
  /-- `checkUnpaid`, at a statement charged nothing. -/
  check : stmtPayment (.tryCall e g args rets ok err code pnc other) = 0 →
    ¬ Try.CheckRoom C sc rets n → ∀ t, DecodeCheck rets t →
      ¬ potential C (.stmt t) sc < n → WellFoundedRelation.rel (d (.stmt t) sc) m

/-- **What `payment` leaves of `PushConditions.requestUnpaid`** to the component `d` before it:
the requests charged no less than the statement. -/
def PushUnpaid (f : String) (args : List RawExpr) (a : RawExpr) (sc : ElabScope)
    (m : α) (n : Nat) : Prop :=
  ∀ Γ r b, Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
    ¬ PushPaid C sc n b r → ∀ i, PushRequest C R r b i → ¬ potential C i sc < n →
      stmtPayment (pushOn (.call f args) a) ≤ payment i sc → WellFoundedRelation.rel (d i sc) m
end Fields

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc sc' : ElabScope}

/-- No request of an expression is charged more than it. -/
private theorem request_le (keep : OutputsKeep R) {e : RawExpr} {i : Call}
    (h : Requests C R e i) : payment i sc ≤ hoistLoops e :=
  stays_nat_iff.mp (requests_stays (sc := sc) keep h)

/-! ## `try`/`catch` -/
section Try
variable {e : RawExpr} {g : String} {args : List RawExpr} {rets : List (RawTy × String)}
  {ok err : List RawStmt} {code : Option String} {pnc other : List RawStmt}

/-- The attempted self call is charged nothing: its arguments are names and literals. -/
theorem attempt_zero {raw : List RawExpr} (simple : ∀ a ∈ raw, SimpleRaw a) (targets) :
    payment (.callRet g raw none 256 targets false false true) sc = 0 :=
  Nat.le_zero.mp <| potentials_le hoistWeights raw 0 fun a ha => by
    have := simple a ha
    unfold SimpleRaw at this
    split at this <;> first | exact this.elim | exact Nat.le_refl 0

/-- A decode check is charged nothing: it compares a name with literals. -/
theorem check_zero {t : RawStmt} (h : DecodeCheck rets t) : payment (.stmt t) sc = 0 := by
  cases h with
  | width p n => unfold inTyCond; split <;> rfl
  | member => rfl

variable [FreshNames]

/-- **`payment` does not rise at any request of a `try`.** -/
theorem try_stays (keep : OutputsKeep R)
    (passes : PreparedKeep C sc (.tryCall e g args rets ok err code pnc other)) :
    TryStays C R payment e g args rets ok err code pnc other sc
      (payment (.stmt (.tryCall e g args rets ok err code pnc other)) sc) where
  operand s' Γ prep _ ha _ hi := own_stays keep (passes Γ s' prep) ha hi
  attempt _ _ _ targets _ simple := stays_nat_iff.mpr (attempt_zero simple targets ▸ Nat.zero_le _)
  check _ ht := stays_nat_iff.mpr (check_zero ht ▸ Nat.zero_le _)
  own _ ht := ht.elim (nested_stays (by simp [RawStmt.blocks]))
    fun ht => nested_stays (by simp [RawStmt.blocks]) ht.2
  clause _ ht := by rcases ht with ht | ht | ht <;> exact nested_stays (by simp [RawStmt.blocks]) ht
  binder _ _ _ _ := stays_nat_iff.mpr (Nat.zero_le _)

/-- `payment` drops at every request of an operand when the statement (here a `try`, in one of its
blocks) holds a source loop: the statement is charged for the loop, the operand is not. -/
theorem operand_drops (keep : OutputsKeep R) {s s' : RawStmt} {Γ : ECtx}
    (passes : PreparedKeep C sc s) (prep : Prepared C sc Γ s s') (loops : 0 < stmtCount s)
    {a : RawExpr} (ha : a ∈ s'.exprs) {i : Call} (hi : Requests C R a i) :
    payment i sc < payment (.stmt s) sc :=
  Nat.lt_of_le_of_lt (Nat.le_trans (request_le keep hi)
    ((peak_le.mp (passes Γ s' prep)).1 a ha)) (Nat.lt_add_of_pos_right loops)
end Try

/-! ## The receiver push -/
section Push
variable {f : String} {args : List RawExpr} {a r b : RawExpr} {Γ : ECtx}

/-- What the passes leave of a push is charged no more than the push. -/
private theorem parts_le [FreshNames] (passes : PreparedKeep C sc (pushOn (.call f args) a))
    (prep : Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b)) :
    hoistLoops r ≤ stmtPayment (pushOn (.call f args) a) ∧
      hoistLoops b ≤ stmtPayment (pushOn (.call f args) a) := by
  have own := (peak_le.mp (passes Γ _ prep)).1
  exact ⟨Nat.le_trans (operand_powers (e := .field r "push") (.head _))
    (Nat.le_trans (own _ (.head _)) (Nat.le_add_right _ _)),
    Nat.le_trans (own b (.tail _ (.head _))) (Nat.le_add_right _ _)⟩

/-- What is hoisted before the final arm is part of the prepared push. -/
theorem first_le (keep : OutputsKeep R) {e : RawExpr} {i : Call} (he : e ∈ hoistedFirst b r)
    (hi : Requests C R e i) : payment i sc ≤ max (hoistLoops r) (hoistLoops b) := by
  refine Nat.le_trans (request_le keep hi) ?_
  unfold hoistedFirst at he
  split at he
  · exact Nat.le_trans (part_potential_le hoistWeights (.call _ _) e he) (Nat.le_max_left _ _)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _

/-- The getter call is charged no more than the receiver that the passes leave. -/
theorem getter_le (keep : OutputsKeep R) {as : List RawExpr} {b' : RawExpr}
    (h : Received R b r f as b') : payment (getterCall f as) sc ≤ hoistLoops r := by
  refine potentials_le hoistWeights as _ fun x hx => ?_
  cases h with
  | getter _ prep =>
    rcases prep x hx with hx | ⟨y, hy, out⟩
    · exact part_potential_le hoistWeights (.call f _) x hx
    · exact Nat.le_trans (output_powers keep out) (part_potential_le hoistWeights (.call f _) y hy)
  | value _ to _ => exact Nat.le_trans (part_potential_le hoistWeights (.call f as) x hx) (keep _ _ to)

/-- The pushed argument that is hoisted last is charged no more than the prepared one. -/
theorem pushed_le (keep : OutputsKeep R) {as : List RawExpr} {b' : RawExpr} {i : Call}
    (h : Received R b r f as b') (hi : Requests C R b' i) : payment i sc ≤ hoistLoops b := by
  refine Nat.le_trans (request_le keep hi) ?_
  cases h with
  | getter => exact Nat.le_refl _
  | value _ _ low => exact keep _ _ low

/-- **`payment` does not rise at any request of a receiver push.** -/
theorem push_stays [FreshNames] (keep : OutputsKeep R)
    (passes : PreparedKeep C sc (pushOn (.call f args) a)) :
    PushStays C R payment f args a sc (payment (.stmt (pushOn (.call f args) a)) sc) where
  late _ _ _ := stays_nat_iff.mpr (Nat.zero_le _)
  request Γ r b prep i q := stays_nat_iff.mpr <| by
    obtain ⟨hr, hb⟩ := parts_le passes prep
    cases q with
    | first he hi => exact Nat.le_trans (first_le keep he hi) (Nat.max_le.mpr ⟨hr, hb⟩)
    | getter h => exact Nat.le_trans (getter_le keep h) hr
    | pushed h hi => exact Nat.le_trans (pushed_le keep h hi) hb
end Push

/-! ## Behind a leading component -/
section Pair
variable {α : Type} [WellFoundedRelation α] {c : Call → ElabScope → α} {i : Call} {m : α} {n : Nat}

/-- A pair stays only if its first component does. -/
private theorem fst_stays (h : Stays (pair c payment) i sc (m, n)) : Stays c i sc m :=
  h.elim (fun h => (rel_iff.mp h).stays) fun h => .inr (congrArg Prod.fst h)

/-- The pair drops where `payment` does, and otherwise needs `c` to drop. -/
private theorem pair_drops (first : Stays c i sc m)
    (rest : n ≤ payment i sc → WellFoundedRelation.rel (c i sc) m) :
    WellFoundedRelation.rel (pair c payment i sc) (m, n) :=
  if low : payment i sc < n then middle_drops first low
  else rel_iff.mpr (.first (rest (Nat.le_of_not_lt low)))

/-- Where `payment` does not drop, a drop of the pair is one of `c`. -/
private theorem fst_drops (h : WellFoundedRelation.rel (pair c payment i sc) (m, n))
    (high : n ≤ payment i sc) : WellFoundedRelation.rel (c i sc) m :=
  (rel_iff.mp h).resolve_right fun low => Nat.not_lt.mpr high low.2

variable [FreshNames]

/-- **`TryConditions` at `pair c payment`**, in the form that `TryPushFamilies.tryCall` takes at
`d := pair c payment`: `c` stays, and pays what `TryUnpaid` names. Nothing more is asked of `c`. -/
theorem tryConditions_iff (keep : OutputsKeep R) {e : RawExpr} {g : String} {args : List RawExpr}
    {rets : List (RawTy × String)} {ok err : List RawStmt} {code : Option String}
    {pnc other : List RawStmt}
    (passes : PreparedKeep C sc (.tryCall e g args rets ok err code pnc other)) :
    let s := RawStmt.tryCall e g args rets ok err code pnc other
    TryConditions C R (pair c payment) e g args rets ok err code pnc other sc
        (pair c payment (.stmt s) sc) n ↔
      TryStays C R c e g args rets ok err code pnc other sc (c (.stmt s) sc) ∧
        TryUnpaid C R c e g args rets ok err code pnc other sc (c (.stmt s) sc) n := by
  have own := try_stays keep passes
  constructor
  · intro h
    exact
      ⟨{ operand := fun s' Γ prep a ha i hi => fst_stays (h.operand s' Γ prep a ha i hi)
         attempt := fun declared entry raw targets len simple =>
           fst_stays (h.attempt declared entry raw targets len simple)
         check := fun t ht => fst_stays (h.check t ht)
         own := fun t ht => fst_stays (h.own t ht)
         clause := fun t ht => fst_stays (h.clause t ht)
         binder := fun T x k hk => fst_stays (h.binder T x k hk) },
       { operand := fun s' Γ prep a ha high i hi up =>
           fst_drops (h.operandUnpaid s' Γ prep a ha high i hi up)
         attempt := fun zero room declared entry raw targets len simple up =>
           fst_drops (h.attemptUnpaid room declared entry raw targets len simple up)
             (Nat.le_trans (Nat.le_of_eq zero) (Nat.zero_le _))
         check := fun zero room t ht up => fst_drops (h.checkUnpaid room t ht up)
           (Nat.le_trans (Nat.le_of_eq zero) (Nat.zero_le _)) }⟩
  · intro ⟨first, rest⟩
    exact
      { operand := fun s' Γ prep a ha i hi =>
          middle_stays (first.operand s' Γ prep a ha i hi) (own.operand s' Γ prep a ha i hi)
        operandUnpaid := fun s' Γ prep a ha high i hi up =>
          pair_drops (first.operand s' Γ prep a ha i hi) (rest.operand s' Γ prep a ha high i hi up)
        attempt := fun declared entry raw targets len simple =>
          middle_stays (first.attempt declared entry raw targets len simple)
            (own.attempt declared entry raw targets len simple)
        attemptUnpaid := fun room declared entry raw targets len simple up =>
          pair_drops (first.attempt declared entry raw targets len simple) fun low =>
            rest.attempt (Nat.le_zero.mp (attempt_zero (sc := sc) simple targets ▸ low))
              room declared entry raw targets len simple up
        check := fun t ht => middle_stays (first.check t ht) (own.check t ht)
        checkUnpaid := fun room t ht up => pair_drops (first.check t ht) fun low =>
          rest.check (Nat.le_zero.mp (check_zero (sc := sc) ht ▸ low)) room t ht up
        own := fun t ht => middle_stays (first.own t ht) (own.own t ht)
        clause := fun t ht => middle_stays (first.clause t ht) (own.clause t ht)
        binder := fun T x k hk => middle_stays (first.binder T x k hk) (own.binder T x k hk) }

/-- **`PushConditions` at `pair c payment`**, in the form that `TryPushFamilies.receiverPush` takes
at `d := pair c payment`: `c` stays, and pays what `PushUnpaid` names. Nothing more is asked. -/
theorem pushConditions_iff (keep : OutputsKeep R) {f : String} {args : List RawExpr} {a : RawExpr}
    (passes : PreparedKeep C sc (pushOn (.call f args) a)) :
    let s := pushOn (.call f args) a
    PushConditions C R (pair c payment) f args a sc (pair c payment (.stmt s) sc) n ↔
      PushStays C R c f args a sc (c (.stmt s) sc) ∧
        PushUnpaid C R c f args a sc (c (.stmt s) sc) n := by
  have own := push_stays keep passes
  constructor
  · intro h
    exact ⟨⟨fun T y x => fst_stays (h.late T y x),
      fun Γ r b prep i q => fst_stays (h.request Γ r b prep i q)⟩,
      fun Γ r b prep paid i q up => fst_drops (h.requestUnpaid Γ r b prep paid i q up)⟩
  · intro ⟨first, rest⟩
    exact ⟨fun T y x => middle_stays (first.late T y x) (own.late T y x),
      fun Γ r b prep i q =>
        middle_stays (first.request Γ r b prep i q) (own.request Γ r b prep i q),
      fun Γ r b prep paid i q up =>
        pair_drops (first.request Γ r b prep i q) (rest Γ r b prep paid i q up)⟩

/-- **The field `tryCall` of `StatementFamilies`** at `pair (pair c payment) (potential C)`, from
what is left to `c`. `sub` and `outputs` are the premises of `TryPushFamilies.tryCall`. -/
theorem try_family [DecidableRel (WellFoundedRelation.rel (α := (α × Nat) × Nat))]
    (sub : ∀ a a', R a a' → Within C a a') (keep : OutputsKeep R)
    (passes : ∀ sc e g args rets ok err code pnc other,
      PreparedKeep C sc (.tryCall e g args rets ok err code pnc other))
    (rest : ∀ e g args rets ok err code pnc other sc,
      let s := RawStmt.tryCall e g args rets ok err code pnc other
      TryStays C R c e g args rets ok err code pnc other sc (c (.stmt s) sc) ∧
        TryUnpaid C R c e g args rets ok err code pnc other sc (c (.stmt s) sc)
          (potential C (.stmt s) sc))
    (outputs : OutputsWithin R
      (knotWith (ElabV3.weightedRank C (pair (pair c payment) (potential C))) C)) :
    ∀ e g args rets ok err code pnc other, Always C (pair (pair c payment) (potential C))
      (.tryCall e g args rets ok err code pnc other) :=
  TryPushFamilies.tryCall sub (fun e g args rets ok err code pnc other sc =>
    (tryConditions_iff keep (passes sc e g args rets ok err code pnc other)).mpr
      (rest e g args rets ok err code pnc other sc)) outputs

/-- **The field `receiverPush` of `StatementFamilies`** at the same pair, likewise. -/
theorem push_family [DecidableRel (WellFoundedRelation.rel (α := (α × Nat) × Nat))]
    (sub : ∀ a a', R a a' → Within C a a') (keep : OutputsKeep R)
    (passes : ∀ sc f args a, PreparedKeep C sc (pushOn (.call f args) a))
    (rest : ∀ f args a sc, let s := pushOn (.call f args) a
      PushStays C R c f args a sc (c (.stmt s) sc) ∧
        PushUnpaid C R c f args a sc (c (.stmt s) sc) (potential C (.stmt s) sc))
    (outputs : OutputsWithin R
      (knotWith (ElabV3.weightedRank C (pair (pair c payment) (potential C))) C)) :
    ∀ f args a, Always C (pair (pair c payment) (potential C))
      (.call (.field (.call f args) "push") [a]) :=
  TryPushFamilies.receiverPush sub (fun f args a sc =>
    (pushConditions_iff keep (passes sc f args a)).mpr (rest f args a sc)) outputs
end Pair

/-! ## Statements charged nothing -/

-- `try this.g(1) {} catch {}`: `payment` cannot drop, so the attempt is left to the first component.
example : stmtPayment (.tryCall (.env .selfAddress) "g" [.num 1] [] [] [] none [] []) = 0 := by decide
-- `f().push(f(y++));`: nor here, where the pushed argument is a call.
example : stmtPayment (pushOn (.call "f" []) (.call "f" [.incDec .postInc (.name "y")])) = 0 ∧
    payment (.hoist (.call "f" [.incDec .postInc (.name "y")])) sc = 0 := ⟨by decide, rfl⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushPayment.tryConditions_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tryConditions_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushPayment.pushConditions_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushConditions_iff

end Solidity.ElabKnotLaws.RankClosed.TryPushPayment
