import Solidity.Correctness.Elab.KnotStable.RankClosed.ReceiverPush
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementCasesV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.Try
import Solidity.Correctness.Elab.KnotStable.ReceiverPushDecreasesV2

/-!
# The statement families `tryCall` and `receiverPush` at a pair

`tryCall` and `receiverPush` prove the fields of the same names of
`StatementCasesV2.StatementFamilies C (pair d (potential C))`, for every contract `C` and every
first component `d` in a type with a well-founded relation. Both are **conditional**:

* on `d`: `TryConditions` and `PushConditions`, at every entry. Where the landed `potential` is
  shown to drop, `d` only `Stays` (it drops or is equal). Elsewhere the request must `Falls`: `d`
  drops, or `d` is equal and `potential` drops at this request after all. `tryConditions_iff` and
  `pushConditions_iff`: given `sub`, the conditions are the landed bounds at the pair, no more.
* `outputs`: the hoisted values of the measured knot lie in `R`. The step
  `et3r-rank-open-discharge` discharges it from the result of `et3r-hoist-outputs-within`.
* `sub`: `R` is `Within C` or finer, because the landed inequalities are proved at `Within C`.

The step `et3r-rank-closed-stmt` discharges the conditions on `d` at the final potential, from
`RankClosed/TryPushCodings.lean` (step `et3r-rank-closed-try-push-codings`) where it applies.

`marks` meets both conditions at every entry, so they are consistent; it looks at these two
statement forms only and is not the final first component. No final potential is defined here, no
other field is proved, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TryPushFamilies
open Semantics ElabV2 ElabAgree RankPotential StatementLexLift
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.TryDecreases (SimpleRaw DecodeCheck TryBoundsV2 tryCallV2)
open ElabAgree.ReceiverPushDecreases (pushOn getterCall hoistedFirst Received)
open ElabAgree.ReceiverPushDecreasesV2 (ReceiverPushBoundsV2 receiverPushV2)
open ElabAgree.HoistBuiltinDecreases (OutputsWithin)
open ElabAgree.HoistCallTailDecreases (Requests Generated)
open RankPotential.ReceiverPush (PushPaid)
open StatementCasesV2 (Always)

variable {α : Type} [WellFoundedRelation α]

section Conditions
variable [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (d : Call → ElabScope → α)

/-- **What `d` owes one `try` entry**, whose own values are `m` for `d` and `n` for `potential C`.
The fields named `…Raised` and `…Unpaid` are the requests at which `potential` is not shown to
drop; each names the landed counterexample. -/
structure TryConditions (e : RawExpr) (g : String) (args : List RawExpr)
    (rets : List (RawTy × String)) (ok err : List RawStmt) (code : Option String)
    (pnc other : List RawStmt) (sc : ElabScope) (m : α) (n : Nat) : Prop where
  /-- Requests of a prepared operand that costs less than the statement, as every operand does
  that the passes make no costlier than a written one (`Try.operand_kept`). -/
  operand : ∀ s' Γ, Prepared C sc Γ (.tryCall e g args rets ok err code pnc other) s' →
    ∀ a ∈ s'.exprs, potential C (.hoist a) sc < n → ∀ i, Requests C R a i → Stays d i sc m
  /-- Requests of an operand that the passes raise to the statement's cost or above.
  **Obstruction**: `try r.g(x[y]) {} catch {}` with `x` a `bytes32` (`Try.operand_fails`). -/
  operandRaised : ∀ s' Γ, Prepared C sc Γ (.tryCall e g args rets ok err code pnc other) s' →
    ∀ a ∈ s'.exprs, ¬ potential C (.hoist a) sc < n → ∀ i, Requests C R a i →
      Falls d (potential C) i sc m n
  /-- The attempted self call, where the statement has room for it; `Try.attemptRoom_ordinary`
  says when it has. -/
  attempt : Try.AttemptRoom C sc g args n → sc.funs.any (·.1 == g) = true →
    fnExternalEntry C g = true → ∀ raw targets, raw.length = args.length →
      (∀ a ∈ raw, SimpleRaw a) → Stays d (.callRet g raw none 256 targets false false true) sc m
  /-- The attempted self call without that room.
  **Obstruction**: `try this.g(1) {} catch {}` with `g` external (`Try.attempt_fails`). -/
  attemptUnpaid : ¬ Try.AttemptRoom C sc g args n → sc.funs.any (·.1 == g) = true →
    fnExternalEntry C g = true → ∀ raw targets, raw.length = args.length →
      (∀ a ∈ raw, SimpleRaw a) →
        Falls d (potential C) (.callRet g raw none 256 targets false false true) sc m n
  /-- The generated decode checks, where the statement has room for them. -/
  check : Try.CheckRoom C sc rets n → ∀ t, DecodeCheck rets t → Stays d (.stmt t) sc m
  /-- The generated decode checks without that room.
  **Obstruction**: `try this.g() returns (T x) {} catch {}` (`Try.check_fails`). -/
  checkUnpaid : ¬ Try.CheckRoom C sc rets n → ∀ t, DecodeCheck rets t →
    Falls d (potential C) (.stmt t) sc m n
  /-- The success block, and a `Panic` clause that binds no data (`Try.own_field`). -/
  own : ∀ t, t ∈ ok ∨ (RawStmt.catchBinder? pnc).1 = none ∧ t ∈ pnc → Stays d (.stmt t) sc m
  /-- The clauses, below the top (`Try.clause_field`). -/
  clause : ∀ t, t ∈ err ∨ t ∈ pnc ∨ t ∈ other → Stays d (.stmt t) {sc with top := false} m
  /-- A clause's data binder as a bare declaration (`Try.binder_field`). -/
  binder : ∀ T x k, .declMemory T x (some (.name k)) ∈ err ++ pnc ++ other →
    Stays d (.stmt (.declMemory T x none)) {sc with top := false} m

/-- What production requests of the push that the passes leave as `r.push(b);`, but for the late
copy: the fields `first`, `getter` and `pushed` of `ReceiverPushBoundsV2`. -/
inductive PushRequest (r b : RawExpr) : Call → Prop
  /-- Hoisted before the final arm. -/
  | first {e i} : e ∈ hoistedFirst b r → Requests C R e i → PushRequest r b i
  /-- The getter call, at its hoisted arguments. -/
  | getter {g as b'} : Received R b r g as b' → PushRequest r b (getterCall g as)
  /-- The pushed argument, hoisted after the getter call. -/
  | pushed {g as b' i} : Received R b r g as b' → Requests C R b' i → PushRequest r b i

/-- **What `d` owes one receiver push** `f(args).push(a);`, whose own values are `m` for `d` and
`n` for `potential C`. -/
structure PushConditions (f : String) (args : List RawExpr) (a : RawExpr) (sc : ElabScope)
    (m : α) (n : Nat) : Prop where
  /-- The late copy of a storage argument (`ReceiverPush.late_lt`). -/
  late : ∀ T y x, Stays d (.stmt (.declMemory T y (some (.name x)))) sc m
  /-- Every other request, where `potential` pays for what the passes leave
  (`ReceiverPush.first_lt`, `getter_lt`, `pushed_lt`). -/
  paid : ∀ Γ r b, Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
    PushPaid C sc n b r → ∀ i, PushRequest C R r b i → Stays d i sc m
  /-- Every other request, where `PushPaid` does not hold. **Obstructions**:
  * the passes raise an argument of the getter (`ReceiverPush.getter_fails`, which also refutes
    `first` for a getter named `f`);
  * they raise the pushed argument (`ReceiverPush.pushed_fails`);
  * the pushed argument is a call of a declared function, heavier than the statement's charge as
    written (`ReceiverPush.pushed_declared_fails`). -/
  unpaid : ∀ Γ r b, Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
    ¬ PushPaid C sc n b r → ∀ i, PushRequest C R r b i → Falls d (potential C) i sc m n

end Conditions

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop} {d : Call → ElabScope → α}

/-! ## `try`/`catch` -/
section Try
variable {e : RawExpr} {g : String} {args : List RawExpr} {rets : List (RawTy × String)}
  {ok err : List RawStmt} {code : Option String} {pnc other : List RawStmt} {sc : ElabScope}

/-- **The conditions are `TryBoundsV2` at the pair**, for `R` within `Within C`: they suffice, and
they ask nothing of `d` that the bounds do not. -/
theorem tryConditions_iff (sub : ∀ a a', R a a' → Within C a a') :
    let s := RawStmt.tryCall e g args rets ok err code pnc other
    TryConditions C R d e g args rets ok err code pnc other sc (d (.stmt s) sc)
        (potential C (.stmt s) sc) ↔
      TryBoundsV2 C R (pair d (potential C)) e g args rets ok err code pnc other sc
        (pair d (potential C) (.stmt s) sc) := by
  constructor
  · intro h
    refine Try.bounds (fun s' Γ prep a ha i hi => ?_) (fun declared entry raw targets len simple => ?_)
      (fun t ht => ?_) (fun t ht => .of_stays (h.own t ht) (Try.own_field t ht))
      (fun t ht => .of_stays (h.clause t ht) (Try.clause_field t ht))
      fun T x k hk => .of_stays (h.binder T x k hk) (Try.binder_field T x k hk)
    · by_cases low : potential C (.hoist a) sc <
          potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc
      · exact .of_stays (h.operand s' Γ prep a ha low i hi)
          (Nat.lt_of_le_of_lt (Try.request_le (TailLexLift.requests_mono sub hi)) low)
      · exact h.operandRaised s' Γ prep a ha low i hi
    · by_cases room : Try.AttemptRoom C sc g args
          (potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc)
      · exact .of_stays (h.attempt room declared entry raw targets len simple)
          (Try.attempt_field.mpr room declared entry raw targets len simple)
      · exact h.attemptUnpaid room declared entry raw targets len simple
    · by_cases room : Try.CheckRoom C sc rets
          (potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc)
      · exact .of_stays (h.check room t ht) (Try.check_field.mpr room t ht)
      · exact h.checkUnpaid room t ht
  · intro b
    exact
      { operand := fun s' Γ prep a ha _ i hi => (rel_iff.mp (b.operand s' Γ prep a ha i hi)).stays
        operandRaised := fun s' Γ prep a ha _ i hi => rel_iff.mp (b.operand s' Γ prep a ha i hi)
        attempt := fun _ declared entry raw targets len simple =>
          (rel_iff.mp (b.attempt declared entry raw targets len simple)).stays
        attemptUnpaid := fun _ declared entry raw targets len simple =>
          rel_iff.mp (b.attempt declared entry raw targets len simple)
        check := fun _ t ht => (rel_iff.mp (b.check t ht)).stays
        checkUnpaid := fun _ t ht => rel_iff.mp (b.check t ht)
        own := fun t ht => (rel_iff.mp (b.own t ht)).stays
        clause := fun t ht => (rel_iff.mp (b.clause t ht)).stays
        binder := fun T x k hk => (rel_iff.mp (b.binder T x k hk)).stays }
end Try

/-- **The field `tryCall` of `StatementFamilies C (pair d (potential C))`**, from the conditions
on `d` at every `try` entry. `outputs` is the fact on the measured knot that
`et3r-rank-open-discharge` discharges; the module's header names the steps for each premise. -/
theorem tryCall [DecidableRel (WellFoundedRelation.rel (α := α × Nat))]
    (sub : ∀ a a', R a a' → Within C a a')
    (conditions : ∀ e g args rets ok err code pnc other sc,
      let s := RawStmt.tryCall e g args rets ok err code pnc other
      TryConditions C R d e g args rets ok err code pnc other sc (d (.stmt s) sc)
        (potential C (.stmt s) sc))
    (outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C (pair d (potential C))) C)) :
    ∀ e g args rets ok err code pnc other,
      Always C (pair d (potential C)) (.tryCall e g args rets ok err code pnc other) :=
  fun e g args rets ok err code pnc other sc st memo =>
    tryCallV2 ((tryConditions_iff sub).mp (conditions e g args rets ok err code pnc other sc))
      outputs st memo

/-! ## The receiver push -/

omit [FreshNames] in
/-- What the final arm receives, under a coarser output relation. -/
theorem received_mono {R' : RawExpr → RawExpr → Prop} (sub : ∀ a a', R a a' → R' a a')
    {b r g as b'} (h : Received R b r g as b') : Received R' b r g as b' := by
  cases h with
  | getter same prep => exact .getter same (TailLexLift.prepared_mono sub prep)
  | value value to low => exact .value value (sub _ _ to) (sub _ _ low)

omit [FreshNames] in
/-- Where the push is paid, `potential` drops at every request but the late copy. -/
theorem request_lt (sub : ∀ a a', R a a' → Within C a a') {sc : ElabScope} {n : Nat}
    {r b : RawExpr} {i : Call} (paid : PushPaid C sc n b r) (h : PushRequest C R r b i) :
    potential C i sc < n := by
  cases h with
  | first he q => exact ReceiverPush.first_lt paid he (TailLexLift.requests_mono sub q)
  | getter received => exact ReceiverPush.getter_lt paid (received_mono sub received)
  | pushed received q =>
    exact ReceiverPush.pushed_lt paid (received_mono sub received) (TailLexLift.requests_mono sub q)

/-- The call `i` falls below the statement `s` in the same scope, at `pair d (potential C)`. -/
private abbrev FallsBelow (C : Contract) (d : Call → ElabScope → α) (i : Call) (s : RawStmt)
    (sc : ElabScope) : Prop :=
  Falls d (potential C) i sc (d (.stmt s) sc) (potential C (.stmt s) sc)

/-- **The conditions are `ReceiverPushBoundsV2` at the pair**, for `R` within `Within C`: they
suffice, and they ask nothing of `d` that the bounds do not. -/
theorem pushConditions_iff (sub : ∀ a a', R a a' → Within C a a') :
    (∀ f args a sc, let s := pushOn (.call f args) a
      PushConditions C R d f args a sc (d (.stmt s) sc) (potential C (.stmt s) sc)) ↔
      ReceiverPushBoundsV2 C R (pair d (potential C)) := by
  constructor
  · intro h
    have all (f args a sc Γ r b) (prep : Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b)) (i)
        (q : PushRequest C R r b i) : FallsBelow C d i (pushOn (.call f args) a) sc := by
      by_cases paid : PushPaid C sc (potential C (.stmt (pushOn (.call f args) a)) sc) b r
      · exact .of_stays ((h f args a sc).paid Γ r b prep paid i q) (request_lt sub paid q)
      · exact (h f args a sc).unpaid Γ r b prep paid i q
    exact
      { first := fun f args a sc Γ r b => ReceiverPush.first f args a sc Γ r b
          fun prep e he i q => all f args a sc Γ r b prep i (.first he q)
        late := fun f args a sc => ReceiverPush.late f args a sc fun T y x =>
          .of_stays ((h f args a sc).late T y x) (ReceiverPush.late_lt T y x _ a)
        getter := fun f args a sc Γ r b g as b' => ReceiverPush.getter f args a sc Γ r b g as b'
          fun prep received => all f args a sc Γ r b prep _ (.getter received)
        pushed := fun f args a sc Γ r b g as b' => ReceiverPush.pushed f args a sc Γ r b g as b'
          fun prep received i q => all f args a sc Γ r b prep i (.pushed received q) }
  · intro b f args a sc
    have all (Γ r x) (prep : Prepared C sc Γ (pushOn (.call f args) a) (pushOn r x)) (i)
        (q : PushRequest C R r x i) : FallsBelow C d i (pushOn (.call f args) a) sc := by
      cases q with
      | first he q => exact rel_iff.mp (b.first f args a sc Γ r x prep _ he i q)
      | getter received => exact rel_iff.mp (b.getter f args a sc Γ r x _ _ _ prep received)
      | pushed received q => exact rel_iff.mp (b.pushed f args a sc Γ r x _ _ _ prep received i q)
    exact ⟨fun T y x => (rel_iff.mp (b.late f args a sc T y x)).stays,
      fun Γ r x prep _ i q => (all Γ r x prep i q).stays, fun Γ r x prep _ => all Γ r x prep⟩

/-- **The field `receiverPush` of `StatementFamilies C (pair d (potential C))`**, from the
conditions on `d` at every receiver push. `outputs` is the fact on the measured knot that
`et3r-rank-open-discharge` discharges; the module's header names the steps for each premise. -/
theorem receiverPush [DecidableRel (WellFoundedRelation.rel (α := α × Nat))]
    (sub : ∀ a a', R a a' → Within C a a')
    (conditions : ∀ f args a sc, let s := pushOn (.call f args) a
      PushConditions C R d f args a sc (d (.stmt s) sc) (potential C (.stmt s) sc))
    (outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C (pair d (potential C))) C)) :
    ∀ f args a, Always C (pair d (potential C)) (.call (.field (.call f args) "push") [a]) :=
  fun f args a sc st memo =>
    receiverPushV2 ((pushConditions_iff sub).mp conditions) outputs f args a sc st memo

/-! ## The conditions are consistent -/

/-- One at a `try` and at a call statement, zero at every other request. -/
def marks (i : Call) (_ : ElabScope) : Nat :=
  match i with | .stmt (.tryCall ..) | .stmt (.call ..) => 1 | _ => 0

omit [FreshNames] in
private theorem marks_le (i : Call) (sc : ElabScope) : marks i sc ≤ 1 := by
  unfold marks; split <;> decide

omit [FreshNames] in
/-- Hoisting requests neither a `try` nor a call statement. -/
private theorem marks_request {e : RawExpr} {i : Call} (h : Requests C R e i) (sc : ElabScope) :
    marks i sc = 0 := by
  induction h with
  | call | named => rfl
  | operand _ _ ih => exact ih
  | generated g =>
    cases g with
    | power _ _ _ _ _ hs | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
      simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> rfl
    | assign | opAssign => rfl

/-- **`marks` meets the conditions at every `try` entry**, whatever `R` admits. -/
theorem marks_try (e g args rets ok err code pnc other sc) (n : Nat) :
    TryConditions C R marks e g args rets ok err code pnc other sc 1 n where
  operand _ _ _ _ _ _ _ hi := stays_nat_iff.mpr (marks_le ..)
  operandRaised _ _ _ _ _ _ _ hi := .first (by rw [marks_request hi]; exact Nat.one_pos)
  attempt _ _ _ _ _ _ _ := stays_nat_iff.mpr (marks_le ..)
  attemptUnpaid _ _ _ _ _ _ _ := .first Nat.one_pos
  check _ _ _ := stays_nat_iff.mpr (marks_le ..)
  checkUnpaid _ _ ht := .first (by cases ht <;> exact Nat.one_pos)
  own _ _ := stays_nat_iff.mpr (marks_le ..)
  clause _ _ := stays_nat_iff.mpr (marks_le ..)
  binder _ _ _ _ := stays_nat_iff.mpr (marks_le ..)

/-- **`marks` meets the conditions at every receiver push**, whatever `R` admits. -/
theorem marks_push (f args a sc) (n : Nat) : PushConditions C R marks f args a sc 1 n where
  late _ _ _ := stays_nat_iff.mpr (marks_le ..)
  paid _ _ _ _ _ _ _ := stays_nat_iff.mpr (marks_le ..)
  unpaid _ _ _ _ _ _ q := .first (by
    cases q with
    | first _ q | pushed _ q => rw [marks_request q]; exact Nat.one_pos
    | getter => exact Nat.one_pos)

/-- Both fields at `marks` and `Within C`, where the landed `outputsWithin_knotWith` gives
`outputs`: no premise is left, so the premises of the two theorems hold together. -/
example (C : Contract) :
    (∀ e g args rets ok err code pnc other, Always C (pair marks (potential C))
      (.tryCall e g args rets ok err code pnc other)) ∧
    ∀ f args a, Always C (pair marks (potential C)) (.call (.field (.call f args) "push") [a]) :=
  ⟨tryCall (fun _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ => marks_try ..) (outputsWithin_knotWith _ C),
    receiverPush (fun _ _ h => h) (fun _ _ _ _ => marks_push ..) (outputsWithin_knotWith _ C)⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushFamilies.tryCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tryCall
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TryPushFamilies.receiverPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms receiverPush

end Solidity.ElabKnotLaws.RankClosed.TryPushFamilies
