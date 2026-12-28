import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment

/-!
# The loop payment that also charges a slice

`paymentV2` is `LoopPayment.payment` with a call of `#slice` charged three, as one of `#sliceCopy`
is (`charges_eq`): `SlicePayment.paymentAt` at `SlicePayment.sliced`. It is meant as the one middle
component of the final rank, on the slice route as well, where `payment` does not serve given
`SlicePayment.CopyArm` (`SlicePayment.not_slice_noRise`).

Proved here:

* `middle_stays`, `middle_drops`: `paymentAt u` behind any component `c`, at any charges `u`.
* `slice_noRise`: `LexLift.NoRise` for `SliceRequest R` and `SliceGenerated R`; `slice_middle` is the
  same behind `c`. Both assume `OutputsKeep R` and `RawOpens charges`.
* `slice_copy_stays`: the body of a slice copy, from `SlicePayment.copyBody_cost`.

The other bounds rest on hypotheses that are named, not proved. Each of the first four is the
statement of `LoopPayment` with `paymentV2` in place of `payment`. The step
`et3r-loop-payment-general-charges` proves them; `et3r-rank-closed-stmt` and
`et3r-rank-open-discharge` discharge them.

* `NestedStays` (`nested_stays`), which gives `block_stays`, `branch_stays`, `body_stays` and
  `checked_stays`.
* `UncheckedStays` (`unchecked_stays`), used as it is.
* `RequestsStays C R` (`requests_stays`), which gives `generated_stays`, `power_stays`, `own_stays`.
* `LoopDrops C` (`loop_drops`), which gives `loop_field`.
* `OutputsKeep R`, `PassesKeep C sc Γ s`: `LoopPayment.OutputsKeep` and `LoopCodings.PassesKeep` at
  the new charges. `et3r-rank-open-discharge` and `et3r-rank-closed-stmt` discharge them.
* `SlicePayment.RawOpens charges`: `et3r-slice-open-production-total` proves it and
  `et3r-rank-closed-builtin-routes` discharges it.

No final potential is defined, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.LoopPaymentV2
open Semantics ElabV2 ElabAgree StmtDecreases HoistCallTailDecreases RankPotential
open LoopCodings StatementLexLift ElabLoopMeasure
open LoopPayment (hoistWeights)
open SlicePayment (cost paymentAt sliced RawOpens)
open HoistBuiltinDecreases (SliceRequest SliceGenerated elementCopy_shape)

/-! ## The component -/

/-- The charges of calls: those of `LoopPayment.hoistWeights`, but a slice costs what its copy does. -/
abbrev charges : String → Nat := sliced hoistWeights.call

/-- **The component**, at each kind of call. -/
abbrev paymentV2 : Call → ElabScope → Nat := paymentAt charges

/-- Three for a slice and for its copy, and nothing for any other call. -/
theorem charges_eq (f : String) :
    charges f = if f = "#slice" ∨ f = "#sliceCopy" then 3 else 0 := by
  by_cases h : f = "#slice" <;> simp [charges, sliced, hoistWeights, h]

/-! ## Behind another component -/

section Middle
variable {α : Type} [WellFoundedRelation α] {c : Call → ElabScope → α} {u : String → Nat}
  {i : Call} {sc : ElabScope} {m : α} {n : Nat}

/-- Behind a component `c` that does not rise, `paymentAt u` need not rise either. -/
theorem middle_stays (first : Stays c i sc m) (second : Stays (paymentAt u) i sc n) :
    Stays (pair c (paymentAt u)) i sc (m, n) := by
  rcases second with second | second
  · exact .inl (rel_iff.mpr (.of_stays first second))
  · exact first.imp (fun first => rel_iff.mpr (.first first))
      fun first => by simp only [pair, first, second]

/-- Behind a component `c` that does not rise, a drop of `paymentAt u` is enough. -/
theorem middle_drops (first : Stays c i sc m) (second : paymentAt u i sc < n) :
    WellFoundedRelation.rel (pair c (paymentAt u) i sc) (m, n) :=
  rel_iff.mpr (.of_stays first second)

end Middle

/-! ## The named hypotheses -/

section Hypotheses
variable (C : Contract) (R : RawExpr → RawExpr → Prop)

/-- `LoopPayment.OutputsKeep` at the new charges: a hoisted value costs no more than its source. -/
def OutputsKeep : Prop := ∀ a a', R a a' → cost charges a' ≤ cost charges a

/-- `LoopCodings.PassesKeep` at the new charges: the passes before loop lowering do not raise the
largest charge in `s`. -/
abbrev PassesKeep (sc : ElabScope) (Γ : ECtx) (s : RawStmt) : Prop :=
  LoopCodings.PassesKeep C (cost charges) sc Γ s

/-- `LoopPayment.nested_stays`: from a statement to one in its blocks, at any scopes. -/
def NestedStays : Prop := ∀ (sc sc' : ElabScope) (s t : RawStmt) (b : List RawStmt),
  b ∈ s.blocks → t ∈ b → Stays paymentV2 (.stmt t) sc' (paymentV2 (.stmt s) sc)

/-- `LoopPayment.unchecked_stays`: from `unchecked { … }` to its rewritten statements. -/
def UncheckedStays : Prop := ∀ (ss body : List RawStmt) (sc : ElabScope),
  uncheckStmts ss = .ok body → ∀ t ∈ body,
    Stays paymentV2 (.stmt t) {sc with unchecked := true, top := false}
      (paymentV2 (.stmt (.unchecked ss)) sc)

/-- `LoopPayment.requests_stays`: every request in `Requests`, at any scopes. -/
def RequestsStays : Prop := OutputsKeep R → ∀ (sc sc' : ElabScope) (e : RawExpr) (i : Call),
  Requests C R e i → Stays paymentV2 i sc' (paymentV2 (.hoist e) sc)

/-- `LoopPayment.loop_drops`: from a source loop to every statement it is lowered to. -/
def LoopDrops [FreshNames] : Prop :=
  ∀ (sc : ElabScope) (Γ : ECtx) (s s' : RawStmt) (ss : List RawStmt), sourceLoop s = true →
    PassesKeep C sc Γ s → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, WellFoundedRelation.rel (paymentV2 (.stmt t) sc) (paymentV2 (.stmt s) sc)

end Hypotheses

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc sc' : ElabScope}

/-! ## Nested statements -/

/-- From a block to its statements. -/
theorem block_stays (nested : NestedStays) (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss,
    Stays paymentV2 (.stmt t) {sc with top := false} (paymentV2 (.stmt (.block ss)) sc) :=
  fun _ => nested _ _ (.block ss) _ _ (.head _)

/-- From a conditional to the statements of its branches. -/
theorem branch_stays (nested : NestedStays) (c : RawExpr) (t e : List RawStmt) (sc : ElabScope) :
    ∀ s, s ∈ t ∨ s ∈ e →
      Stays paymentV2 (.stmt s) {sc with top := false} (paymentV2 (.stmt (.ite c t e)) sc) :=
  fun _ hs => hs.elim (nested _ _ (.ite c t e) _ _ (.head _))
    (nested _ _ (.ite c t e) _ _ (.tail _ (.head _)))

/-- From a lowered loop to the statements of its body. -/
theorem body_stays (nested : NestedStays) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt)
    (sc : ElabScope) : ∀ t ∈ ss,
      Stays paymentV2 (.stmt t) {sc with top := false} (paymentV2 (.stmt (.loop a c ss)) sc) :=
  fun _ => nested _ _ (.loop a c ss) _ _ (.head _)

/-- From `checked { … }` to its statements. -/
theorem checked_stays (nested : NestedStays) (o : OFMode) (ss : List RawStmt) (sc : ElabScope) :
    ∀ t ∈ ss, Stays paymentV2 (.stmt t) {sc with overflow := some o, top := false}
      (paymentV2 (.stmt (.checked o ss)) sc) :=
  fun _ => nested _ _ (.checked o ss) _ _ (.head _)

/-! ## Requests of the hoister -/

/-- Every statement that a structural node writes itself. -/
theorem generated_stays (requests : RequestsStays C R) (keep : OutputsKeep R) {e : RawExpr}
    {s : RawStmt} (h : Generated R e s) :
    Stays paymentV2 (.stmt s) sc' (paymentV2 (.hoist e) sc) :=
  requests keep _ _ _ _ (.generated h)

/-- From the hoist of a power to the statements of its block, which holds a source loop. -/
theorem power_stays (requests : RequestsStays C R) (keep : OutputsKeep R) (T : RawTy)
    (r i : String) {a b a' b' : RawExpr} (ha : Output R a a') (hb : Output R b b') :
    ∀ s ∈ powerBlock T r i a' b',
      Stays paymentV2 (.stmt s) sc' (paymentV2 (.hoist (.binop .pow a b)) sc) :=
  fun _ hs => generated_stays requests keep (.power T r i ha hb hs)

/-- From a statement to what hoisting one of its prepared expressions requests, where the passes
that lead from `s` to `s'` do not raise the maximum. -/
theorem own_stays (requests : RequestsStays C R) (keep : OutputsKeep R) {s s' : RawStmt}
    (passes : peak (cost charges) s' ≤ peak (cost charges) s) {e : RawExpr} (he : e ∈ s'.exprs)
    {i : Call} (h : Requests C R e i) : Stays paymentV2 i sc' (paymentV2 (.stmt s) sc) :=
  stays_nat_iff.mpr <| Nat.le_trans (stays_nat_iff.mp (requests keep sc _ _ _ h)) <|
    Nat.le_trans ((peak_le.mp passes).1 e he) (Nat.le_add_right _ _)

/-! ## The slice route -/

/-- **`paymentV2` does not rise on the slice route**, if outputs keep the charges and no opening of
a raw slice costs more than the slice. This is the condition of `LexLift.pair_bounds_of_noRise`. -/
theorem slice_noRise (keep : OutputsKeep R) (raw : RawOpens charges) :
    LexLift.NoRise (SliceRequest R) (SliceGenerated R) paymentV2 :=
  SlicePayment.sliced_noRise raw keep

/-- **The slice route behind a component `c`** that does not rise there. -/
theorem slice_middle {α : Type} [WellFoundedRelation α] {c : Call → ElabScope → α}
    (keep : OutputsKeep R) (raw : RawOpens charges) :
    (∀ sc e a, SliceRequest R e a → Stays c (.hoist a) sc (c (.hoist e) sc) →
      Stays (pair c paymentV2) (.hoist a) sc (pair c paymentV2 (.hoist e) sc)) ∧
    ∀ sc e s, SliceGenerated R e s → Stays c (.stmt s) sc (c (.hoist e) sc) →
      Stays (pair c paymentV2) (.stmt s) sc (pair c paymentV2 (.hoist e) sc) :=
  have low := slice_noRise keep raw
  ⟨fun sc e a h first => middle_stays first (stays_nat_iff.mpr (low.request sc e a h)),
    fun sc e s h first => middle_stays first (stays_nat_iff.mpr (low.statement sc e s h))⟩

variable [FreshNames]

/-- **The hoist of a slice copy**: no statement of its body is charged more than the call. The
statements `pre` that open the slice are not covered. -/
theorem slice_copy_stays {t : String} {view : RawExpr} {v : SliceView}
    {pre : List RawStmt} (opened : inlineSliceOpen t view = .ok (v, pre)) (T : RawTy)
    (L j r : String) (E : Ty) (ws : List (String × Nat)) {scope : ElabScope} {st st' : ECtx × Nat}
    {m m' : CallMemo} {copy : List RawStmt}
    (run : sliceElementCopy E ws (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) scope st m = .ok ((copy, st'), m')) :
    ∀ s ∈ sliceCopyBody v T L j r copy,
      Stays paymentV2 (.stmt s) sc' (paymentV2 (.hoist (.call "#sliceCopy" [view])) sc) :=
  fun s hs => stays_nat_iff.mpr <| by
    have low := SlicePayment.copyBody_cost (u := charges) opened T L j r
      (elementCopy_shape E ws _ _ _ _ _ _ _ _ run) s hs
    have call : cost charges (.call "#sliceCopy" [view]) = 3 + max (cost charges view) 0 := rfl
    simp only [paymentAt, call]
    omega

/-! ## Loop lowering -/

/-- **The field `loop` of `StmtBounds`** with `paymentV2` between a component `c` that does not rise
at the loop and any last part `q`, the landed potential included. -/
theorem loop_field {α : Type} [WellFoundedRelation α] {c : Call → ElabScope → α}
    (drops : LoopDrops C) (q : Call → ElabScope → Nat) (s s' : RawStmt) (Γ : ECtx)
    (sc : ElabScope) (ss : List RawStmt) (keep : PassesKeep C sc Γ s)
    (first : LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, Stays c (.stmt t) sc (c (.stmt s) sc)) :
    sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss → ∀ t ∈ ss,
      WellFoundedRelation.rel (pair (pair c paymentV2) q (.stmt t) sc)
        (pair (pair c paymentV2) q (.stmt s) sc) :=
  StatementLexLift.Stmt.loop s s' Γ sc ss fun source prep low t ht =>
    .first (middle_drops (first prep low t ht) (drops sc Γ s s' ss source keep prep low t ht))

/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentV2.middle_stays' depends on
  axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms middle_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentV2.middle_drops' depends on
  axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms middle_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentV2.own_stays' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentV2.slice_noRise' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentV2.slice_middle' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_middle
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentV2.slice_copy_stays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_copy_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentV2.loop_field' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_field

end Solidity.ElabKnotLaws.RankClosed.LoopPaymentV2
