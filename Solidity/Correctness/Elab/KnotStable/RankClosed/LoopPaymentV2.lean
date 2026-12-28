import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentCharges

/-!
# The loop payment that also charges a slice

`paymentV2` is `LoopPayment.payment` with a call of `#slice` charged three, as one of `#sliceCopy`
is (`charges_eq`): `SlicePayment.paymentAt` at `SlicePayment.sliced`. It is meant as the one middle
component of the final rank, on the slice route as well, where `payment` does not serve given
`SlicePayment.CopyArm` (`SlicePayment.not_slice_noRise`).

* These bounds of `LoopPayment` are proved for it, as the theorems of `LoopPaymentCharges` at
  `charges`, whose conditions `LoopPaymentCharges.charges_sliced` meets: `nested_stays` with
  `block_stays`, `branch_stays`, `body_stays` and `checked_stays`; `unchecked_stays`; `power_stays`,
  `generated_stays`, `requests_stays`, `own_stays`; `slice_copy_stays`; `middle_stays`,
  `middle_drops`; `loop_drops`, `loop_field`.
* The two comparisons at the raw `.pushOpAssign`, `LoopPayment.push_power_raises` and
  `LoopPayment.push_other_stays`, have no form here.
* `slice_noRise`: `LexLift.NoRise` for `SliceRequest R` and `SliceGenerated R`; `slice_middle` is the
  same behind another component.

Three hypotheses are named and not discharged here:

* `OutputsKeep R`, `LoopPayment.OutputsKeep` at the new charges: `power_stays`, `generated_stays`,
  `requests_stays`, `own_stays` and the slice route use it. It depends on the final `R`, which
  `et3r-rank-open-discharge` chooses; `OutputsPaymentCharges.Kept.keep` proves it for `Kept C`.
* `PassesKeep C sc Γ s`, `LoopCodings.PassesKeep` at the new charges: `loop_drops` and `loop_field`
  use it. `PassPaymentCharges.sliced_keep` proves it at every statement.
* `SlicePayment.RawOpens charges`, for the slice route only. It ranges over every raw view, also
  where a `#slice` has not three arguments. There the same bound is false for the total opening
  (`SliceOpenBoundsV2.not_sliced_opens`); for the production one it is neither proved nor refuted.

No final potential is defined, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.LoopPaymentV2
open Semantics ElabV2 ElabAgree StmtDecreases HoistCallTailDecreases RankPotential
open LoopCodings StatementLexLift ElabLoopMeasure
open LoopPayment (hoistWeights)
open LoopPaymentCharges (charges_sliced)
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

/-- A hoisted value costs no more than its source. Assumed where it is used, not proved. -/
abbrev OutputsKeep (R : RawExpr → RawExpr → Prop) : Prop := LoopPaymentCharges.OutputsKeep charges R

/-- The passes before loop lowering do not raise the largest charge in `s`. Assumed where it is
used, not proved. -/
abbrev PassesKeep [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) (s : RawStmt) : Prop :=
  LoopPaymentCharges.PassesKeep charges C sc Γ s

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc sc' : ElabScope}

/-! ## Nested statements -/

/-- From a statement to one in its blocks, at any scopes. -/
theorem nested_stays {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    Stays paymentV2 (.stmt t) sc' (paymentV2 (.stmt s) sc) :=
  LoopPaymentCharges.nested_stays hb ht

/-- From a block to its statements. -/
theorem block_stays (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss,
    Stays paymentV2 (.stmt t) {sc with top := false} (paymentV2 (.stmt (.block ss)) sc) :=
  LoopPaymentCharges.block_stays ss sc

/-- From a conditional to the statements of its branches. -/
theorem branch_stays (c : RawExpr) (t e : List RawStmt) (sc : ElabScope) : ∀ s, s ∈ t ∨ s ∈ e →
    Stays paymentV2 (.stmt s) {sc with top := false} (paymentV2 (.stmt (.ite c t e)) sc) :=
  LoopPaymentCharges.branch_stays c t e sc

/-- From a lowered loop to the statements of its body. -/
theorem body_stays (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss,
    Stays paymentV2 (.stmt t) {sc with top := false} (paymentV2 (.stmt (.loop a c ss)) sc) :=
  LoopPaymentCharges.body_stays a c ss sc

/-- From `checked { … }` to its statements. -/
theorem checked_stays (o : OFMode) (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss,
    Stays paymentV2 (.stmt t) {sc with overflow := some o, top := false}
      (paymentV2 (.stmt (.checked o ss)) sc) :=
  LoopPaymentCharges.checked_stays o ss sc

/-- From `unchecked { … }` to its rewritten statements. -/
theorem unchecked_stays (ss body : List RawStmt) (sc : ElabScope) (h : uncheckStmts ss = .ok body) :
    ∀ t ∈ body, Stays paymentV2 (.stmt t) {sc with unchecked := true, top := false}
      (paymentV2 (.stmt (.unchecked ss)) sc) :=
  LoopPaymentCharges.unchecked_stays ss body sc h

/-! ## Requests of the hoister -/

/-- From the hoist of a power to the statements of its block, which holds a source loop. -/
theorem power_stays (keep : OutputsKeep R) (T : RawTy) (r i : String) {a b a' b' : RawExpr}
    (ha : Output R a a') (hb : Output R b b') : ∀ s ∈ powerBlock T r i a' b',
      Stays paymentV2 (.stmt s) sc' (paymentV2 (.hoist (.binop .pow a b)) sc) :=
  LoopPaymentCharges.power_stays charges_sliced.literal keep T r i ha hb

/-- Every statement that a structural node writes itself. -/
theorem generated_stays (keep : OutputsKeep R) {e : RawExpr} {s : RawStmt} (h : Generated R e s) :
    Stays paymentV2 (.stmt s) sc' (paymentV2 (.hoist e) sc) :=
  LoopPaymentCharges.generated_stays charges_sliced.literal keep h

/-- Every request in `Requests`, at any scopes. -/
theorem requests_stays (keep : OutputsKeep R) {e : RawExpr} {i : Call} (h : Requests C R e i) :
    Stays paymentV2 i sc' (paymentV2 (.hoist e) sc) :=
  LoopPaymentCharges.requests_stays charges_sliced.literal keep h

/-- From a statement to what hoisting one of its prepared expressions requests, where the passes
that lead from `s` to `s'` do not raise the maximum. -/
theorem own_stays (keep : OutputsKeep R) {s s' : RawStmt}
    (passes : peak (cost charges) s' ≤ peak (cost charges) s) {e : RawExpr} (he : e ∈ s'.exprs)
    {i : Call} (h : Requests C R e i) : Stays paymentV2 i sc' (paymentV2 (.stmt s) sc) :=
  LoopPaymentCharges.own_stays charges_sliced.literal keep passes he h

/-! ## Behind another component -/

section Middle
variable {α : Type} [WellFoundedRelation α] {c : Call → ElabScope → α} {i : Call} {m : α} {n : Nat}

/-- Behind a component `c` that does not rise, `paymentV2` need not rise either. -/
theorem middle_stays (first : Stays c i sc m) (second : Stays paymentV2 i sc n) :
    Stays (pair c paymentV2) i sc (m, n) :=
  LoopPaymentCharges.middle_stays first second

/-- Behind a component `c` that does not rise, a drop of `paymentV2` is enough. -/
theorem middle_drops (first : Stays c i sc m) (second : paymentV2 i sc < n) :
    WellFoundedRelation.rel (pair c paymentV2 i sc) (m, n) :=
  LoopPaymentCharges.middle_drops first second

/-! ## The slice route -/

/-- **`paymentV2` does not rise on the slice route**, if outputs keep the charges and no opening of
a raw slice costs more than the slice. This is the condition of `LexLift.pair_bounds_of_noRise`. -/
theorem slice_noRise (keep : OutputsKeep R) (raw : RawOpens charges) :
    LexLift.NoRise (SliceRequest R) (SliceGenerated R) paymentV2 :=
  SlicePayment.sliced_noRise raw keep

/-- **The slice route behind a component `c`** that does not rise there. -/
theorem slice_middle (keep : OutputsKeep R) (raw : RawOpens charges) :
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
  LoopPaymentCharges.slice_copy_stays charges_sliced.copy opened T L j r
    (elementCopy_shape E ws _ _ _ _ _ _ _ _ run)

/-! ## Loop lowering -/

/-- **The payment drops** from a source loop to every statement that its prepared form is lowered
to, if the passes keep the maximum. -/
theorem loop_drops {Γ : ECtx} {s s' : RawStmt} {ss : List RawStmt} (source : sourceLoop s = true)
    (keep : PassesKeep C sc Γ s) (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) :
    ∀ t ∈ ss, WellFoundedRelation.rel (paymentV2 (.stmt t) sc) (paymentV2 (.stmt s) sc) :=
  LoopPaymentCharges.loop_drops source keep prep low

/-- **The field `loop` of `StmtBounds`** with `paymentV2` between a component `c` that does not rise
at the loop and any last part `q`, the landed potential included. -/
theorem loop_field (q : Call → ElabScope → Nat) (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope)
    (ss : List RawStmt) (keep : PassesKeep C sc Γ s)
    (first : LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, Stays c (.stmt t) sc (c (.stmt s) sc)) :
    sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss → ∀ t ∈ ss,
      WellFoundedRelation.rel (pair (pair c paymentV2) q (.stmt t) sc)
        (pair (pair c paymentV2) q (.stmt s) sc) :=
  LoopPaymentCharges.loop_field q s s' Γ sc ss keep first

end Middle

/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentV2.requests_stays' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requests_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentV2.unchecked_stays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked_stays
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
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_field

end Solidity.ElabKnotLaws.RankClosed.LoopPaymentV2
