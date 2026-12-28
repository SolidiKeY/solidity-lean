import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementCodings
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.AnyHoist

/-!
# Own expressions, loop clauses and generated reverts at any charges of calls

`SlicePayment.paymentAt u` is the payment with a call of `f` charged `u f`. It does not rise
(`StatementLexLift.Stays`) from a statement to what the statement's own expressions request, nor to
the statements that its reason or data arm writes:

* `clause_stays`, `own_stays`, `message_stays`, `reason_stays`: at the sites of the fields
  `clause`, `own`, `message` and `reason` of `StmtDecreases.StmtBoundsV2`, for every `u`.
* `data_stays`, `held_stays`, `read_stays`: at the holder of a hoisted value and at the revert that
  reads it, the fields `data`, `held` and `read` of `StmtDecreases.HoistBounds`, for every `u`.
* `hoisted_stays`, `loopHoisted_stays`: at every `HoistCallTailDecreases.Requests` of an own
  expression, as in `HoistBounds.own`, and of a loop's condition or clause, as in
  `StmtDecreases.anyLoop`, without `quiet`. The one condition on `u` is `u bytesLitName = 0`.

`FieldStays` and `HoistStays` collect these sites for any component of a rank. `FieldStays.pair` and
`HoistStays.pair` put a component `c` that stays there before the payment; `fieldStays_codings` shows
that the landed count of encoder and decoder calls is such a `c` for the four fields. `clause`,
`own`, `message` and `reason` are then the four fields in the order of `pair (pair c (paymentAt u)) q`,
each from the strict drop of `q` at the same site. `sliced_stays` and `sliced_hoistStays` are the
instances at `sliced hoistWeights.call`, where the condition on `u` holds.

**Hypotheses, and the plan step that proves each:**

* `passes`, `StatementCodings.PassesKeep C (cost u)`: the passes raise no own expression above the
  maximum. It follows from the same for `peak` (`passes_of_peak`): `et3r-pass-payment-any-charge`.
* `keep`: a hoisted value is charged no more than its source: `et3r-outputs-payment-any-charge`. That
  the outputs of the measured knot are within `R` is left to `et3r-rank-open-discharge`.
* `requests`, `RequestsStay u C R`: `LoopPayment.requests_stays` at the charges `u`:
  `et3r-loop-payment-general-charges`. At the landed charges it holds (`requestsStay_landed`). The
  general `own_stays` of that step is not needed.
* The component `c` and the drops of `q`: `et3r-rank-closed-stmt`.

**The last component.** At `potential C`, `message` holds (`potential_message`), and `clause` where the
passes raise no request above the loop's own expressions (`potential_clause`). The drop for `own` stays
a hypothesis at one statement: `RankPotential.own_conflict` refutes it for all statements together with
`MemberBounds`. The drop for `reason` is exactly `hoistCost C m' < max (hoistCost C c) (hoistCost C m)`
(`potential_reason_iff`). **It fails at `require(true, "")`** (`reason_fails`), where the payment does
not drop either, so the field `reason` is false at `pair (pair c (paymentAt u)) (potential C)` for every
`u` and every `c` that does not drop there, the landed count included (`reason_fails_codings`).

`Solidity.Goals.elabKernelTotal` stays open; nothing here proves it.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementOwnCharges
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases RankPotential
open HoistCallTailDecreases (Requests)
open LoopCodings (most peak most_le peak_le)
open LoopPayment (hoistWeights)
open SlicePayment (withCalls cost paymentAt sliced)
open StatementCodings (PassesKeep expr_le)
open StatementLexLift (Stays stays_nat_iff pair Falls)
open TryPushCodings (le_most asked)

variable {u : String → Nat} {n : Nat} {C : Contract} {R : RawExpr → RawExpr → Prop}
  {S : RawStmt → Prop} {sc sc' : ElabScope}

/-! ## Expressions -/

/-- What `requests` lists for an expression is charged no more than it. `StatementCodings.requests_le`
asks more: that the charge treats `**` as its wrapping form. -/
private theorem quiet_cost (e : RawExpr) : ∀ r ∈ requests C e, cost u r ≤ cost u e := by
  fun_induction requests C e <;> intro r hr
  case case1 => cases List.mem_singleton.mp hr; exact Nat.le_refl _
  case case2 f ns args =>
    cases List.mem_singleton.mp hr
    have := named_selection_potential (withCalls u) ((C.structFields f).map (·.1)) ns args
    simp only [cost, exprPotential, withCalls, hoistWeights] at *; omega
  all_goals try simp only [List.mem_append, List.not_mem_nil] at hr
  all_goals simp only [cost, exprPotential] at *; grind

/-- Conjoined clauses are charged as the costliest of them. -/
private theorem andAll_cost (es : List RawExpr) (c : RawExpr) (h : ∀ e ∈ es, cost u e ≤ n)
    (hc : cost u c ≤ n) : cost u (RawExpr.andAll es c) ≤ n := by
  induction es with
  | nil => exact hc
  | cons e es ih =>
    have head := h e (.head _)
    have tail := ih fun e he => h e (.tail _ he)
    simp only [RawExpr.andAll, List.foldr_cons, cost, exprPotential, withCalls, hoistWeights] at *
    omega

/-- **What a lowered loop hoists** is charged no more than its own expressions: conjoining the
invariants, splitting a variant's tuple and an added `true` raise nothing. -/
theorem loopHoists_cost (a : RawLoopSpec) (c : RawExpr) :
    ∀ e ∈ loopHoists a c, cost u e ≤ most (cost u) (a.exprs ++ [c]) := by
  have clauses (inv : List RawExpr) (hi : ∀ i ∈ inv, i ∈ a.inv ∨ i = .bool true) :
      ∀ e ∈ clauseHoists { a with inv }, cost u e ≤ most (cost u) (a.exprs ++ [c]) := by
    have low (i) (h : i ∈ inv) : cost u i ≤ most (cost u) (a.exprs ++ [c]) := by
      rcases hi i h with h | rfl
      · exact le_most (by simp [RawLoopSpec.exprs, h])
      · exact Nat.zero_le _
    intro e he
    simp only [clauseHoists, List.mem_append] at he
    rcases he with he | he | he
    · cases inv with
      | nil => cases he
      | cons i is =>
        cases List.mem_singleton.mp he
        refine andAll_cost _ _ (fun e he => low e (List.dropLast_subset _ he)) (low _ ?_)
        rw [List.getLast?_eq_getLast (List.cons_ne_nil i is)]
        exact List.getLast_mem _
    · split at he
      · rename_i ds dec
        exact Nat.le_trans (part_potential_le (withCalls u) (.tuple ds) e he)
          (le_most (by simp [RawLoopSpec.exprs, dec]))
      · exact le_most (by simp only [RawLoopSpec.exprs, List.mem_append]; exact .inl (.inr he))
    · exact le_most (by simp only [RawLoopSpec.exprs, List.mem_append]; exact .inl (.inl (.inr he)))
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact le_most (by simp)
  · unfold loopNormal at he
    split at he <;> exact clauses _ (by simp +contextual) e he

/-! ## The payment -/

/-- **`LoopPayment.requests_stays` at the charges `u`**: where byte literals are free and hoisted
values are charged no more than their sources, no request is charged more than its expression.
A hypothesis here, which `et3r-loop-payment-general-charges` proves at every `u`. -/
def RequestsStay (u : String → Nat) (C : Contract) (R : RawExpr → RawExpr → Prop) : Prop :=
  u bytesLitName = 0 → (∀ e a, R e a → cost u a ≤ cost u e) → ∀ e i, Requests C R e i →
    ∀ sc sc', Stays (paymentAt u) i sc' (paymentAt u (.hoist e) sc)

/-- At the landed charges it is the landed theorem. -/
theorem requestsStay_landed : RequestsStay hoistWeights.call C R := by
  intro _ keep e i h sc sc'
  rw [SlicePayment.paymentAt_landed]
  exact LoopPayment.requests_stays (sc := sc) keep h

/-- A statement pays for any call that is charged no more than its costliest expression. -/
private theorem within {i : Call} {s : RawStmt} (h : paymentAt u i sc' ≤ peak (cost u) s) :
    Stays (paymentAt u) i sc' (paymentAt u (.stmt s) sc) :=
  stays_nat_iff.mpr (Nat.le_trans h (Nat.le_add_right _ _))

section Payment
variable [FreshNames] {Γ : ECtx}

/-- That `peak` does not rise is enough for `PassesKeep`, which speaks of own expressions only. -/
theorem passes_of_peak {s : RawStmt}
    (h : ∀ s', Prepared C sc Γ s s' → peak (cost u) s' ≤ peak (cost u) s) :
    PassesKeep C (cost u) sc Γ s :=
  fun s' prep => most_le.mpr fun _ he => Nat.le_trans (expr_le he) (h s' prep)

/-- A prepared own expression is charged no more than the statement's costliest one. -/
private theorem prepared_cost {s s' : RawStmt} (passes : PassesKeep C (cost u) sc Γ s)
    (prep : Prepared C sc Γ s s') {e : RawExpr} (he : e ∈ s'.exprs) : cost u e ≤ peak (cost u) s :=
  most_le.mp (passes s' prep) e he

/-- **The sites of `StmtBoundsV2.clause`.** -/
theorem clause_stays (a a' : RawLoopSpec) (c c' : RawExpr) (ss : List RawStmt) (Γ : ECtx)
    (sc : ElabScope) (passes : PassesKeep C (cost u) sc Γ (.loop a c ss)) :
    Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
      ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
        Stays (paymentAt u) (.hoist r) sc (paymentAt u (.stmt (.loop a c ss)) sc) :=
  fun prep e he _ r hr => within (Nat.le_trans (quiet_cost e r hr)
    (Nat.le_trans (loopHoists_cost a' c' e he) (passes _ prep)))

/-- **The sites of `StmtBoundsV2.own`.** -/
theorem own_stays (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope)
    (passes : PassesKeep C (cost u) sc Γ s) : ownHoisted s = true → Prepared C sc Γ s s' →
      ∀ e ∈ s'.exprs, quiet e = true → ∀ r ∈ requests C e,
        Stays (paymentAt u) (.hoist r) sc (paymentAt u (.stmt s) sc) :=
  fun _ prep e he _ r hr => within (Nat.le_trans (quiet_cost e r hr) (prepared_cost passes prep he))

/-- **Every request of an own expression**, as in `HoistBounds.own`, for any statement. -/
theorem hoisted_stays (requests : RequestsStay u C R) (literal : u bytesLitName = 0)
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope)
    (passes : PassesKeep C (cost u) sc Γ s) : Prepared C sc Γ s s' → ∀ e ∈ s'.exprs,
      ∀ i, Requests C R e i → Stays (paymentAt u) i sc (paymentAt u (.stmt s) sc) :=
  fun prep e he i hi => within (Nat.le_trans
    (stays_nat_iff.mp (requests literal keep e i hi sc sc)) (prepared_cost passes prep he))

/-- **Every request of a loop's condition or clause**, as in `StmtDecreases.anyLoop`. -/
theorem loopHoisted_stays (requests : RequestsStay u C R) (literal : u bytesLitName = 0)
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) (a a' : RawLoopSpec) (c c' : RawExpr)
    (ss : List RawStmt) (Γ : ECtx) (sc : ElabScope)
    (passes : PassesKeep C (cost u) sc Γ (.loop a c ss)) :
    Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) → ∀ e ∈ loopHoists a' c',
      ∀ i, Requests C R e i → Stays (paymentAt u) i sc (paymentAt u (.stmt (.loop a c ss)) sc) :=
  fun prep e he i hi => within (Nat.le_trans
    (stays_nat_iff.mp (requests literal keep e i hi sc sc))
    (Nat.le_trans (loopHoists_cost a' c' e he) (passes _ prep)))

omit [FreshNames] in
/-- **The site of `StmtBoundsV2.message`**: the generated revert holds no expression. -/
theorem message_stays (c : RawExpr) (m : String) (sc : ElabScope) :
    Stays (paymentAt u) (.stmt (.revertMsg m)) {sc with top := false}
      (paymentAt u (.stmt (.requireMsg c m)) sc) := within (Nat.zero_le _)

/-- A generated statement that holds one expression, charged within the source. -/
private theorem one_cost {m : RawExpr} (h : cost u m ≤ n) :
    paymentAt u (.stmt (.revertReason m)) sc' ≤ n ∧
      ∀ T x, paymentAt u (.stmt (holder T x m)) sc' ≤ n :=
  have : max (cost u m) 0 + 0 ≤ n := by omega
  ⟨this, fun _ _ => this⟩

/-- **The site of `StmtBoundsV2.reason`.** -/
theorem reason_stays (c c' m m' : RawExpr) (Γ : ECtx) (sc : ElabScope)
    (passes : PassesKeep C (cost u) sc Γ (.requireReason c m)) :
    Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → m'.bytesLit?.isSome = true →
      Stays (paymentAt u) (.stmt (.revertReason m')) {sc with top := false}
        (paymentAt u (.stmt (.requireReason c m)) sc) :=
  fun prep _ => within (one_cost (prepared_cost passes prep (by simp [RawStmt.exprs]))).1

/-- **The site of `HoistBounds.data`**: the holder of computed revert data. -/
theorem data_stays (keep : ∀ e a, R e a → cost u a ≤ cost u e) (w : RawExpr → RawStmt)
    (form : w = .revertReason ∨ w = .revertRaw) (m m' v : RawExpr) (x : String) (Γ : ECtx)
    (sc : ElabScope) (passes : PassesKeep C (cost u) sc Γ (w m)) :
    Prepared C sc Γ (w m) (w m') → R m' v →
      Stays (paymentAt u) (.stmt (holder "bytes" x v)) sc (paymentAt u (.stmt (w m)) sc) :=
  fun prep h => within ((one_cost (Nat.le_trans (keep _ _ h) (prepared_cost passes prep
    (by rcases form with rfl | rfl <;> simp [RawStmt.exprs])))).2 _ _)

/-- **The site of `HoistBounds.held`**: the holder of a computed reason of `require`. -/
theorem held_stays (keep : ∀ e a, R e a → cost u a ≤ cost u e) (c c' m m' v : RawExpr) (x : String)
    (Γ : ECtx) (sc : ElabScope) (passes : PassesKeep C (cost u) sc Γ (.requireReason c m)) :
    Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → R m' v →
      Stays (paymentAt u) (.stmt (holder "string" x v)) sc
        (paymentAt u (.stmt (.requireReason c m)) sc) :=
  fun prep h => within ((one_cost (Nat.le_trans (keep _ _ h)
    (prepared_cost passes prep (by simp [RawStmt.exprs])))).2 _ _)

omit [FreshNames] in
/-- **The site of `HoistBounds.read`**: the generated revert that reads the holder. -/
theorem read_stays (c m : RawExpr) (x : String) (sc : ElabScope) :
    Stays (paymentAt u) (.stmt (.revertReason (.name x))) {sc with top := false}
      (paymentAt u (.stmt (.requireReason c m)) sc) := within (one_cost (Nat.zero_le _)).1

end Payment

/-! ## The sites, for any component of a rank -/

section Sites
variable [FreshNames] {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β]

/-- The component `d` drops or is equal at the sites of `clause`, `own`, `message` and `reason`. -/
structure FieldStays (C : Contract) (d : Call → ElabScope → α) : Prop where
  clause : ∀ a a' c c' ss Γ sc, Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
    ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
      Stays d (.hoist r) sc (d (.stmt (.loop a c ss)) sc)
  own : ∀ s s' Γ sc, ownHoisted s = true → Prepared C sc Γ s s' → ∀ e ∈ s'.exprs, quiet e = true →
    ∀ r ∈ requests C e, Stays d (.hoist r) sc (d (.stmt s) sc)
  message : ∀ c m sc,
    Stays d (.stmt (.revertMsg m)) {sc with top := false} (d (.stmt (.requireMsg c m)) sc)
  reason : ∀ c c' m m' Γ sc, Prepared C sc Γ (.requireReason c m) (.requireReason c' m') →
    m'.bytesLit?.isSome = true → Stays d (.stmt (.revertReason m')) {sc with top := false}
      (d (.stmt (.requireReason c m)) sc)

/-- The component `d` drops or is equal at the sites of `HoistBounds`, for the statements in `S`, and
at those of `anyLoop`. The field `own` does not ask for `hoistOnly`. -/
structure HoistStays (C : Contract) (R : RawExpr → RawExpr → Prop) (S : RawStmt → Prop)
    (d : Call → ElabScope → α) : Prop where
  own : ∀ s s' Γ sc, S s → Prepared C sc Γ s s' → ∀ e ∈ s'.exprs, ∀ i, Requests C R e i →
    Stays d i sc (d (.stmt s) sc)
  loop : ∀ a a' c c' ss Γ sc, S (.loop a c ss) → Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
    ∀ e ∈ loopHoists a' c', ∀ i, Requests C R e i → Stays d i sc (d (.stmt (.loop a c ss)) sc)
  data : ∀ w, w = RawStmt.revertReason ∨ w = RawStmt.revertRaw → ∀ m m' v x Γ sc, S (w m) →
    Prepared C sc Γ (w m) (w m') → R m' v →
      Stays d (.stmt (holder "bytes" x v)) sc (d (.stmt (w m)) sc)
  held : ∀ c c' m m' v x Γ sc, S (.requireReason c m) →
    Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → R m' v →
      Stays d (.stmt (holder "string" x v)) sc (d (.stmt (.requireReason c m)) sc)
  read : ∀ c m x sc, S (.requireReason c m) → Stays d (.stmt (.revertReason (.name x)))
    {sc with top := false} (d (.stmt (.requireReason c m)) sc)

/-- **The payment stays at the four fields**, for every `u`. -/
theorem fieldStays (passes : ∀ sc Γ s, PassesKeep C (cost u) sc Γ s) : FieldStays C (paymentAt u) where
  clause a a' c c' ss Γ sc := clause_stays a a' c c' ss Γ sc (passes ..)
  own s s' Γ sc := own_stays s s' Γ sc (passes ..)
  message := message_stays
  reason c c' m m' Γ sc := reason_stays c c' m m' Γ sc (passes ..)

/-- **The payment stays at the sites of hoisting**, where byte literals are free. -/
theorem hoistStays (requests : RequestsStay u C R) (literal : u bytesLitName = 0)
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) (passes : ∀ sc Γ s, PassesKeep C (cost u) sc Γ s) :
    HoistStays C R S (paymentAt u) where
  own s s' Γ sc _ := hoisted_stays requests literal keep s s' Γ sc (passes ..)
  loop a a' c c' ss Γ sc _ := loopHoisted_stays requests literal keep a a' c c' ss Γ sc (passes ..)
  data w form m m' v x Γ sc _ := data_stays keep w form m m' v x Γ sc (passes ..)
  held c c' m m' v x Γ sc _ := held_stays keep c c' m m' v x Γ sc (passes ..)
  read c m x sc _ := read_stays c m x sc

/-- The landed count of encoder and decoder calls stays at the four fields. -/
theorem fieldStays_codings : FieldStays C fun i sc => asked (OutputCodings.codings sc) i :=
  have R := StatementCodings.reads_codings
  have h := StatementCodings.codings_conditions
  { clause := fun a a' c c' ss Γ sc =>
      StatementCodings.clause R a a' c c' ss Γ sc (h sc) (StatementCodings.codings_kept ..)
    own := fun s s' Γ sc =>
      StatementCodings.own R s s' Γ sc (h sc) (StatementCodings.codings_kept ..)
    message := StatementCodings.message R
    reason := fun c c' m m' Γ sc =>
      StatementCodings.reason R c c' m m' Γ sc (StatementCodings.codings_kept ..) }

variable {c : Call → ElabScope → α} {d : Call → ElabScope → Nat}

omit [FreshNames] in
/-- Where both components stay, their pair does. -/
private theorem both {i : Call} {m : α} (first : Stays c i sc m) (second : Stays d i sc n) :
    Stays (pair c d) i sc (m, n) := by
  rcases second with second | second
  · exact .inl (StatementLexLift.rel_iff.mpr (.of_stays first second))
  · exact first.imp (fun first => StatementLexLift.rel_iff.mpr (.first first))
      fun first => by simp only [pair, first, second]

/-- **`c` before `d` stays at the four fields.** -/
theorem FieldStays.pair (first : FieldStays C c) (second : FieldStays C d) :
    FieldStays C (pair c d) where
  clause a a' b b' ss Γ sc prep e he hq r hr :=
    both (first.clause a a' b b' ss Γ sc prep e he hq r hr)
      (second.clause a a' b b' ss Γ sc prep e he hq r hr)
  own s s' Γ sc one prep e he hq r hr :=
    both (first.own s s' Γ sc one prep e he hq r hr) (second.own s s' Γ sc one prep e he hq r hr)
  message b m sc := both (first.message b m sc) (second.message b m sc)
  reason b b' m m' Γ sc prep lit :=
    both (first.reason b b' m m' Γ sc prep lit) (second.reason b b' m m' Γ sc prep lit)

/-- **`c` before `d` stays at the sites of hoisting.** -/
theorem HoistStays.pair (first : HoistStays C R S c) (second : HoistStays C R S d) :
    HoistStays C R S (pair c d) where
  own s s' Γ sc chosen prep e he i hi :=
    both (first.own s s' Γ sc chosen prep e he i hi) (second.own s s' Γ sc chosen prep e he i hi)
  loop a a' b b' ss Γ sc chosen prep e he i hi :=
    both (first.loop a a' b b' ss Γ sc chosen prep e he i hi)
      (second.loop a a' b b' ss Γ sc chosen prep e he i hi)
  data w form m m' v x Γ sc chosen prep h :=
    both (first.data w form m m' v x Γ sc chosen prep h)
      (second.data w form m m' v x Γ sc chosen prep h)
  held b b' m m' v x Γ sc chosen prep h :=
    both (first.held b b' m m' v x Γ sc chosen prep h)
      (second.held b b' m m' v x Γ sc chosen prep h)
  read b m x sc chosen := both (first.read b m x sc chosen) (second.read b m x sc chosen)

end Sites

/-! ## The four fields, before a last component `q` -/

section Fields
variable [FreshNames] {α : Type} [WellFoundedRelation α] {c : Call → ElabScope → α}
  {q : Call → ElabScope → Nat}

/-- **The field `clause`** in the order of `pair (pair c (paymentAt u)) q`. -/
theorem clause (first : FieldStays C c) (passes : ∀ sc Γ s, PassesKeep C (cost u) sc Γ s)
    (a a' : RawLoopSpec) (b b' : RawExpr) (ss : List RawStmt) (Γ : ECtx) (sc : ElabScope)
    (drop : Prepared C sc Γ (.loop a b ss) (.loop a' b' ss) →
      ∀ e ∈ loopHoists a' b', quiet e = true → ∀ r ∈ requests C e,
        q (.hoist r) sc < q (.stmt (.loop a b ss)) sc) :
    Prepared C sc Γ (.loop a b ss) (.loop a' b' ss) →
      ∀ e ∈ loopHoists a' b', quiet e = true → ∀ r ∈ requests C e, WellFoundedRelation.rel
        (pair (pair c (paymentAt u)) q (.hoist r) sc)
        (pair (pair c (paymentAt u)) q (.stmt (.loop a b ss)) sc) :=
  StatementLexLift.Stmt.clause a a' b b' ss Γ sc fun prep e he hq r hr =>
    .of_stays ((first.pair (fieldStays passes)).clause a a' b b' ss Γ sc prep e he hq r hr)
      (drop prep e he hq r hr)

/-- **The field `own`** in the same order. The drop of `q` is asked at the one statement `s`. -/
theorem own (first : FieldStays C c) (passes : ∀ sc Γ s, PassesKeep C (cost u) sc Γ s)
    (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope)
    (drop : ownHoisted s = true → Prepared C sc Γ s s' → ∀ e ∈ s'.exprs, quiet e = true →
      ∀ r ∈ requests C e, q (.hoist r) sc < q (.stmt s) sc) :
    ownHoisted s = true → Prepared C sc Γ s s' → ∀ e ∈ s'.exprs, quiet e = true →
      ∀ r ∈ requests C e, WellFoundedRelation.rel (pair (pair c (paymentAt u)) q (.hoist r) sc)
        (pair (pair c (paymentAt u)) q (.stmt s) sc) :=
  StatementLexLift.Stmt.own s s' Γ sc fun one prep e he hq r hr =>
    .of_stays ((first.pair (fieldStays passes)).own s s' Γ sc one prep e he hq r hr)
      (drop one prep e he hq r hr)

/-- **The field `message`** in the same order. -/
theorem message (first : FieldStays C c) (passes : ∀ sc Γ s, PassesKeep C (cost u) sc Γ s)
    (b : RawExpr) (m : String) (sc : ElabScope)
    (drop : q (.stmt (.revertMsg m)) {sc with top := false} < q (.stmt (.requireMsg b m)) sc) :
    WellFoundedRelation.rel
      (pair (pair c (paymentAt u)) q (.stmt (.revertMsg m)) {sc with top := false})
      (pair (pair c (paymentAt u)) q (.stmt (.requireMsg b m)) sc) :=
  StatementLexLift.Stmt.message b m sc
    (.of_stays ((first.pair (fieldStays passes)).message b m sc) drop)

/-- **The field `reason`** in the same order. -/
theorem reason (first : FieldStays C c) (passes : ∀ sc Γ s, PassesKeep C (cost u) sc Γ s)
    (b b' m m' : RawExpr) (Γ : ECtx) (sc : ElabScope)
    (drop : Prepared C sc Γ (.requireReason b m) (.requireReason b' m') →
      m'.bytesLit?.isSome = true → q (.stmt (.revertReason m')) {sc with top := false} <
        q (.stmt (.requireReason b m)) sc) :
    Prepared C sc Γ (.requireReason b m) (.requireReason b' m') → m'.bytesLit?.isSome = true →
      WellFoundedRelation.rel
        (pair (pair c (paymentAt u)) q (.stmt (.revertReason m')) {sc with top := false})
        (pair (pair c (paymentAt u)) q (.stmt (.requireReason b m)) sc) :=
  StatementLexLift.Stmt.reason b b' m m' Γ sc fun prep lit =>
    .of_stays ((first.pair (fieldStays passes)).reason b b' m m' Γ sc prep lit) (drop prep lit)

/-! ## The landed potential as `q` -/

/-- **`message` at `potential C`**, with no condition on it. -/
theorem message_potential (first : FieldStays C c)
    (passes : ∀ sc Γ s, PassesKeep C (cost u) sc Γ s) (b : RawExpr) (m : String) (sc : ElabScope) :
    WellFoundedRelation.rel
      (pair (pair c (paymentAt u)) (potential C) (.stmt (.revertMsg m)) {sc with top := false})
      (pair (pair c (paymentAt u)) (potential C) (.stmt (.requireMsg b m)) sc) :=
  message first passes b m sc (potential_message C b m sc)

/-- **`clause` at `potential C`**, asked only of a request that costs no more than an expression
the loop was written with (`RankPotential.ClauseBounds`). Without that `potential C` can rise
(`Loops.clause_fails`). -/
theorem potential_clause (first : FieldStays C c) (passes : ∀ sc Γ s, PassesKeep C (cost u) sc Γ s)
    (a a' : RawLoopSpec) (b b' : RawExpr) (ss : List RawStmt) (Γ : ECtx) (sc : ElabScope)
    (low : Prepared C sc Γ (.loop a b ss) (.loop a' b' ss) →
      ∀ e ∈ loopHoists a' b', quiet e = true → ∀ r ∈ requests C e,
        ∃ e₀ ∈ (RawStmt.loop a b ss).exprs,
          potential C (.hoist r) sc ≤ potential C (.hoist e₀) sc) :
    Prepared C sc Γ (.loop a b ss) (.loop a' b' ss) →
      ∀ e ∈ loopHoists a' b', quiet e = true → ∀ r ∈ requests C e, WellFoundedRelation.rel
        (pair (pair c (paymentAt u)) (potential C) (.hoist r) sc)
        (pair (pair c (paymentAt u)) (potential C) (.stmt (.loop a b ss)) sc) :=
  clause first passes a a' b b' ss Γ sc fun prep e he hq r hr =>
    potential_clauseBounds C a a' b b' ss Γ sc prep e he hq r hr (low prep e he hq r hr)

omit [FreshNames] in
/-- **The drop of `potential C` for `reason`**, exactly: a literal reason costs less than the
condition or the written reason. -/
theorem potential_reason_iff (b m m' : RawExpr) (sc : ElabScope) :
    potential C (.stmt (.revertReason m')) {sc with top := false} <
        potential C (.stmt (.requireReason b m)) sc ↔
      hoistCost C m' < max (hoistCost C b) (hoistCost C m) := by
  show 1 + max (max (hoistCost C m') 0) 0 <
    1 + max (max (hoistCost C b) (max (hoistCost C m) 0)) 0 ↔ _
  omega

/-- The passes keep `require(true, "")`. -/
private theorem require_prepared (Γ : ECtx) (sc : ElabScope) :
    Prepared C sc Γ (.requireReason (.bool true) (.bytesLit []))
      (.requireReason (.bool true) (.bytesLit [])) := by
  have width : bytesTy? bytesLitName = none := by
    unfold bytesTy?
    rw [HoistConditional.prefix_first_ne_export bytesLitName "bytes" (by decide) (by decide)]; rfl
  have bytes : bytesPure C Γ (.call bytesLitName []) = .ok (.call bytesLitName []) := by
    rw [bytesPure_call C Γ _ _ (by decide)]
    simp only [List.mapM_nil, show bytesLitName.startsWith "#bytesPrefix" = false by decide,
      show (bytesLitName == "string.concat") = false by decide,
      show (bytesLitName == "bytes.concat") = false by decide,
      show (bytesLitName == "erc7201") = false by decide, width,
      show dynBytesTy bytesLitName = false by decide,
      show encodeBuiltin bytesLitName = false by decide, Bool.false_and, Bool.false_eq_true,
      if_false]
    cases lookupBy bytesLitName C.funs with
    | none => rfl
    | some d => cases h : d.params <;> simp [h, pure, Except.pure, bind, Except.bind]
  refine ⟨.requireReason (.bool true) (.bytesLit []), .requireReason (.bool true) (.bytesLit []),
    .requireReason (.bool true) (.bytesLit []), rfl, ?_, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, (fnPure_other C Γ).2.2.1, RawExpr.bytesLit, List.map_nil,
      fnPure_call_nil]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, (bytesPure_other C Γ).2.2.1, RawExpr.bytesLit,
      List.map_nil, bytes]; rfl
  · simp only [RawStmt.mapExprsM, (narrowPure_other C sc.unchecked Γ).2.2.1, RawExpr.bytesLit,
      List.map_nil, narrowPure_call, List.mapM_nil]; rfl

/-- **The field `reason` fails at `potential C`**, in every contract and scope and at every charge
of calls, behind any `c` that does not drop there: `require(true, "")` costs what the `revert("")`
that its reason arm writes costs, in the payment and in the potential. -/
theorem reason_fails (C : Contract) (u : String → Nat) (Γ : ECtx) (sc : ElabScope) :
    let s := RawStmt.requireReason (.bool true) (.bytesLit [])
    let t := RawStmt.revertReason (.bytesLit [])
    Prepared C sc Γ s s ∧ (RawExpr.bytesLit []).bytesLit?.isSome = true ∧
      ∀ c : Call → ElabScope → α,
        ¬ WellFoundedRelation.rel (c (.stmt t) {sc with top := false}) (c (.stmt s) sc) →
          ¬ WellFoundedRelation.rel
            (pair (pair c (paymentAt u)) (potential C) (.stmt t) {sc with top := false})
            (pair (pair c (paymentAt u)) (potential C) (.stmt s) sc) := by
  refine ⟨require_prepared Γ sc, rfl, fun c flat h => ?_⟩
  rcases StatementLexLift.rel_iff.mp h with h | ⟨_, h⟩
  · rcases StatementLexLift.rel_iff.mp h with h | ⟨_, h⟩
    · exact flat h
    · have : paymentAt u (.stmt (.revertReason (.bytesLit []))) {sc with top := false} =
        max (cost u (.bytesLit [])) 0 + 0 := rfl
      have : paymentAt u (.stmt (.requireReason (.bool true) (.bytesLit []))) sc =
        max 0 (max (cost u (.bytesLit [])) 0) + 0 := rfl
      omega
  · have := (potential_reason_iff ..).mp h
    have : hoistCost C (.bool true) = 1 := rfl
    have : hoistCost C (.bytesLit []) = 8 := rfl
    omega

/-- So it does behind the landed count of encoder and decoder calls. -/
theorem reason_fails_codings (C : Contract) (u : String → Nat) (sc : ElabScope) :
    let p := pair (pair (fun i sc => asked (OutputCodings.codings sc) i) (paymentAt u)) (potential C)
    ¬ WellFoundedRelation.rel (p (.stmt (.revertReason (.bytesLit []))) {sc with top := false})
      (p (.stmt (.requireReason (.bool true) (.bytesLit []))) sc) := by
  refine (reason_fails C u [] sc).2.2 _ fun h => ?_
  have h : max (OutputCodings.codings sc (.bytesLit [])) 0 <
    max 0 (max (OutputCodings.codings sc (.bytesLit [])) 0) := h
  omega

end Fields

/-! ## At `sliced` -/

section Sliced
variable [FreshNames] {α : Type} [WellFoundedRelation α] {c : Call → ElabScope → α}

/-- Byte literals are free at the charges that charge `#slice` as its copy. -/
theorem sliced_literal : sliced hoistWeights.call bytesLitName = 0 := by decide

/-- **The four fields at `sliced`**: the pair of `c` and the payment stays there. -/
theorem sliced_stays (first : FieldStays C c)
    (passes : ∀ sc Γ s, PassesKeep C (cost (sliced hoistWeights.call)) sc Γ s) :
    FieldStays C (pair c (paymentAt (sliced hoistWeights.call))) :=
  first.pair (fieldStays passes)

/-- **The sites of hoisting at `sliced`**, with the condition on the charges discharged. -/
theorem sliced_hoistStays (first : HoistStays C R S c)
    (requests : RequestsStay (sliced hoistWeights.call) C R)
    (keep : ∀ e a, R e a → cost (sliced hoistWeights.call) a ≤ cost (sliced hoistWeights.call) e)
    (passes : ∀ sc Γ s, PassesKeep C (cost (sliced hoistWeights.call)) sc Γ s) :
    HoistStays C R S (pair c (paymentAt (sliced hoistWeights.call))) :=
  first.pair (hoistStays requests sliced_literal keep passes)

end Sliced

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnCharges.fieldStays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fieldStays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnCharges.hoistStays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hoistStays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnCharges.fieldStays_codings' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fieldStays_codings
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnCharges.clause' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms clause
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnCharges.own' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnCharges.message' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms message
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnCharges.reason' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reason
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnCharges.reason_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reason_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnCharges.sliced_stays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliced_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOwnCharges.sliced_hoistStays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliced_hoistStays

end Solidity.ElabKnotLaws.RankClosed.StatementOwnCharges
