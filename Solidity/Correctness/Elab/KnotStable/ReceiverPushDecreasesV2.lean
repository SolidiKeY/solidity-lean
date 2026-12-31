import Solidity.Correctness.Elab.KnotStable.ReceiverPushDecreases

/-!
# The receiver-return push for a potential in any well-founded order

`ReceiverPushBounds`, `receiverPush` and `receiverPush_quiet` fix potentials on natural numbers.
`ReceiverPushBoundsV2` asks the same four inequalities of a potential in any type with a
`WellFoundedRelation`; version 1 is the instance at `Nat` (`receiverPushBoundsV2_iff`).
`receiverPushV2` and `receiverPush_quietV2` have version 1's conclusions, at every argument, reader,
state and memo. Each request is compared with the entry in one step, so no proof here assumes the
order transitive; the theorems need the order decidable only because the measured knot, and so
`StmtSelectedDecreasesAt`, does. The certificates are version 1's `entry_below`, `getter_steps`,
`value_steps` and `final_below`, which hold for any site predicate.

Remaining hypotheses, as in version 1: the bounds, and for `receiverPushV2` also `OutputsWithin R`
at the measured knot. This file neither defines `rankV3` nor proves
`Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabAgree.ReceiverPushDecreasesV2
open Semantics ElabV2 StmtTraceExistence StmtArmConditional StmtDecreases ReceiverPushDecreases
open HoistCallTailDecreases (Requests)
open ElabControlProof (Obs)

variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}

/-- `StmtDecreases.Under` for a potential in any order: the sites admitted below a statement
entry at the weighted rank. -/
def UnderV2 (C : Contract) (p : Call → ElabScope → α) (s : RawStmt) (sc : ElabScope)
    (site : DecodeSite) : Prop :=
  WellFoundedRelation.rel (ElabV3.weightedRank C p site.entry site.scope)
    (ElabV3.weightedRank C p (.stmt s) sc)

/-- A request keeps the reader and calls no constructor: the potential decides. -/
theorem underV2_request {i : Call} {e : RawExpr} {s : RawStmt} {sc : ElabScope} {st memo}
    (q : Requests C R e i) (h : WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)) :
    UnderV2 C p s sc ⟨i, sc, st, memo⟩ := by
  induction q <;> first | exact Prod.Lex.right _ h | (rename_i ih; exact ih h)

/-- A covered computation has the certificate that the entry asks for. -/
private theorem below {k : DecodeKnot C} {β} {F : DecodeKnot C → ElabM β} {sc st memo B}
    (h : HoistSlice.Covered C k F sc st memo B) : Below C k B F sc st memo :=
  let ⟨sites, trace, all⟩ := h; ⟨sites, .ofV1 trace, all⟩

variable [FreshNames]
/-- The production knot, cut at the weighted rank of `p`. -/
local notation "knot" => fun C p => knotWith (ElabV3.weightedRank C p) C

/-- **The inequalities of `ReceiverPushBounds`** in the order of `α`, field by field. -/
structure ReceiverPushBoundsV2 (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → α) : Prop where
  /-- What production hoists before the final arm. -/
  first : ∀ f args a sc Γ r b, Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
    ∀ e ∈ hoistedFirst b r, ∀ i, Requests C R e i →
    WellFoundedRelation.rel (p i sc) (p (.stmt (pushOn (.call f args) a)) sc)
  /-- The copy of a storage argument that the source-order schedule runs last; asked at every
  type and name, more than production requests, as in `CallTailBounds.lateCopy`. -/
  late : ∀ f args a sc T y x, WellFoundedRelation.rel
    (p (.stmt (.declMemory T y (some (.name x)))) sc) (p (.stmt (pushOn (.call f args) a)) sc)
  /-- The getter call, at its hoisted arguments. -/
  getter : ∀ f args a sc Γ r b g as b', Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
    Received R b r g as b' →
    WellFoundedRelation.rel (p (getterCall g as) sc) (p (.stmt (pushOn (.call f args) a)) sc)
  /-- The pushed argument, hoisted after the getter call. -/
  pushed : ∀ f args a sc Γ r b g as b', Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
    Received R b r g as b' → ∀ i, Requests C R b' i →
    WellFoundedRelation.rel (p i sc) (p (.stmt (pushOn (.call f args) a)) sc)

/-- Version 1 is version 2 on natural numbers. -/
theorem receiverPushBoundsV2_iff {p : Call → ElabScope → Nat} :
    ReceiverPushBoundsV2 C R p ↔ ReceiverPushBounds C R p :=
  ⟨fun B => ⟨B.first, B.late, B.getter, B.pushed⟩, fun B => ⟨B.first, B.late, B.getter, B.pushed⟩⟩

-- The cut that defines the measured knot decides the order, as in `StmtSelectedDecreasesAt`.
variable [DecidableRel (α := α) WellFoundedRelation.rel]

/-- **`f(args).push(a);`** at every reader, state and memo, for a potential in any well-founded
order; only the bounds and `out` are left. -/
theorem receiverPushV2 (bounds : ReceiverPushBoundsV2 C R p)
    (out : HoistBuiltinDecreases.OutputsWithin R (knot C p)) (f args a sc st memo) :
    StmtSelectedDecreasesAt C p (.call (.field (.call f args) "push") [a]) sc st memo := by
  have outputs (e) : Obs ((callBodyRec C (knot C p)).hoist e) (fun o => R e o.2) :=
    fun sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩
  have hoisted (e) (low : ∀ i, Requests C R e i →
        WellFoundedRelation.rel (p i sc) (p (.stmt (pushOn (.call f args) a)) sc)) (st memo) :
      HoistSlice.Covered C (knot C p) (fun K => (callBodyRec C K).hoist e) sc st memo
        (UnderV2 C p (pushOn (.call f args) a) sc) :=
    (HoistCallTailDecreases.hoist_covered outputs e sc st memo).mono
      fun ⟨i, _, _, _⟩ ⟨same, request⟩ => by cases same; exact underV2_request request (low i request)
  refine entry_below f args a sc st memo fun r b prep st memo => ?_
  have first := bounds.first f args a sc _ r b prep
  have arm (r' b') (received : ∀ g as, r' = .call g as → Received R b r g as b') (st memo) :
      Final (knot C p) (UnderV2 C p (pushOn (.call f args) a) sc) r' b' sc st memo :=
    final_below r' b' sc st memo fun g as same =>
      have received := received g as same
      ⟨Prod.Lex.right _ (bounds.getter f args a sc _ r b g as b' prep received),
        fun _ _ _ _ _ => below (hoisted b'
          (bounds.pushed f args a sc _ r b g as b' prep received) _ _)⟩
  by_cases call : ∃ g as, r = .call g as
  · obtain ⟨g, as, rfl⟩ := call
    refine getter_steps (below (HoistCallTailDecreases.arguments_covered
      (fun K => (callBodyRec C K).hoist) g as st memo (fun e he => hoisted e (first e he))
      fun _ _ _ _ _ => Prod.Lex.right _ (bounds.late f args a sc _ _ _))) fun v _ _ run => ?_
    refine arm _ _ (fun g' as' same => ?_) _ _; cases same
    exact .getter (callArgs_count _ _ g as _ _ _ _ _ _ run)
      (HoistCallTailDecreases.prepared_of_outputs outputs _ g as _ _ _ _ _ _ run)
  · have value (g as) (h : r = .call g as) : False := call ⟨g, as, h⟩
    have all : hoistedFirst b r = [r, b] := by cases r <;> first | exact (value _ _ rfl).elim | rfl
    exact value_steps value outputs (fun e he _ _ => below (hoisted e (first e (all ▸ he)) _ _))
      fun r' b' hr hb => arm r' b' fun g as same => .value value (same ▸ hr g as same) hb

/-- **A quiet push** in any well-founded order: `calm` says that the pure passes leave a getter
without arguments and a `quiet` pushed argument. Holds for any `R`: no hoisted output is bounded. -/
theorem receiverPush_quietV2 (bounds : ReceiverPushBoundsV2 C R p) (f args a sc st memo)
    (calm : ∀ r b, Prepared C sc st.1 (pushOn (.call f args) a) (pushOn r b) →
      (∃ g, r = .call g []) ∧ quiet b = true) :
    StmtSelectedDecreasesAt C p (.call (.field (.call f args) "push") [a]) sc st memo := by
  refine entry_below f args a sc st memo fun r b prep st memo => ?_
  obtain ⟨⟨g, rfl⟩, hq⟩ := calm r b prep
  have received : Received R b (.call g []) g [] b := .getter rfl nofun
  refine getter_steps (below (HoistCallTailDecreases.arguments_covered
    (fun K => (callBodyRec C K).hoist) g [] st memo nofun
    fun _ _ _ _ _ => Prod.Lex.right _ (bounds.late f args a sc _ _ _))) fun v st' memo' run => ?_
  rw [ElabCallArgsGood.hoistCallArgsWith_nil C _ _ g sc st st' memo memo' v run]
  refine final_below _ _ sc st' memo' fun g' as' same => ?_; cases same
  exact ⟨Prod.Lex.right _ (bounds.getter f args a sc _ _ b _ _ b prep received),
    fun _ _ _ _ _ => hoist_below b hq sc _ _ fun r hr _ _ => Prod.Lex.right _
      (bounds.pushed f args a sc _ _ b _ _ b prep received _ (requests_mem b r hr))⟩

/-- info: 'Solidity.ElabAgree.ReceiverPushDecreasesV2.receiverPushBoundsV2_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms receiverPushBoundsV2_iff
/-- info: 'Solidity.ElabAgree.ReceiverPushDecreasesV2.receiverPushV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms receiverPushV2
/-- info: 'Solidity.ElabAgree.ReceiverPushDecreasesV2.receiverPush_quietV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms receiverPush_quietV2
end Solidity.ElabAgree.ReceiverPushDecreasesV2
