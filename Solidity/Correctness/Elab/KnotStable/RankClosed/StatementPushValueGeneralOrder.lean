import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2.Preparation
import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2

/-! The `StatementFamilies.pushValue` case in any well-founded order. The
non-call guard is on the source receiver. Preparation may expose a getter,
and hoisting a prepared non-call receiver may produce one. -/

namespace Solidity.ElabKnotLaws.RankClosed.StatementPushValueGeneralOrder
open Semantics ElabV2 ElabAgree
open ElabAgree.StmtDecreases
open ElabAgree.ReceiverPushDecreases
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabControlProof (Obs)
open AnyHoistV2 (WithinV2 low_hoistsV2)
open StatementCasesV2 (Always)

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

private theorem value_final (r a : RawExpr) (value : ∀ f args, r ≠ .call f args)
    (sc st memo) : Final k B r a sc st memo := by
  have arm : ∀ (K : DecodeKnot C), elabStmt1With C (callBodyRec C K) (pushOn r a) = (do
      let ⟨Γ, t⟩ ← synthM C r
      let .path (.ref (.array E)) b := t | throw "push on something that is not an array"
      match E with
      | .prim p => do
        ElabM.lift (fitCheck C (← ctx) p (widthIn C (← ctx) (.index r (.num 0))) a)
        pure [.of Γ (.push b (some (.val (← checkIn C Γ p a))) rfl)]
      | .ref R => do
        ElabM.lift (storageCopyShape C (← ctx) (placeShape C (← ctx) (.index r (.num 0))) a)
        pure [.of Γ (.push b (some (← ElabM.lift (checkStorageCopy C Γ R a))) rfl)]) := by
    intro K
    cases r <;> first | exact (value _ _ rfl).elim | rfl
  refine .transfer (fun K => by rw [arm K]) (.bind (.const _ _ _ _) fun t _ _ _ => ?_)
  obtain ⟨Γ, t⟩ := t
  dsimp only
  split
  · cases ‹Ty› <;> exact .bind (.const _ _ _ _) fun _ _ _ _ => .const _ _ _ _
  · exact .const _ _ _ _

private theorem entry (b a : RawExpr) (sc st memo)
    (steps : ∀ r x, Prepared C sc st.1 (pushOn b a) (pushOn r x) →
      ∀ st memo, Steps k B r x sc st memo) :
    Below C k B (fun K => knotF C K (.stmt (pushOn b a))) sc st memo := by
  have member : Member "push" := .inr (.inl rfl)
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat refine Below.known rfl ?_
  recorded_pass ordered
  obtain ⟨_, callee, tail⟩ := bind_ok ordered
  obtain ⟨_, mapped, eq⟩ := bind_ok tail; cases eq
  obtain ⟨_, rfl⟩ := orderNamed_field callee
  obtain ⟨_, rfl⟩ := mapM_one mapped
  clear callee tail mapped
  repeat refine Below.known rfl ?_
  split <;> rename_i eq <;> first
    | (cases eq; rw [if_neg (by simp [builtinMember])])
    | (cases eq; done)
    | clear eq
  all_goals
    repeat refine Below.known rfl ?_
    recorded_pass functions
    obtain ⟨_, callee, tail⟩ := bind_ok functions
    obtain ⟨_, mapped, eq⟩ := bind_ok tail; cases eq
    obtain ⟨_, rfl⟩ := mapM_one mapped
    have shape := fnPure_member member callee
    repeat refine Below.known rfl ?_
    recorded_pass bytes
    obtain ⟨_, _, eq, shape, one⟩ := bytes_member member shape bytes; cases eq
    obtain ⟨_, rfl⟩ := one _ rfl
    rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  all_goals
    repeat' first
      | refine Below.known rfl ?_
      | (refine Below.bind (F := fun _ => forIn _ _ _) (Below.const _ _ _ _) fun _ _ _ run => ?_
         keep_check_loop run)
      | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
    recorded_pass narrow
    obtain ⟨_, callee, tail⟩ := bind_ok narrow
    obtain ⟨_, mapped, eq⟩ := bind_ok tail; cases eq
    obtain ⟨_, rfl⟩ := mapM_one mapped
    first
    | (have refusal := narrow_computed callee
       refine computed_below _ _ refusal _ _ _ _ fun _ _ => ?_
       refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
       refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
       refine .bind (computed_final _ _ refusal _ _ _) fun _ _ _ _ => ?_
       target_finish)
    | (rw [narrowPure_field] at callee
       obtain ⟨_, _, eq⟩ := bind_ok callee; cases eq
       obtain ⟨hoist, final⟩ := steps _ _ ⟨_, _, _, ordered, functions, bytes, narrow⟩ st _
       refine .bind hoist fun v st' memo' run => ?_
       obtain ⟨_, _, eq, final⟩ := final v st' memo' run
       obtain ⟨P, _⟩ := v; cases eq
       repeat own_stage
       exact .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]) final)
         fun _ _ _ _ => .const ..)

variable {R : RawExpr → RawExpr → Prop} {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))] {p : Call → ElabScope → α}

local notation "knot" => fun C p => knotWith (ElabV3.weightedRank C p) C

/-- Comparisons at the push's original reader. The late copy belongs to
getter argument preparation, and the final two fields use its received form. -/
structure PushValueBounds (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → α) (b a : RawExpr) : Prop where
  first : ∀ sc Γ r x, Prepared C sc Γ (pushOn b a) (pushOn r x) →
    ∀ e ∈ hoistedFirst x r, ∀ i, Requests C R e i →
      WellFoundedRelation.rel (p i sc) (p (.stmt (pushOn b a)) sc)
  lateCopy : ∀ sc Γ g as x, Prepared C sc Γ (pushOn b a) (pushOn (.call g as) x) →
    C.evalOrder.binaryLeftToRight = true → (g = "constructor" ∨ sc.funs.any (·.1 == g) = true) →
    ∀ T y z, WellFoundedRelation.rel
      (p (.stmt (.declMemory T y (some (.name z)))) sc) (p (.stmt (pushOn b a)) sc)
  getter : ∀ sc Γ r x g as x', Prepared C sc Γ (pushOn b a) (pushOn r x) →
    Received R x r g as x' →
      WellFoundedRelation.rel (p (getterCall g as) sc) (p (.stmt (pushOn b a)) sc)
  pushed : ∀ sc Γ r x g as x', Prepared C sc Γ (pushOn b a) (pushOn r x) →
    Received R x r g as x' → ∀ st memo result next nextMemo,
    knot C p (getterCall g as) sc st memo = .ok ((result, next), nextMemo) →
    StorageArray result.1 → ∀ i, Requests C R x' i →
      WellFoundedRelation.rel (p i sc) (p (.stmt (pushOn b a)) sc)

/-- The selected decrease required by `StatementFamilies.pushValue`. Only a
reached storage dynamic array returned by a getter triggers its final argument
hoist. A direct array push checks the primitive value or makes a reference copy
without further knot requests. -/
theorem pushValue (out : WithinV2 C R p) (b a : RawExpr)
    (_nonCall : ∀ f args, b ≠ .call f args) (bounds : PushValueBounds C R p b a) :
    Always C p (.call (.field b "push") [a]) := by
  intro sc st memo
  have outputs (e) : Obs ((callBodyRec C (knot C p)).hoist e) (fun o => R e o.2) :=
    fun sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩
  refine entry b a sc st memo fun r x prep st memo => ?_
  have first := bounds.first sc _ r x prep
  have arm (r' x') (received : ∀ g as, r' = .call g as → Received R x r g as x')
      (st memo) : Final (knot C p) (Under C p (pushOn b a) sc) r' x' sc st memo := by
    by_cases call : ∃ g as, r' = .call g as
    · refine final_below r' x' sc st memo fun g as same => ?_
      have path := received g as same
      exact ⟨Prod.Lex.right _ (bounds.getter sc _ r x g as x' prep path),
        fun result st' memo' run storage =>
          low_hoistsV2 out (bounds.pushed sc _ r x g as x' prep path st memo result st' memo' run storage) st' memo'⟩
    · exact value_final r' x' (fun g as eq => call ⟨g, as, eq⟩) sc st memo
  by_cases call : ∃ g as, r = .call g as
  · obtain ⟨g, as, rfl⟩ := call
    obtain ⟨sites, trace, all⟩ := HoistCallTailDecreases.arguments_coveredV2
      (k := knot C p) (sc := sc) (P := Under C p (pushOn b a) sc)
      (fun K => (callBodyRec C K).hoist) g as st memo
      (fun e he st memo => by
        have covered := HoistCallTailDecreases.hoist_covered outputs e sc st memo
        exact covered.mono fun ⟨i, _, _, _⟩ ⟨same, req⟩ => by
          cases same
          exact ReceiverPushDecreasesV2.underV2_request req (first e he i req))
      (fun order known T y z _ _ => Prod.Lex.right _ (bounds.lateCopy sc _ g as x prep order known T y z))
    refine getter_steps ⟨sites, .ofV1 trace, all⟩ fun v st' memo' run => ?_
    refine arm _ _ (fun g' as' same => ?_) st' memo'; cases same
    exact .getter (callArgs_count _ _ g as _ _ _ _ _ _ run)
      (HoistCallTailDecreases.prepared_of_outputs outputs _ g as _ _ _ _ _ _ run)
  · have value (g as) (eq : r = .call g as) : False := call ⟨g, as, eq⟩
    have schedule : hoistedFirst x r = [r, x] := by
      cases r <;> first | exact (value _ _ rfl).elim | rfl
    exact value_steps value outputs
      (fun e he => low_hoistsV2 out (first e (schedule ▸ he)))
      (fun r' x' hr hx => arm r' x' fun g as same => .value value (same ▸ hr g as same) hx)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementPushValueGeneralOrder.pushValue'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pushValue

end Solidity.ElabKnotLaws.RankClosed.StatementPushValueGeneralOrder
