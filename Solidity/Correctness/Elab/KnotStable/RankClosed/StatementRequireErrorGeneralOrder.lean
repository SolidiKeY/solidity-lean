import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.CustomError

/-! Selected descent for custom-error requirements, following production's
argument preparation and the callbacks of the resulting statement.

`requireErr` supplies the family field from `WithinV2` and `Bounds`. The latter
uses the entry reader for expression hoists and the reason holder. Branch
comparisons use the non-top reader, including for the generated `revertErr`. -/

namespace Solidity.ElabKnotLaws.RankClosed.StatementRequireErrorGeneralOrder
open Semantics ElabV2 ElabAgree
open ElabAgree.StmtDecreases
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.HoistCallTailDecreases (Requests)
open AnyHoistV2 (WithinV2 low_hoistsV2)

variable [FreshNames] {C : Contract}

/-- A successful named-order and widening pass, followed by the applicable error lowering. -/
def Lowered (C : Contract) (sc : ElabScope) (st : ECtx × Nat)
    (c : RawExpr) (e : String) (args : List RawExpr) (s : RawStmt) : Prop :=
  ∃ c' ordered widened before after,
    (RawStmt.requireErr c e args).mapExprsM (RawExpr.orderNamed sc.funs) =
      .ok (.requireErr c' e ordered) ∧
    entryErrorArgs C e ordered sc st before = .ok ((widened, st), after) ∧
    ((lookupBy e C.errors = none ∧ s = .requireReason c' (.call e widened)) ∨
      ∃ d total memo, lookupBy e C.errors = some d ∧
        (widened.allM (canDiscardArg C)) sc st after = .ok ((total, st), memo) ∧
        s = (if sc.selfFrame || sc.retainFailureData then
          .ite c' (if total then [] else [.eval widened]) [.revertErr e widened]
        else if total then .require c' else RawStmt.requireWith c' widened))

/-- The remaining rewriting passes on the statement produced by error lowering. -/
def Prepared (C : Contract) (sc : ElabScope) (Γ : ECtx) (s s' : RawStmt) : Prop :=
  ∃ s₁ s₂, s.mapExprsM (fnPure C Γ) = .ok s₁ ∧ bytesStmt C Γ s₁ = .ok s₂ ∧
    s₂.mapExprsM (narrowPure C sc.unchecked Γ) = .ok s'

variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
  {R : RawExpr → RawExpr → Prop}

local notation "rel" => WellFoundedRelation.rel (α := α)

/-- Comparisons for the hoists, generated branch statements and computed reason holder. -/
structure Bounds (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α)
    (c : RawExpr) (e : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) : Prop where
  hoist : ∀ {s s' a i}, Lowered C sc st c e args s → Prepared C sc st.1 s s' →
    a ∈ s'.exprs → Requests C R a i → rel (p i sc) (p (.stmt (.requireErr c e args)) sc)
  branch : ∀ {s c' yes no child}, Lowered C sc st c e args s →
    Prepared C sc st.1 s (.ite c' yes no) → child ∈ yes ∨ child ∈ no →
    rel (p (.stmt child) {sc with top := false}) (p (.stmt (.requireErr c e args)) sc)
  literal : ∀ {s c' m}, Lowered C sc st c e args s →
    Prepared C sc st.1 s (.requireReason c' m) → m.bytesLit?.isSome = true →
    rel (p (.stmt (.revertReason m)) {sc with top := false}) (p (.stmt (.requireErr c e args)) sc)
  holder : ∀ {s c' m v} x, Lowered C sc st c e args s →
    Prepared C sc st.1 s (.requireReason c' m) → m.bytesLit? = none → R m v →
    rel (p (.stmt (StmtDecreases.holder "string" x v)) sc) (p (.stmt (.requireErr c e args)) sc)
  read : ∀ {s c' m} x, Lowered C sc st c e args s →
    Prepared C sc st.1 s (.requireReason c' m) → m.bytesLit? = none →
    rel (p (.stmt (.revertReason (.name x))) {sc with top := false})
      (p (.stmt (.requireErr c e args)) sc)

private theorem discard_keeps (args : List RawExpr) : Keeps (args.allM (canDiscardArg C)) := by
  induction args with
  | nil => exact keeps_pure _
  | cons a as ih =>
    unfold List.allM
    refine keeps_bind ?_ fun b => ?_
    · unfold canDiscardArg
      split
      · simp only [pure_bind]
        refine keeps_bind (F := nctx) (fun _ _ _ _ _ _ run => ?_) fun _ => ?_
        · cases run; rfl
        · split <;> first | exact keeps_pure _ | (split <;> exact keeps_pure _)
      · exact keeps_pure _
    · cases b
      · exact keeps_pure _
      · exact ih

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

private theorem requireErr_below (out : WithinV2 C R p)
    (c : RawExpr) (e : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (bounds : Bounds C R p c e args sc st) :
    StmtSelectedDecreasesAt C p (.requireErr c e args) sc st memo := by
  let k := knotWith (ElabV3.weightedRank C p) C
  let B := Under C p (.requireErr c e args) sc
  change Below C k B (fun K => knotF C K (.stmt (.requireErr c e args))) sc st memo
  have own {s s' a} (route : Lowered C sc st c e args s) (prep : Prepared C sc st.1 s s')
      (mem : a ∈ s'.exprs) : Hoists k B sc a :=
    low_hoistsV2 out fun _ request => bounds.hoist route prep mem request
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  change Below C k B (fun K => elabStmtPWith C (callBodyRec C K) (.requireErr c e args)) sc st memo
  unfold elabStmtPWith
  repeat' refine .known rfl ?_
  recorded_pass ordered
  have orderRun := ordered
  simp only [RawStmt.mapExprsM] at ordered
  obtain ⟨c', _, ordered⟩ := bind_ok ordered
  obtain ⟨args', _, shape⟩ := bind_ok ordered
  cases shape
  repeat' refine .known rfl ?_
  refine .bind (.const _ _ _ _) fun widened _ _ wide => ?_
  cases (widen_ok (C := C) (e := e) (args := args') wide).2
  refine .known rfl ?_
  refine .ite (fun absent => ?_) (fun present => ?_)
  · refine .known rfl ?_
    have found := Option.isNone_iff_eq_none.mp absent
    have route : Lowered C sc st c e args (.requireReason c' (.call e widened)) :=
      ⟨c', args', widened, _, _, orderRun, wide, .inl ⟨found, rfl⟩⟩
    pair_stages
    all_goals
      have prep : Prepared C sc st.1 (.requireReason c' (.call e widened)) (.requireReason _ _) :=
        ⟨_, _, by assumption, by assumption, by assumption⟩
      rename_i cond _ reason _ _ _
      have hc := own route prep (a := cond) (by simp [RawStmt.exprs])
      by_cases lit : reason.bytesLit?.isSome = true
      · have child st memo : B ⟨.stmt (.revertReason reason), {sc with top := false}, st, memo⟩ :=
          V2.under_branch rfl rfl rfl (bounds.literal route prep lit)
        literal_finish lit hc child
      · have noLit := Option.not_isSome_iff_eq_none.mp lit
        have hm := own route prep (a := reason) (by simp [RawStmt.exprs])
        have held : Held k B "string" sc reason := fun v _ _ _ _ run x _ _ =>
          Prod.Lex.right _ (bounds.holder x route prep noLit (out reason sc v ⟨_, _, _, _, run⟩))
        have child x st memo : B ⟨.stmt (.revertReason (.name x)), {sc with top := false}, st, memo⟩ :=
          V2.under_branch rfl rfl rfl (bounds.read x route prep noLit)
        held_finish noLit hc hm held child
  · refine .bind (.const _ _ _ _) fun total _ _ discard => ?_
    cases keeps_use discard (discard_keeps widened)
    obtain ⟨d, found⟩ : ∃ d, lookupBy e C.errors = some d := by
      cases found : lookupBy e C.errors with
      | none => exact (present (Option.isNone_iff_eq_none.mpr found)).elim
      | some d => exact ⟨d, rfl⟩
    have route : Lowered C sc st c e args
        (if sc.selfFrame || sc.retainFailureData then
          .ite c' (if total then [] else [.eval widened]) [.revertErr e widened]
        else if total then .require c' else RawStmt.requireWith c' widened) :=
      ⟨c', args', widened, _, _, orderRun, wide, .inr ⟨d, total, _, found, discard, rfl⟩⟩
    refine .ite (fun retain => ?_) (fun noRetain => ?_)
    case' refine_1 =>
      rw [if_pos retain] at route
    case' refine_2 =>
      rw [if_neg noRetain] at route
      cases total
      case' false =>
        cases widened
        case nil => cases discard
    all_goals
      refine .known rfl ?_
      single_stages
    all_goals
      first
      | have prep : Prepared C sc st.1 _ (.require _) :=
          ⟨_, _, by assumption, by assumption, by assumption⟩
        refine own_hoist .require _ (by own_shape)
          (own route prep (by simp [RawStmt.exprs])) _ _ _ ?_
        own_finish
        exact .const _ _ _ _
      | have prep : Prepared C sc st.1 _ (.ite _ _ _) :=
          ⟨_, _, by assumption, by assumption, by assumption⟩
        refine own_hoist (.ite · _ _) _ (by own_shape)
          (own route prep (by simp [RawStmt.exprs])) _ _ _ ?_
        own_finish
        exact arm_below _ _ _ _ _ _ fun child mem _ _ =>
          V2.under_branch rfl rfl rfl (bounds.branch route prep mem)

/-- Supplies `StatementFamilies.requireErr` from the measured hoist outputs
and the comparisons at every entry state. -/
theorem requireErr (out : WithinV2 C R p)
    (bounds : ∀ c e args sc st, Bounds C R p c e args sc st) :
    ∀ c e args, StatementCasesV2.Always C p (.requireErr c e args) :=
  fun c e args sc st memo => requireErr_below out c e args sc st memo (bounds c e args sc st)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementRequireErrorGeneralOrder.requireErr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms requireErr

end Solidity.ElabKnotLaws.RankClosed.StatementRequireErrorGeneralOrder
