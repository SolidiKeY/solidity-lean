import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Encode
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.AnyHoist

/-! `require(c, E(args));` at a declared error: production rewrites it to `require(c);` or to
a conditional whose branches evaluate the arguments and revert, and continues. The forms
at a potential assume the hoists `Within` a chosen relation, as in `AnyHoist`; an
undeclared error is the reason `e(args)`, whose value is held as any computed one. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence

/-- What production may write for `require(c, e(args));` at widened arguments, `self` telling
whether failure data is kept. Which form it takes also depends on whether every argument can
be discarded, which is not tracked: a bound at `Rewrite` covers forms that production does not
use at these arguments. -/
inductive Rewrite (self : Bool) (e : String) (args : List RawExpr) : (RawExpr → RawStmt) → Prop
  | plain : Rewrite self e args .require
  | kept (total : Bool) (keep : self = true) :
      Rewrite self e args (.ite · (if total then [] else [.eval args]) [.revertErr e args])
  | dropped (forget : self = false) (some : args ≠ []) :
      Rewrite self e args (.ite · [.eval args] [.eval args, .revert])

/-- `w c'` is the outcome of the passes on `require(c, e(args));`, at widened arguments `args'`. -/
def Checked [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) (e : String) (c : RawExpr)
    (args args' : List RawExpr) (w : RawExpr → RawStmt) (c' : RawExpr) : Prop :=
  Rewrite (sc.selfFrame || sc.retainFailureData) e args' w ∧ ∃ c₁ args₁ c₂ c₃,
    (RawStmt.requireErr c e args).mapExprsM (RawExpr.orderNamed sc.funs) = .ok (.requireErr c₁ e args₁) ∧
      Widened C Γ e args₁ args' ∧ (w c₁).mapExprsM (fnPure C Γ) = .ok (w c₂) ∧
        bytesStmt C Γ (w c₂) = .ok (w c₃) ∧ (w c₃).mapExprsM (narrowPure C sc.unchecked Γ) = .ok (w c')

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

theorem keeps_nctx : Keeps (nctx : ElabM NCtx) := fun _ _ _ _ _ _ run => by cases run; rfl

theorem keeps_discard (e : RawExpr) : Keeps (canDiscardArg C e) := by
  unfold canDiscardArg
  split
  · refine keeps_bind (keeps_pure _) fun _ => keeps_bind keeps_nctx fun _ => ?_
    split
    · exact keeps_pure _
    · split
      · exact keeps_pure _
      · exact keeps_pure _
  · exact keeps_pure _

omit [FreshNames] in
theorem keeps_all {f : RawExpr → ElabM Bool} (h : ∀ a, Keeps (f a)) (xs : List RawExpr) : Keeps (xs.allM f) := by
  induction xs with
  | nil => exact keeps_pure _
  | cons x xs ih =>
    unfold List.allM
    refine keeps_bind (h x) fun v => ?_
    cases v
    · exact keeps_pure _
    · exact ih

/-- The passes after the rewriting. -/
local macro "own_rest" : tactic => `(tactic|
  repeat' first
    | own_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done)))

/-- `require(c, e(args));` at a declared error. -/
theorem requireErr_below (c : RawExpr) (e : String) (args : List RawExpr) (sc st memo)
    (declared : (lookupBy e C.errors).isSome = true)
    (own : ∀ args' w c', Checked C sc st.1 e c args args' w c' → Hoists k B sc c' ∧
      ∀ t els, w = (.ite · t els) → ∀ s, s ∈ t ∨ s ∈ els → ∀ st memo, B ⟨.stmt s, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.requireErr c e args))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' first
    | refine Below.known rfl ?_
    | (recorded_pass fact
       obtain ⟨_, _, eq⟩ := bind_ok fact
       obtain ⟨_, _, eq⟩ := bind_ok eq; cases eq)
  refine .bind (.const _ _ _ _) fun wide _ _ run => ?_
  obtain ⟨widened, same⟩ := widen_ok run
  cases same
  clear run
  refine .known rfl (.ite (fun absent => ?_) fun _ => ?_)
  · cases found : lookupBy e C.errors <;> simp [found] at declared absent
  refine .bind (.const _ _ _ _) fun total _ _ run => ?_
  cases keeps_all keeps_discard _ _ _ _ _ _ _ run
  clear run
  refine .ite (fun keep => ?_) fun forget => ?_
  · own_rest
    all_goals
      obtain ⟨hoists, body⟩ := own _ _ _ ⟨.kept total keep, _, _, _, _, by assumption, widened,
        by assumption, by assumption, by assumption⟩
      refine own_hoist (.ite · _ _) _ (by own_shape) hoists _ _ _ ?_
      own_finish
      exact arm_below _ _ _ _ _ _ (body _ _ rfl)
  · cases total with
    | true =>
      own_rest
      all_goals
        obtain ⟨hoists, _⟩ := own _ _ _ ⟨.plain, _, _, _, _, by assumption, widened,
          by assumption, by assumption, by assumption⟩
        refine own_hoist .require _ (by own_shape) hoists _ _ _ ?_
        own_finish
        exact .const _ _ _ _
    | false =>
      cases wide with
      | nil =>
        own_rest
        all_goals
          obtain ⟨hoists, _⟩ := own _ _ _ ⟨.plain, _, _, _, _, by assumption, widened,
            by assumption, by assumption, by assumption⟩
          refine own_hoist .require _ (by own_shape) hoists _ _ _ ?_
          own_finish
          exact .const _ _ _ _
      | cons a as =>
        own_rest
        all_goals
          obtain ⟨hoists, body⟩ := own _ _ _ ⟨.dropped (by simpa using forget) (by simp), _, _, _, _, by assumption, widened,
            by assumption, by assumption, by assumption⟩
          refine own_hoist (.ite · _ _) _ (by own_shape) hoists _ _ _ ?_
          own_finish
          exact arm_below _ _ _ _ _ _ (body _ _ rfl)

/-- `c'` and `m'` are the outcomes of the passes on `require(c, e(args));` at an undeclared
error, which is read as `require` with the reason `e(args)`. -/
def Undeclared [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) (e : String) (c : RawExpr)
    (args : List RawExpr) (c' m' : RawExpr) : Prop :=
  ∃ c₁ args₁ s₂ s₃, (RawStmt.requireErr c e args).mapExprsM (RawExpr.orderNamed sc.funs) = .ok (.requireErr c₁ e args₁) ∧
    (RawStmt.requireReason c₁ (.call e args₁)).mapExprsM (fnPure C Γ) = .ok s₂ ∧ bytesStmt C Γ s₂ = .ok s₃ ∧
      s₃.mapExprsM (narrowPure C sc.unchecked Γ) = .ok (.requireReason c' m')

/-- `require(c, e(args));` at an undeclared error, as `requireHeld_below`. -/
theorem requireCall_below (c : RawExpr) (e : String) (args : List RawExpr) (sc st memo)
    (absent : lookupBy e C.errors = none)
    (own : ∀ c' m', Undeclared C sc st.1 e c args c' m' →
      Hoists k B sc c' ∧ (m'.bytesLit? = none → Hoists k B sc m' ∧ Held k B "string" sc m') ∧
        (m'.bytesLit?.isSome = true → ∀ st memo, B ⟨.stmt (.revertReason m'), {sc with top := false}, st, memo⟩))
    (body : ∀ x st memo, B ⟨.stmt (.revertReason (.name x)), {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.requireErr c e args))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' first
    | refine Below.known rfl ?_
    | (recorded_pass fact
       obtain ⟨_, _, eq⟩ := bind_ok fact
       obtain ⟨_, _, eq⟩ := bind_ok eq; cases eq)
  refine .bind (.const _ _ _ _) fun wide _ _ run => ?_
  obtain ⟨widened, same⟩ := widen_ok run
  cases same
  clear run
  simp only [Widened, absent] at widened
  subst widened
  refine .known rfl (.ite (fun _ => ?_) fun declared => absurd (by simp [absent]) declared)
  pair_stages
  all_goals
    obtain ⟨hc, computed, literal⟩ := own _ _ ⟨_, _, _, _, by assumption, by assumption, by assumption, by assumption⟩
    cases lit : RawExpr.bytesLit? _ with
    | none => obtain ⟨hm, held⟩ := computed lit; held_finish lit hc hm held body
    | some =>
      have lit := Option.isSome_of_eq_some lit
      literal_finish lit hc (literal lit)

section Potential
open HoistCallTailDecreases (Requests)
variable {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}

/-- Failure data of `e` needs no encoding of a reference. -/
def FlatData (C : Contract) (sc : ElabScope) (e : String) : Prop :=
  (sc.selfFrame || sc.retainFailureData) = true → ∀ d sig, errorSignature? C e = some (d, sig) →
    d.params.any (fun (_, T) => T matches .ref _) = false

/-- **`revert e(args);`**, where its data needs no encoding of a reference. -/
theorem anyRevertErr (out : Within C R p) (e : String) (args : List RawExpr) (sc st memo) (flat : FlatData C sc e)
    (low : ∀ Γ args', ErrorArgs C sc Γ e args args' → ∀ a ∈ args', ∀ i, Requests C R a i →
      p i sc < p (.stmt (.revertErr e args)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.revertErr e args) sc st memo :=
  anyRevertData (S := fun _ => True) out trivial e args sc st memo fun Γ args' prep => ⟨low Γ args' prep, fun _ _ _ h => by
    cases h with
    | issued _ here | held _ _ here => cases (flat here.kept _ _ here.found).symm.trans here.reference⟩

/-- **`require(c, e(args));`** at a declared error: the condition's requests and the
statements written in the two branches. -/
theorem anyRequireErr (out : Within C R p) (c : RawExpr) (e : String) (args : List RawExpr) (sc st memo)
    (declared : (lookupBy e C.errors).isSome = true)
    (low : ∀ Γ args' w c', Checked C sc Γ e c args args' w c' →
      (∀ i, Requests C R c' i → p i sc < p (.stmt (.requireErr c e args)) sc) ∧
      ∀ t els, w = (.ite · t els) → ∀ s, s ∈ t ∨ s ∈ els →
        p (.stmt s) {sc with top := false} < p (.stmt (.requireErr c e args)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.requireErr c e args) sc st memo :=
  requireErr_below c e args sc st memo declared fun args' w c' prep =>
    ⟨low_hoists out (low _ args' w c' prep).1, fun t els same s m _ _ =>
      under_branch rfl rfl rfl ((low _ args' w c' prep).2 t els same s m)⟩

/-- **`require(c, e(args));`** at an undeclared error: the condition's and the reason's
requests, the holder of a computed reason and the revert that reads it, or the revert with a
reason that the passes made literal. -/
theorem anyRequireCall (out : Within C R p) (c : RawExpr) (e : String) (args : List RawExpr) (sc st memo)
    (absent : lookupBy e C.errors = none)
    (low : ∀ Γ c' m', Undeclared C sc Γ e c args c' m' →
      (∀ i, Requests C R c' i ∨ Requests C R m' i → p i sc < p (.stmt (.requireErr c e args)) sc) ∧
      (∀ v x, R m' v → p (.stmt (holder "string" x v)) sc < p (.stmt (.requireErr c e args)) sc) ∧
      (m'.bytesLit?.isSome = true → p (.stmt (.revertReason m')) {sc with top := false} < p (.stmt (.requireErr c e args)) sc))
    (read : ∀ x, p (.stmt (.revertReason (.name x))) {sc with top := false} < p (.stmt (.requireErr c e args)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.requireErr c e args) sc st memo :=
  requireCall_below c e args sc st memo absent (fun c' m' prep =>
    ⟨low_hoists out fun i m => (low _ c' m' prep).1 i (.inl m),
      fun _ => ⟨low_hoists out fun i m => (low _ c' m' prep).1 i (.inr m), fun v _ _ _ _ run x _ _ =>
        Prod.Lex.right _ ((low _ c' m' prep).2.1 _ x (out m' sc v ⟨_, _, _, _, run⟩))⟩,
      fun lit _ _ => under_branch rfl rfl rfl ((low _ c' m' prep).2.2 lit)⟩)
    fun x _ _ => under_branch rfl rfl rfl (read x)
end Potential

end Solidity.ElabAgree.StmtDecreases
