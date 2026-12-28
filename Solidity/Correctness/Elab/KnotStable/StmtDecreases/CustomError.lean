import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Discard
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Reason

/-! `revert E(args);` and `require(c, E(args));`: the arguments are widened to the error's
byte types before the other passes. Where failure data is kept, an error with a reference
parameter is encoded by further statements, which are not bounded here. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence

/-- `args'` are `args` at the byte types of `e`'s parameters. -/
def Widened [FreshNames] (C : Contract) (Γ : ECtx) (e : String) (args args' : List RawExpr) : Prop :=
  match lookupBy e C.errors with
  | none => args' = args
  | some d => (d.params.zip args).mapM (fun ((n, _), a) =>
      toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a) = .ok args'

/-- The outcome of the passes on `revert e(args);`. -/
def ErrorArgs [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) (e : String) (args args' : List RawExpr) : Prop :=
  ∃ args₁ args₂ s₂ s₃, (RawStmt.revertErr e args).mapExprsM (RawExpr.orderNamed sc.funs) = .ok (.revertErr e args₁) ∧
    Widened C Γ e args₁ args₂ ∧ (RawStmt.revertErr e args₂).mapExprsM (fnPure C Γ) = .ok s₂ ∧
    bytesStmt C Γ s₂ = .ok s₃ ∧ s₃.mapExprsM (narrowPure C sc.unchecked Γ) = .ok (.revertErr e args')

/-- Failure data of `e` needs no encoding of a reference. -/
def FlatData (C : Contract) (sc : ElabScope) (e : String) : Prop :=
  (sc.selfFrame || sc.retainFailureData) = true → ∀ d sig, errorSignature? C e = some (d, sig) →
    d.params.any (fun (_, T) => T matches .ref _) = false

theorem mapM_lift {α β : Type} (f : α → Except String β) (xs : List α) {sc st memo out st' memo'}
    (run : (xs.mapM fun x => ElabM.lift (f x)) sc st memo = .ok ((out, st'), memo')) :
    xs.mapM f = .ok out ∧ st' = st := by
  induction xs generalizing st memo out st' memo' with
  | nil => cases run; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at run ⊢
    obtain ⟨⟨⟨v, st₁⟩, memo₁⟩, one, rest⟩ := bind_ok (x := ElabM.lift (f x) sc st memo) run
    obtain ⟨⟨⟨vs, st₂⟩, memo₂⟩, more, last⟩ := bind_ok (x := (xs.mapM fun x => ElabM.lift (f x)) sc st₁ memo₁) rest
    obtain ⟨head, rfl⟩ := lift_ok one
    obtain ⟨tail, rfl⟩ := ih more
    cases last
    rw [head]
    exact ⟨by rw [show xs.mapM f = _ from tail]; rfl, rfl⟩

/-- Production's widening of an error's arguments. -/
theorem widen_ok {C : Contract} [FreshNames] {e : String} {args : List RawExpr} {sc st memo out st' memo'}
    (run : (do
      let some d := lookupBy e C.errors | pure args
      unless d.params.length == args.length do
        throw s!"`{e}` takes {d.params.length} arguments, given {args.length}"
      let Γ ← ctx
      (d.params.zip args).mapM fun ((n, _), a) =>
        ElabM.lift (toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a) : ElabM (List RawExpr)) sc st memo =
          .ok ((out, st'), memo')) : Widened C st.1 e args out ∧ st' = st := by
  unfold Widened
  generalize lookupBy e C.errors = found at run ⊢
  cases found with
  | none => cases run; exact ⟨rfl, rfl⟩
  | some d =>
    by_cases arity : (d.params.length == args.length) = true
    · simp only [arity, if_true] at run
      refine mapM_lift (sc := sc) (memo := memo) (memo' := memo') (fun x => toBytesAt? C st.1 (lookupBy (x.1.1 ++ "#bytes") d.widths) x.2 x.2) (d.params.zip args) ?_
      exact run
    · simp only [arity] at run
      cases run

theorem keeps_mapM {α β : Type} {f : α → ElabM β} (h : ∀ a, Keeps (f a)) (xs : List α) : Keeps (xs.mapM f) := by
  induction xs with
  | nil => exact keeps_pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact keeps_bind (h x) fun _ => keeps_bind ih fun _ => keeps_pure _

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- `revert e(args);`, from a certificate of its final arm. -/
theorem revertErr_route (e : String) (args : List RawExpr) (sc st memo)
    (final : ∀ args', ErrorArgs C sc st.1 e args args' → ∀ st memo,
      Below C k B (fun K => (callBodyRec C K).elabStmt1 (.revertErr e args')) sc st memo) :
    Below C k B (fun K => knotF C K (.stmt (.revertErr e args))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' first
    | check_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  refine .bind (.const _ _ _ _) fun _ _ _ run => ?_
  obtain ⟨wide, same⟩ := widen_ok run
  cases same
  clear run
  repeat' first
    | check_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
    dsimp only
    split
    case h_2 => exact .refused _ _ _ _ _
    refine .ite (fun _ => ?_) fun _ => .refused _ _ _ _ _
    refine .known rfl (.bind (.const _ _ _ _) fun _ _ _ run => ?_)
    cases keeps_mapM (fun _ => by
      split
      · exact keeps_bind (keeps_lift _) fun _ => keeps_pure _
      · exact keeps_pure _) _ _ _ _ _ _ _ run
    clear run
    refine .bind (.const _ _ _ _) fun _ _ _ run => ?_
    cases keeps_loop _ (fun _ _ => by
      split
      · exact keeps_bind (keeps_throw _) fun _ => keeps_pure _
      · exact keeps_bind (keeps_pure _) fun _ => keeps_pure _) _ _ _ _ _ _ _ _ run
    clear run
    repeat' first
      | check_stage
      | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
    have arm := final _ ⟨_, _, _, _, by assumption, wide, by assumption, by assumption, by assumption⟩
    exact .bind (arm _ _) fun _ _ _ _ => .const _ _ _ _

end Solidity.ElabAgree.StmtDecreases
