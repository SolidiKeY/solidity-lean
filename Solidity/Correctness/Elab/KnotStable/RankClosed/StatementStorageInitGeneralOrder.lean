import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailCodings
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2.Preparation
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Call

/-! `declStorageInit` for `StatementCasesV2.StatementFamilies`. The selected trace
prepares a known callee's arguments or hoists the entire initializer. The final
arm checks a storage path or requests the remaining call's result, and follows
production's alias declaration and refusals. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementStorageInitGeneralOrder

open Semantics ElabV2 ElabAgree StmtTraceExistence StmtDecreases ElabControlProof
open HoistCallTailDecreases (Requests)
open AnyHoistV2 (WithinV2 low_hoistsV2)
open StmtArmConditional (StmtSelectedDecreasesAt)

variable {C : Contract} [FreshNames]

private theorem bytes_storage {Γ : ECtx} {T : RawTy} {x : String} {e : RawExpr} {s : RawStmt}
    (run : bytesStmt C Γ (.declStorage T x (some e)) = .ok s) :
    ∃ e', s = .declStorage T x (some e') := by
  obtain ⟨_, mapped, result⟩ := bind_ok run
  obtain ⟨_, mapped, shape⟩ := bind_ok mapped
  obtain ⟨_, _, eq⟩ := bind_ok mapped
  cases eq; cases shape; cases result
  exact ⟨_, rfl⟩

private theorem prepare_eq (K : DecodeKnot C) (T : RawTy) (x : String) (e : RawExpr) :
    (callBodyRec C K).hoistStmt (.declStorage T x (some e)) = (do
      if let .call f args := e then
        if (← read).funs.any (·.1 == f) then
          let (P, args) ← (callBodyRec C K).hoistCallArgs f args
          return (P, .declStorage T x (some (.call f args)))
      let (P, v) ← (callBodyRec C K).hoist e
      pure (P, .declStorage T x (some v))) := by
  rw [StmtConditional.statementPrepare_eq]
  unfold hoistStmtWith
  funext sc st memo
  have readScope : (readThe ElabScope : ElabM ElabScope) sc st memo = .ok ((sc, st), memo) := rfl
  cases e <;> simp only [RawStmt.mapExprsM, Option.mapM, ← bind_pure_comp, StateT.run, StateT.bind,
    StateT.lift, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, bind, pure,
    liftM, monadLift, MonadLift.monadLift, ReaderT.bind, ReaderT.pure, Except.bind, Except.pure,
    read, readScope]
  case call f args =>
    split
    · rfl
    · simp only [bind, pure, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure, Except.bind, Except.pure]
      generalize (callBodyRec C K).hoist (.call f args) sc st memo = outcome
      cases outcome <;> rfl
  all_goals
    generalize (callBodyRec C K).hoist _ sc st memo = outcome
    cases outcome <;> rfl

private theorem final_below {k : DecodeKnot C} {B : DecodeSite → Prop}
    (T : RawTy) (x : String) (v : RawExpr) (sc st memo)
    (result : ∀ f args, v = .call f args → ∀ ref, ((·.1) <$> elabTyW C T) = .ok (.ref ref) →
      ∀ st memo, B ⟨.callRet f args none 256 false false false false, sc, st, memo⟩) :
    Below C k B (fun K => elabStmt1With C (callBodyRec C K) (.declStorage T x (some v))) sc st memo := by
  cases v <;> try exact .const _ _ _ _
  rename_i f args
  unfold elabStmt1With
  refine .bind (.const _ _ _ _) fun t _ _ run => ?_
  obtain ⟨typed, _⟩ := lift_ok run
  split
  · refine .bind (elabStorageCall_below f args _ _ sc _ _ (result f args rfl _ typed _ _))
      fun _ _ _ _ => .const _ _ _ _
  · exact .const _ _ _ _

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α} {R : RawExpr → RawExpr → Prop}

/-- The two sources of an outer call after storage initializer hoisting. -/
inductive ResultCall (R : RawExpr → RawExpr → Prop) (sc : ElabScope) :
    RawExpr → String → List RawExpr → Prop where
  | ordinary {e f args} (whole : ∀ g as, e = .call g as → sc.funs.any (·.1 == g) = false)
      (output : R e (.call f args)) : ResultCall R sc e f args
  | retained {f args as} (known : sc.funs.any (·.1 == f) = true)
      (aligned : TailCodings.Aligned R args as) (prepared : HoistCallTailDecreases.Prepared R args as)
      (length : as.length ≤ args.length) :
      ResultCall R sc (.call f args) f as

/-- The initialized storage-declaration field, assuming the comparisons for the
selected preparation route and the remaining result call at the statement reader. -/
theorem declStorageInit (out : WithinV2 C R p) (T : RawTy) (x : String) (e : RawExpr) (sc st memo)
    (whole : ∀ e', Prepared C sc st.1 (.declStorage T x (some e)) (.declStorage T x (some e')) →
      (∀ f args, e' = .call f args → sc.funs.any (·.1 == f) = false) →
      ∀ i, Requests C R e' i → WellFoundedRelation.rel (p i sc) (p (.stmt (.declStorage T x (some e))) sc))
    (argument : ∀ f args, Prepared C sc st.1 (.declStorage T x (some e)) (.declStorage T x (some (.call f args))) →
      sc.funs.any (·.1 == f) = true → ∀ a ∈ args, ∀ i, Requests C R a i →
        WellFoundedRelation.rel (p i sc) (p (.stmt (.declStorage T x (some e))) sc))
    (lateCopy : ∀ f args, Prepared C sc st.1 (.declStorage T x (some e)) (.declStorage T x (some (.call f args))) →
      sc.funs.any (·.1 == f) = true → C.evalOrder.binaryLeftToRight = true → ∀ U y z,
        WellFoundedRelation.rel (p (.stmt (.declMemory U y (some (.name z)))) sc)
          (p (.stmt (.declStorage T x (some e))) sc))
    (result : ∀ e', Prepared C sc st.1 (.declStorage T x (some e)) (.declStorage T x (some e')) →
      ∀ f args, ResultCall R sc e' f args → ∀ Γ ref widths,
        elabTyW C T = .ok (.ref ref, widths) → shapeCheck C Γ widths (.call f args) = .ok () →
        WellFoundedRelation.rel (p (.callRet f args none 256 false false false false) sc)
          (p (.stmt (.declStorage T x (some e))) sc)) :
    StmtSelectedDecreasesAt C p (.declStorage T x (some e)) sc st memo := by
  let k := knotWith (ElabV3.weightedRank C p) C
  let B := ReceiverPushDecreasesV2.UnderV2 C p (.declStorage T x (some e)) sc
  have outputs (r : RawExpr) : Obs ((callBodyRec C k).hoist r) (fun v => R r v.2) :=
    fun scope st memo v st' memo' run => out r scope v ⟨st, memo, st', memo', run⟩
  have prepare (e' : RawExpr)
      (prep : Prepared C sc st.1 (.declStorage T x (some e)) (.declStorage T x (some e')))
      (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (state store)
      (tail : ∀ P v state store, (∀ f args, v = .call f args → ResultCall R sc e' f args) →
        Below C k B (fun K => G K (P, .declStorage T x (some v))) sc state store) :
      Below C k B (fun K => (callBodyRec C K).hoistStmt (.declStorage T x (some e')) >>= G K) sc state store := by
    have ordinary (no : ∀ f args, e' = .call f args → sc.funs.any (·.1 == f) = false) (state store) :
        Below C k B (fun K => (callBodyRec C K).hoist e' >>= fun v =>
          G K (v.1, .declStorage T x (some v.2))) sc state store :=
      .bind (low_hoistsV2 out (whole e' prep no) state store) fun v state' store' run =>
        tail v.1 v.2 state' store' fun f args eq => .ordinary no (eq ▸ outputs e' _ _ _ _ _ _ run)
    simp only [prepare_eq]
    cases e' <;> try (simp only [bind_assoc, pure_bind]; exact ordinary (by intros; contradiction) _ _)
    rename_i f args
    simp only [bind_assoc]
    refine .bind (.const _ _ _ _) fun scope state store readScope => ?_
    cases readScope
    refine choose_bind (fun known => ?_) (fun unknown => ?_) <;> simp only [bind_assoc, pure_bind]
    · have covered := HoistCallTailDecreases.arguments_coveredV2 (C := C) (k := k) (P := B) (sc := sc)
        (fun K => (callBodyRec C K).hoist) f args state store
        (fun a ha state store => (HoistCallTailDecreases.hoist_covered outputs a sc state store).mono
          fun ⟨i, _, _, _⟩ ⟨same, request⟩ => by
            cases same
            exact ReceiverPushDecreasesV2.underV2_request request (argument f args prep known a ha i request))
        (fun schedule _ U y z _ _ => Prod.Lex.right _ (lateCopy f args prep known schedule U y z))
      obtain ⟨sites, trace, below⟩ := covered
      refine .bind ⟨sites, .ofV1 trace, below⟩ fun v _ _ run => tail v.1 (.call f v.2) _ _ ?_
      intro g as eq
      cases eq
      exact .retained known (TailCodings.aligned_of_outputs outputs _ f args _ _ _ _ _ _ run)
        (HoistCallTailDecreases.prepared_of_outputs outputs _ f args _ _ _ _ _ _ run)
        (HoistCallTailDecreases.prepared_length _ _ f args _ _ _ _ _ _ run)
    · exact ordinary (by intro g as eq; cases eq; exact Bool.eq_false_iff.mpr unknown) _ _
  change Below C k B (fun K => knotF C K (.stmt (.declStorage T x (some e)))) sc st memo
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' first
    | (recorded_pass fact; obtain ⟨_, eq⟩ := bytes_storage fact; cases eq)
    | check_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
    refine prepare _ own_recorded _ _ _ fun _ v state _ call => ?_
    refine .known (v := state.1) rfl ?_
    refine .bind (.const _ _ _ _) fun ty _ _ checkedType => ?_
    obtain ⟨parsed, same⟩ := lift_ok checkedType
    cases same
    refine .bind (.const _ _ _ _) fun checked _ _ checkedShape => ?_
    obtain ⟨shape, _⟩ := lift_ok checkedShape
    cases checked
    refine .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_)
      fun _ _ _ _ => .const _ _ _ _
    refine final_below T x v sc _ _ fun f args eq ref typed _ _ => Prod.Lex.right _ ?_
    have typeEq : ty.1 = .ref ref := by
      rw [parsed] at typed
      exact Except.ok.inj typed
    exact result _ own_recorded f args (call f args eq) state.1 ref ty.2
      (by rw [parsed, ← typeEq]) (eq ▸ shape)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementStorageInitGeneralOrder.declStorageInit'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declStorageInit

end Solidity.ElabKnotLaws.RankClosed.StatementStorageInitGeneralOrder
