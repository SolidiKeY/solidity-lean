import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2.Preparation
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Transfer

/-!
# Selected decreases before a multi-argument push refuses

`pushMany` supplies the pointwise certificate for `StatementCasesV2.pushMany` in
any decidable well-founded order. The pure passes may pack the callee, in which
case no callback is needed. A prepared getter hoists its own arguments, including
guarded late copies. A prepared ordinary receiver is hoisted before the push
arguments. Both schedules retain at least two push arguments, so the final arm
needs no callback. The comparisons are at the original statement reader.
-/

namespace Solidity.ElabKnotLaws.RankClosed.StatementPushManyGeneralOrder
open Semantics ElabV2 ElabAgree
open StmtArmConditional StmtDecreases
open AnyHoistV2 (WithinV2 low_hoistsV2)
open HoistCallTailDecreases (Requests arguments_coveredV2)
open ElabControlProof (Obs obs_any obs_bind obs_pure)

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

private abbrev pushStmt (b : RawExpr) (as : List RawExpr) : RawStmt := .call (.field b "push") as

-- Every successful expression-map pass keeps the first two argument positions.
omit [FreshNames] in
private theorem mapCall {f : RawExpr → Except String RawExpr} {callee a a' args s}
    (h : (RawStmt.call callee (a :: a' :: args)).mapExprsM f = .ok s) :
    ∃ callee' b b' bs, s = .call callee' (b :: b' :: bs) ∧ f callee = .ok callee' := by
  obtain ⟨_, head, run⟩ := bind_ok h
  obtain ⟨_, args, eq⟩ := bind_ok run
  rw [List.mapM_cons] at args
  obtain ⟨_, _, args⟩ := bind_ok args
  obtain ⟨_, args, eq'⟩ := bind_ok args
  rw [List.mapM_cons] at args
  obtain ⟨_, _, args⟩ := bind_ok args
  obtain ⟨_, _, eq''⟩ := bind_ok args
  cases eq''; cases eq'; cases eq
  exact ⟨_, _, _, _, rfl, head⟩

set_option smartUnfolding false in
private theorem bytesCall {Γ : ECtx} {f a a' args s}
    (shape : MemberCallee "push" f)
    (h : bytesStmt C Γ (.call f (a :: a' :: args)) = .ok s) :
    ∃ f' b b' bs, s = .call f' (b :: b' :: bs) ∧ MemberCallee "push" f' := by
  obtain ⟨_, mapped, run⟩ := bind_ok h
  obtain ⟨_, _, _, _, rfl, head⟩ := mapCall mapped
  have shape' := bytesPure_member (.inr (.inl rfl)) shape head
  rcases shape with ⟨e, rfl⟩ | ⟨op, l, r, rfl⟩ <;> cases run <;> exact ⟨_, _, _, _, rfl, shape'⟩

private theorem hoistCons (H : RawExpr → ElabM (SProg C × RawExpr)) (a : RawExpr)
    (args : List RawExpr) {Q : List RawExpr → Prop}
    (tail : Obs (hoistArgsWith C H args) fun out => Q out.2) :
    Obs (hoistArgsWith C H (a :: args)) fun out => ∃ b bs, out.2 = b :: bs ∧ Q bs := by
  unfold hoistArgsWith
  refine obs_any ?_
  rintro ⟨P, e⟩
  dsimp only
  refine iteInduction (motive := (Obs · _)) (fun _ => ?_) (fun _ => ?_)
  all_goals refine obs_any ?_
  all_goals
    rintro ⟨Pc, b⟩
    exact obs_bind tail fun ⟨Q, bs⟩ h => obs_pure ⟨b, bs, rfl, h⟩

-- The two leading arguments survive the ordinary argument hoister.
private theorem hoistMany (H : RawExpr → ElabM (SProg C × RawExpr)) (a a' : RawExpr) (args : List RawExpr) :
    Obs (hoistArgsWith C H (a :: a' :: args)) fun out => ∃ b b' bs, out.2 = b :: b' :: bs := by
  intro sc st memo out st' memo' run
  obtain ⟨b, _, eq, b', bs, rfl, _⟩ := hoistCons H a (a' :: args)
    (Q := fun as => ∃ b bs, as = b :: bs ∧ True)
    (hoistCons H a' args (Q := fun _ => True) (fun _ _ _ _ _ _ _ => trivial)) sc st memo out st' memo' run
  exact ⟨b, b', bs, eq⟩

set_option smartUnfolding false in
private theorem final (r a a' : RawExpr) (args : List RawExpr) (sc st memo) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (pushStmt r (a :: a' :: args))) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  cases r <;> exact .const _ _ _ _

private theorem getterShape (K : DecodeKnot C) (f : String) (as args : List RawExpr) :
    (callBodyRec C K).hoistStmt (pushStmt (.call f as) args) =
      hoistCallArgsWith C (callBodyRec C K).hoist (fun s => K (.stmt s)) f as >>= fun v =>
        pure (v.1, pushStmt (.call f v.2) args) := by
  rw [StmtConditional.statementPrepare_eq]; rfl

private theorem ordinaryShape (K : DecodeKnot C) {r : RawExpr} (args : List RawExpr)
    (ordinary : ∀ f as, r ≠ .call f as) :
    (callBodyRec C K).hoistStmt (pushStmt r args) = (callBodyRec C K).hoist r >>= fun v =>
      captureBefore C v.2 args >>= fun w => hoistArgsWith C (callBodyRec C K).hoist args >>= fun u =>
        pure (v.1 ++ w.1 ++ u.1, pushStmt w.2 u.2) := by
  rw [StmtConditional.statementPrepare_eq]
  cases r <;> first | exact (ordinary _ _ rfl).elim | rfl

private theorem entry (r a a' : RawExpr) (args : List RawExpr) (sc st memo)
    (getter : ∀ f as b b' bs, Prepared C sc st.1 (pushStmt r (a :: a' :: args))
        (pushStmt (.call f as) (b :: b' :: bs)) → ∀ st memo,
      Below C k B (fun K => hoistCallArgsWith C (callBodyRec C K).hoist (fun s => K (.stmt s)) f as)
        sc st memo)
    (ordinary : ∀ e b b' bs, (∀ f as, e ≠ .call f as) →
      Prepared C sc st.1 (pushStmt r (a :: a' :: args)) (pushStmt e (b :: b' :: bs)) →
      Hoists k B sc e ∧ ∀ x ∈ b :: b' :: bs, Hoists k B sc x) :
    Below C k B (fun K => knotF C K (.stmt (pushStmt r (a :: a' :: args)))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat refine Below.known rfl ?_
  recorded_pass one
  obtain ⟨_, _, _, _, rfl, head⟩ := mapCall one
  obtain ⟨_, rfl⟩ := orderNamed_field head
  clear head
  repeat refine Below.known rfl ?_
  split <;> rename_i eq
  all_goals first
    | (cases eq; rw [if_neg (by simp [builtinMember])])
    | (cases eq; done)
    | clear eq
  all_goals
    repeat refine Below.known rfl ?_
    recorded_pass two
    obtain ⟨_, _, _, _, rfl, head⟩ := mapCall two
    have shape := fnPure_member (.inr (.inl rfl)) head
    clear head
    repeat refine Below.known rfl ?_
    recorded_pass three
    obtain ⟨_, _, _, _, rfl, shape⟩ := bytesCall shape three
    rcases shape with ⟨e, rfl⟩ | ⟨op, l, u, rfl⟩
    all_goals
      repeat refine Below.known rfl ?_
      refine Below.ite (fun _ => ?_) (fun _ => ?_)
    all_goals
      repeat refine Below.known rfl ?_
      check_stage
      repeat refine Below.known rfl ?_
      recorded_pass four
      obtain ⟨_, _, _, _, rfl, head⟩ := mapCall four
      first
      | (have refusal := narrow_computed head
         refine computed_below _ _ refusal _ _ _ _ fun _ _ => ?_
         repeat refine Below.known rfl ?_
         exact .bind (computed_final _ _ refusal _ _ _) fun _ _ _ _ => .const _ _ _ _)
      | (rw [narrowPure_field] at head
         obtain ⟨e, _, eq⟩ := bind_ok head; cases eq
         by_cases call : ∃ f as, e = .call f as
         · obtain ⟨f, as, rfl⟩ := call
           have h := getter f as _ _ _ ⟨_, _, _, one, two, three, four⟩
           simp only [getterShape, bind_assoc, pure_bind]
           refine .bind (h _ _) fun _ _ _ _ => ?_
           refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
           refine .bind (final _ _ _ _ _ _ _) fun _ _ _ _ => ?_
           target_finish
         · have noncall (f as) (eq : e = .call f as) : False := call ⟨f, as, eq⟩
           have h := ordinary e _ _ _ noncall ⟨_, _, _, one, two, three, four⟩
           simp only [ordinaryShape _ _ noncall, bind_assoc, pure_bind]
           refine .bind (h.1 _ _) fun _ _ _ _ => ?_
           refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
           refine .bind (hoistArgs_below _ h.2 _ _) fun w _ _ run => ?_
           obtain ⟨_, _, _, eq⟩ := hoistMany _ _ _ _ _ _ _ _ _ _ run
           rw [eq]
           refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
           refine .bind (final _ _ _ _ _ _ _) fun _ _ _ _ => ?_
           target_finish)

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α} {R : RawExpr → RawExpr → Prop}

/-- Decrease for the at-least-two-argument entry, with comparisons for the
getter's argument preparation or the ordinary receiver and push arguments. -/
theorem pushMany (out : WithinV2 C R p) (r a a' : RawExpr) (args : List RawExpr) (sc st memo)
    (getterArgs : ∀ f as b b' bs, Prepared C sc st.1 (pushStmt r (a :: a' :: args))
        (pushStmt (.call f as) (b :: b' :: bs)) → ∀ e ∈ as, ∀ i, Requests C R e i →
      WellFoundedRelation.rel (p i sc) (p (.stmt (pushStmt r (a :: a' :: args))) sc))
    (lateCopy : ∀ f as b b' bs, Prepared C sc st.1 (pushStmt r (a :: a' :: args))
        (pushStmt (.call f as) (b :: b' :: bs)) →
      C.evalOrder.binaryLeftToRight = true → f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
      ∀ T y x, WellFoundedRelation.rel (p (.stmt (.declMemory T y (some (.name x)))) sc)
        (p (.stmt (pushStmt r (a :: a' :: args))) sc))
    (ordinary : ∀ e b b' bs, (∀ f as, e ≠ .call f as) →
      Prepared C sc st.1 (pushStmt r (a :: a' :: args)) (pushStmt e (b :: b' :: bs)) →
      ∀ x ∈ e :: b :: b' :: bs, ∀ i, Requests C R x i →
        WellFoundedRelation.rel (p i sc) (p (.stmt (pushStmt r (a :: a' :: args))) sc)) :
    StmtSelectedDecreasesAt C p (pushStmt r (a :: a' :: args)) sc st memo := by
  refine entry r a a' args sc st memo ?_ ?_
  · intro f as b b' bs prep st memo
    have h := arguments_coveredV2 (k := knotWith (ElabV3.weightedRank C p) C)
      (P := Under C p (pushStmt r (a :: a' :: args)) sc) (fun K => (callBodyRec C K).hoist) f as st memo
      (fun e he st memo => (HoistCallTailDecreases.hoist_covered
        (fun e sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩) e sc st memo).mono
          (fun ⟨i, _, _, _⟩ ⟨same, req⟩ => by
            cases same
            exact ReceiverPushDecreasesV2.underV2_request req (getterArgs f as b b' bs prep e he i req)))
      (fun order known T y x _ _ => Prod.Lex.right _ (lateCopy f as b b' bs prep order known T y x))
    obtain ⟨sites, trace, all⟩ := h
    exact ⟨sites, .ofV1 trace, all⟩
  · intro e b b' bs noncall prep
    have h := ordinary e b b' bs noncall prep
    exact ⟨low_hoistsV2 out (h e List.mem_cons_self),
      fun x hx => low_hoistsV2 out (h x (List.mem_cons_of_mem _ hx))⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementPushManyGeneralOrder.pushMany' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushMany

end Solidity.ElabKnotLaws.RankClosed.StatementPushManyGeneralOrder
