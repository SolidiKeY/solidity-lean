import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Call

/-! The member and computed-call families of `StatementCasesV2` in the order of
`AnyHoistV2`. The comparisons refer to the original statement and reader, including
the builtin evaluation path and the result request generated at `callValueName`.
The argument preparer retains capture and deferral. On the deferred path the
callee capture belongs to the Call arm of that generated request. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementComputedCallGeneralOrder

open Semantics ElabV2 ElabAgree
open ElabAgree.StmtDecreases
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.HoistCallTailDecreases (Requests)
open AnyHoistV2 (WithinV2)
open ElabAgree.StmtTraceExistence (DecodeReachedV2)
open ElabAgree.ReceiverPushDecreasesV2 (underV2_request)

private theorem orderComputed {f g : RawExpr} {fs : List (Name × FunDecl)}
    (form : computed f = true) (run : f.orderNamed fs = .ok g) : computed g = true := by
  obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + f.fuel = n + 1 :=
    ⟨_, (Nat.sub_add_cancel (by simp only [RawExpr.mapMSlack]; omega)).symm⟩
  unfold RawExpr.orderNamed RawExpr.mapM at run
  rw [fuel, RawExpr.mapMFuel_succ] at run
  obtain ⟨mid, step, rest⟩ := bind_ok run
  have shape : computed mid = true := by
    clear rest
    cases f <;> simp only [] at step
    all_goals first
      | (cases step; exact form)
      | (repeat' first
          | (change Except.error _ = Except.ok mid at step; cases step)
          | (cases step; rfl)
          | simp only [pure_bind] at step
          | split at step)
  cases mid <;> simp only [] at rest
  all_goals
    repeat' obtain ⟨_, _, rest⟩ := bind_ok rest
    cases rest
    exact shape

/-- Successful source passes for a call, recording the statement selected after ordering, builtin
recognition and callee lowering. `routed` precedes function-value and byte preprocessing. -/
def PreparedCall [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx)
    (s routed ready : RawStmt) : Prop :=
  ∃ ordered beforeBytes beforeNarrow n memo nextMemo,
    s.mapExprsM (RawExpr.orderNamed sc.funs) = .ok ordered ∧
    entryValue (entryBuiltin C ordered) = routed ∧
    entryFn C routed sc (Γ, n) memo = .ok ((beforeBytes, (Γ, n)), nextMemo) ∧
    bytesStmt C Γ beforeBytes = .ok beforeNarrow ∧
    beforeNarrow.mapExprsM (narrowPure C sc.unchecked Γ) = .ok ready

variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α}

private abbrev measured (C : Contract) [FreshNames] (p : Call → ElabScope → α) :=
  knotWith (ElabV3.weightedRank C p) C
private abbrev indirect := RawStmt.call (RawExpr.name callValueName)
private abbrev preparer (C : Contract) [FreshNames] (K : DecodeKnot C) :=
  (callBodyRec C K).hoistCallArgs callValueName
private abbrev discarder (C : Contract) [FreshNames] (K : DecodeKnot C) (es : List RawExpr) :=
  eagerArgsWith C (callBodyRec C K).hoist es true

/-- The comparisons for the two production routes. The generated result uses the arguments
returned by the actual preparer. A late copy is charged only if that preparer reaches its site. -/
structure Comparisons (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → α) (s : RawStmt) (sc : ElabScope) (Γ : ECtx) : Prop where
  builtin : ∀ es es', PreparedCall C sc Γ s (.eval es) (.eval es') →
    ∀ e ∈ es', ∀ i, Requests C R e i → ∀ st memo next nextMemo,
    DecodeReachedV2 (measured C p) (fun K => discarder C K es') sc st memo ⟨i, sc, next, nextMemo⟩ →
    WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)
  argument : ∀ as as', PreparedCall C sc Γ s (indirect as) (indirect as') →
    ∀ e ∈ as', ∀ i, Requests C R e i → ∀ st memo next nextMemo,
    DecodeReached (measured C p) (fun K => preparer C K as') sc st memo ⟨i, sc, next, nextMemo⟩ →
    WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)
  lateCopy : ∀ as as', PreparedCall C sc Γ s (indirect as) (indirect as') →
    ∀ T y x st memo next nextMemo,
    DecodeReached (measured C p) (fun K => preparer C K as') sc st memo
      ⟨.stmt (.declMemory T y (some (.name x))), sc, next, nextMemo⟩ →
    WellFoundedRelation.rel (p (.stmt (.declMemory T y (some (.name x)))) sc) (p (.stmt s) sc)
  dispatch : ∀ as as', PreparedCall C sc Γ s (indirect as) (indirect as') →
    ∀ st memo P actual next nextMemo,
    preparer C (measured C p) as' sc st memo = .ok (((P, actual), next), nextMemo) →
    WellFoundedRelation.rel (p (.callRet callValueName actual none 256 false false false false) sc)
      (p (.stmt s) sc)

private theorem hoistRequests (out : WithinV2 C R p) (e : RawExpr) (sc st memo) :
    HoistSlice.Covered C (measured C p) (fun K => (callBodyRec C K).hoist e) sc st memo
      (fun site => site.scope = sc ∧ Requests C R e site.entry) :=
  HoistCallTailDecreases.hoist_covered
    (fun e reader state store o state' store' run => out e reader o ⟨state, store, state', store', run⟩)
    e sc st memo

private theorem evalBuiltin {s : RawStmt} {sc : ElabScope} {Γ : ECtx} {es ready}
    (out : WithinV2 C R p) (low : Comparisons C R p s sc Γ)
    (prep : PreparedCall C sc Γ s (.eval es) (.eval ready)) (st memo) :
    Below C (measured C p) (Under C p s sc) (fun K => discarder C K ready) sc st memo := by
  let Own (site : DecodeSite) : Prop :=
    site.scope = sc ∧ ∃ e ∈ ready, Requests C R e site.entry
  have bounded (e) (mem : e ∈ ready) : Hoists (measured C p) Own sc e := fun st memo => by
    obtain ⟨sites, trace, covers⟩ := hoistRequests out e sc st memo
    exact ⟨sites, .ofV1 trace, fun site hs => ⟨(covers site hs).1, e, mem, (covers site hs).2⟩⟩
  obtain ⟨sites, trace, covers⟩ := eager_hoists ready true [] sc bounded st memo
  refine ⟨sites, trace, ?_⟩
  intro site hs
  obtain ⟨same, e, mem, req⟩ := covers site hs
  rcases site with ⟨i, reader, next, nextMemo⟩
  cases same
  exact underV2_request req (low.builtin _ _ prep e mem i req st memo next nextMemo ⟨sites, trace, hs⟩)

private theorem prepareIndirect {s : RawStmt} {sc : ElabScope} {Γ : ECtx} {as as'}
    (out : WithinV2 C R p) (low : Comparisons C R p s sc Γ)
    (prep : PreparedCall C sc Γ s (indirect as) (indirect as')) (st memo) :
    Below C (measured C p) (Under C p s sc) (fun K => preparer C K as') sc st memo := by
  let Late (site : DecodeSite) : Prop := ∃ T y x,
    site.scope = sc ∧ site.entry = .stmt (.declMemory T y (some (.name x)))
  let Own (site : DecodeSite) : Prop := site.scope = sc ∧ ∃ e ∈ as', Requests C R e site.entry
  obtain ⟨sites, traced, covered⟩ := HoistCallTailDecreases.arguments_covered
    (k := measured C p) (sc := sc)
    (fun K => (callBodyRec C K).hoist) callValueName as' st memo
    (P := fun site => Own site ∨ Late site)
    (fun e he st memo => (hoistRequests out e sc st memo).mono
      fun _ ⟨same, req⟩ => .inl ⟨same, e, he, req⟩)
    (fun T y x _ _ => .inr ⟨T, y, x, rfl, rfl⟩)
  refine ⟨sites, .ofV1 traced, ?_⟩
  intro site hs
  rcases site with ⟨i, reader, next, nextMemo⟩
  rcases covered _ hs with ⟨same, e, mem, req⟩ | ⟨T, y, x, same, request⟩
  · cases same
    exact underV2_request req (low.argument _ _ prep e mem i req st memo next nextMemo ⟨sites, traced, hs⟩)
  · cases same
    cases request
    exact Prod.Lex.right _ (low.lateCopy _ _ prep T y x st memo next nextMemo ⟨sites, traced, hs⟩)

private theorem indirect_shape (args : List RawExpr) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (indirect args) = preparer C K args >>= fun v =>
      pure (v.1, indirect v.2) := by
  rw [StmtConditional.statementPrepare_eq]
  unfold hoistStmtWith
  dsimp only
  simp only [show (byteBuiltin callValueName || callValueName == "erc7201") = false from by decide,
    show ModOp.ofName? callValueName = none from by decide, Bool.false_eq_true, if_false,
    pure_bind, ite_self]
  rfl

private theorem indirect_final {k : DecodeKnot C} {B : DecodeSite → Prop} (args : List RawExpr)
    (sc st memo) (h : B ⟨.callRet callValueName args none 256 false false false false, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (indirect args)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  exact elabCall_below callValueName args none 256 false sc st memo h

omit [FreshNames] in
private theorem memberRoute (b : RawExpr) (m : String) (as : List RawExpr)
    (push : m ≠ "push") (pop : m ≠ "pop") (transfer : m ≠ "transfer") :
    (∃ es, entryValue (entryBuiltin C (.call (.field b m) as)) = .eval es) ∨
    entryValue (entryBuiltin C (.call (.field b m) as)) = indirect (.field b m :: as) := by
  cases b <;> simp only [entryBuiltin]
  case name n =>
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr (by simp [entryValue, push, pop, transfer])
  all_goals exact .inr (by simp [entryValue, push, pop, transfer])

omit [FreshNames] in
private theorem computedRoute (f : RawExpr) (as : List RawExpr) (h : computed f = true) :
    entryValue (entryBuiltin C (.call f as)) = indirect (f :: as) := by
  cases f <;> first | rfl | cases h

private theorem entry_indirect (as : List RawExpr) (sc st memo) {s : RawStmt} {next nextMemo}
    (run : entryFn C (indirect as) sc st memo = .ok ((s, next), nextMemo)) :
    ∃ args, s = indirect args ∧ next = st := by
  unfold entryFn at run
  simp only [beq_self_eq_true, if_true, pure_bind] at run
  change ((ElabM.lift (fnPure C st.1 (.call callValueName as)) >>= fun v =>
    match v with | .call _ xs => pure (indirect xs) | _ => pure (indirect as)) : ElabM RawStmt) sc st memo = _ at run
  generalize fnPure C st.1 (.call callValueName as) = result at run
  cases result with
  | error _ => cases run
  | ok v => cases v <;> cases run <;> exact ⟨_, rfl, rfl⟩

private theorem bytes_indirect (Γ : ECtx) (as : List RawExpr) {s : RawStmt}
    (run : bytesStmt C Γ (indirect as) = .ok s) : ∃ args, s = indirect args := by
  unfold bytesStmt at run
  obtain ⟨_, inner, eq⟩ := bind_ok run
  cases eq
  simp only [RawStmt.mapExprsM, (bytesPure_other C Γ).2.1, pure_bind] at inner
  obtain ⟨_, _, eq⟩ := bind_ok inner
  cases eq
  exact ⟨_, rfl⟩

private theorem narrow_indirect (Γ : ECtx) (unc : Bool) (as : List RawExpr) {s : RawStmt}
    (run : (indirect as).mapExprsM (narrowPure C unc Γ) = .ok s) : ∃ args, s = indirect args := by
  simp only [RawStmt.mapExprsM, (narrowPure_other C unc Γ).2.1, pure_bind] at run
  obtain ⟨_, _, eq⟩ := bind_ok run
  cases eq
  exact ⟨_, rfl⟩

omit [FreshNames] in
private theorem mapEval {F : RawExpr → Except String RawExpr} (es : List RawExpr) {s : RawStmt}
    (run : (RawStmt.eval es).mapExprsM F = .ok s) : ∃ es', s = .eval es' := by
  obtain ⟨_, _, eq⟩ := bind_ok run
  cases eq
  exact ⟨_, rfl⟩

private theorem bytes_eval (Γ : ECtx) (es : List RawExpr) {s : RawStmt}
    (run : bytesStmt C Γ (.eval es) = .ok s) : ∃ es', s = .eval es' := by
  obtain ⟨_, inner, eq⟩ := bind_ok run
  cases eq
  exact mapEval es inner

-- Retain the continuation itself from the definitional decomposition of
-- `elabStmtPWith_entry_decomposition`, so its reached arms can be certified.
private def entrySuffix (rc : ElabRec C) :
    { next : RawStmt → ElabM (SProg C) // ∀ s,
      elabStmtPWith C rc s = entryGuarded C rc s next } := by
  refine ⟨?next, fun s => ?proof⟩
  case proof => rfl

private theorem routedBelow (f : RawExpr) (as : List RawExpr) (sc st memo)
    (route : ∀ g bs, (RawStmt.call f as).mapExprsM (RawExpr.orderNamed sc.funs) = .ok (.call g bs) →
      (∃ es, entryValue (entryBuiltin C (.call g bs)) = .eval es) ∨
      (∃ cs, entryValue (entryBuiltin C (.call g bs)) = indirect cs))
    (out : WithinV2 C R p) (low : Comparisons C R p (.call f as) sc st.1) :
    StmtSelectedDecreasesAt C p (.call f as) sc st memo := by
  refine Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  refine Below.transfer (G := fun K =>
    entryGuarded C (callBodyRec C K) (.call f as) (entrySuffix (callBodyRec C K)).1)
    (fun K => congrFun (congrFun (congrFun ((entrySuffix (callBodyRec C K)).2 _) sc) st) memo) ?_
  unfold entryGuarded
  simp only [entryPrefixK_eq]
  unfold entryPrefix
  simp only [bind_assoc]
  repeat refine Below.known rfl ?_
  recorded_pass ordered
  obtain ⟨g, _, rest⟩ := bind_ok ordered
  obtain ⟨bs, _, eq⟩ := bind_ok rest
  cases eq
  have paths := route g bs ordered
  repeat refine Below.known rfl ?_
  rcases paths with ⟨es, path⟩ | ⟨cs, path⟩
  · rw [path]
    refine Below.bind (Below.const (entryFn C (.eval es)) _ _ _) fun _ _ _ fns => ?_
    obtain ⟨mapped, same⟩ := lift_ok (sc := sc) fns
    cases same
    obtain ⟨es', rfl⟩ := mapEval _ mapped
    dsimp only [entrySuffix]
    repeat refine Below.known rfl ?_
    recorded_pass bytes
    obtain ⟨es'', rfl⟩ := bytes_eval _ _ bytes
    repeat refine Below.known rfl ?_
    refine Below.ite (fun _ => ?_) (fun _ => ?_)
    all_goals
      repeat refine Below.known rfl ?_
      check_stage
      repeat refine Below.known rfl ?_
      recorded_pass narrow
      obtain ⟨ready, rfl⟩ := mapEval _ narrow
      have prep : PreparedCall C sc st.1 (.call f as) (.eval es) (.eval ready) :=
        ⟨_, _, _, _, _, _, ordered, path, fns, bytes, narrow⟩
      simp only [eval_shape, bind_assoc, pure_bind]
      refine .bind (evalBuiltin out low prep _ _) fun _ _ _ _ => ?_
      target_finish
  · rw [path]
    refine Below.bind (Below.const (entryFn C (indirect cs)) _ _ _) fun _ _ _ fns => ?_
    obtain ⟨ds, rfl, same⟩ := entry_indirect _ _ _ _ fns
    cases same
    dsimp only [entrySuffix]
    repeat refine Below.known rfl ?_
    recorded_pass bytes
    obtain ⟨es, rfl⟩ := bytes_indirect _ _ bytes
    repeat refine Below.known rfl ?_
    refine Below.ite (fun _ => ?_) (fun _ => ?_)
    all_goals
      repeat refine Below.known rfl ?_
      check_stage
      repeat refine Below.known rfl ?_
      recorded_pass narrow
      obtain ⟨ready, rfl⟩ := narrow_indirect _ _ _ narrow
      have prep : PreparedCall C sc st.1 (.call f as) (indirect cs) (indirect ready) :=
        ⟨_, _, _, _, _, _, ordered, path, fns, bytes, narrow⟩
      simp only [indirect_shape, bind_assoc, pure_bind]
      refine .bind (prepareIndirect out low prep _ _) fun v st' memo' run => ?_
      refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      refine .bind (indirect_final _ _ _ _ (Prod.Lex.right _
        (low.dispatch _ _ prep _ _ v.1 v.2 st' memo' run))) fun _ _ _ _ => ?_
      target_finish

/-- The `StatementCasesV2.callMember` entry. The member guard is tested on the original member;
ordering preserves that name. A reached builtin takes the evaluation route. -/
theorem callMember (b : RawExpr) (m : String) (args : List RawExpr)
    (push : m ≠ "push") (pop : m ≠ "pop") (transfer : m ≠ "transfer") (sc st memo)
    (out : WithinV2 C R p) (low : Comparisons C R p (.call (.field b m) args) sc st.1) :
    StmtSelectedDecreasesAt C p (.call (.field b m) args) sc st memo := by
  refine routedBelow _ _ sc st memo (fun g bs ordered => ?_) out low
  obtain ⟨_, callee, rest⟩ := bind_ok ordered
  obtain ⟨_, _, eq⟩ := bind_ok rest
  cases eq
  obtain ⟨b', rfl⟩ := orderNamed_field callee
  exact (memberRoute (C := C) b' m bs push pop transfer).imp id fun h => ⟨_, h⟩

/-- The `StatementCasesV2.callValue` entry, with both of its callee guards. -/
theorem callValue (f : RawExpr) (args : List RawExpr) (named : ∀ g, f ≠ .name g)
    (member : ∀ b m, f ≠ .field b m) (sc st memo)
    (out : WithinV2 C R p) (low : Comparisons C R p (.call f args) sc st.1) :
    StmtSelectedDecreasesAt C p (.call f args) sc st memo := by
  have form : computed f = true := by
    cases f <;> first | rfl | exact (named _ rfl).elim | exact (member _ _ rfl).elim
  refine routedBelow _ _ sc st memo (fun g bs ordered => ?_) out low
  obtain ⟨_, callee, rest⟩ := bind_ok ordered
  obtain ⟨_, _, eq⟩ := bind_ok rest
  cases eq
  exact .inr ⟨_, computedRoute g bs (orderComputed form callee)⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementComputedCallGeneralOrder.callMember' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callMember
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementComputedCallGeneralOrder.callValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue

end Solidity.ElabKnotLaws.RankClosed.StatementComputedCallGeneralOrder
