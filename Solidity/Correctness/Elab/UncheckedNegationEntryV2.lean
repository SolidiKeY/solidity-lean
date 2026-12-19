import Solidity.Syntax.Elab.UncheckedNegationEntryV2
import Solidity.Syntax.Elab.UncheckedPublicEntryV2
import Solidity.Syntax.Elab.MeasureV3
import Solidity.Correctness.Elab.ModifiedCallbackFunctionalV2
import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Correctness.Elab.HoistWriteCongruence
import Solidity.Correctness.Elab.KnotStable.HoistConversionConditional
import Solidity.Correctness.Elab.KnotStable.HoistPowerConditional
import Solidity.Correctness.Elab.KnotStable.StmtConditional
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Final

/-! Full-action routes for the additive functional. These are not equations
for a recursive public fixed point, whose construction remains separate. -/
namespace Solidity.UncheckedNegationEntryV2
variable [FreshNames]

/-- Reuse the landed whole-action correspondence with the modified three-entry
body. This identifies the functional, not a recursive solution of it. -/
theorem functional_modifiedKnotF (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    functional C k = ModifiedCallbackClosureV2.modifiedKnotF C k := by
  have h := ModifiedCallbackClosureV2.step_correspondence C
    (ModifiedCallbackClosureV2.fromKnot C k)
  rw [ModifiedCallbackClosureV2.toKnot_fromKnot] at h
  have assembly : functional C k = ModifiedCallbackClosureV2.toKnot C
      (UncheckedPublicEntryV2.step C (ModifiedCallbackClosureV2.fromKnot C k)) := by
    funext i
    cases i <;> dsimp only [functional, ModifiedCallbackClosureV2.toKnot,
      ModifiedCallbackClosureV2.fromKnot, UncheckedPublicEntryV2.step,
      UncheckedPublicEntryV2.statementWith, UncheckedPublicEntryV2.callbacks,
      recursiveCallbacks, callbacks, closedStatement]
  exact assembly.trans h

omit [FreshNames] in
private theorem bindOk {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (run : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases h : x with
  | error err => simp only [h, bind, Except.bind] at run; cases run
  | ok a => exact ⟨a, rfl, by simpa only [h, bind, Except.bind] using run⟩

omit [FreshNames] in
private theorem mapMFuel_name_reflect (f : RawExpr → Except String RawExpr)
    (reflect : ∀ e g, f e = .ok (.name g) → e = .name g)
    (fuel : Nat) (e : RawExpr) (g : String)
    (run : RawExpr.mapMFuel f fuel e = .ok (.name g)) : e = .name g := by
  cases fuel with
  | zero => cases run
  | succ n =>
    rw [RawExpr.mapMFuel_succ] at run
    obtain ⟨mid, hm, run⟩ := bindOk run
    cases mid <;> simp only [pure, Except.pure] at run
    all_goals repeat' (obtain ⟨_, _, run⟩ := bindOk run)
    all_goals cases run
    exact reflect e _ hm

omit [FreshNames] in
/-- Unchecked preprocessing cannot invent a named call target. -/
theorem uncheck_name_reflect (e : RawExpr) (g : String)
    (run : e.uncheck = .ok (.name g)) : e = .name g := by
  unfold RawExpr.uncheck RawExpr.mapM at run
  apply mapMFuel_name_reflect _ ?_ _ e g run
  intro a name h
  obtain ⟨mid, hm, h⟩ := bindOk h
  have same := ElabHoist.foldConst_same_or_lit a mid hm
  cases mid <;> simp only [pure, Except.pure] at h <;> cases h
  rcases same with same | literal
  · exact same.symm
  · cases literal

omit [FreshNames] in
/-- Actual unchecked expression preprocessing never increases v2 height.
Refusals require no output or admission condition. -/
theorem uncheck_height_le (e out : RawExpr) (run : e.uncheck = .ok out) :
    ElabCallHeight.height out ≤ ElabCallHeight.height e := by
  unfold RawExpr.uncheck at run
  rw [← ElabV3.exprPotential_v2Weights out, ← ElabV3.exprPotential_v2Weights e]
  apply ElabV3.mapM_potential ElabV3.v2Weights _ ?_ e out run
  intro a b h
  simp only [ElabV3.exprPotential_v2Weights]
  cases hf : a.foldConst with
  | error err => simp only [hf, bind, Except.bind] at h; cases h
  | ok mid =>
    have bound := ElabCallHeight.foldConst_height_le a mid hf
    cases mid <;> simp only [hf, bind, Except.bind, pure, Except.pure] at h
    all_goals first
      | (cases h; simpa only [ElabCallHeight.height] using bound)
      | cases h

omit [FreshNames] in
private theorem uncheck_heights_le (es out : List RawExpr)
    (run : es.mapM RawExpr.uncheck = .ok out) :
    ElabCallHeight.heights out ≤ ElabCallHeight.heights es := by
  simpa only [ElabV3.exprPotentials_v2Weights] using
    ElabV3.mapM_potentials ElabV3.v2Weights RawExpr.uncheck
      (fun a b h => by simpa only [ElabV3.exprPotential_v2Weights] using uncheck_height_le a b h)
      es out run

omit [FreshNames] in
private theorem uncheck_own_stmt_height (s out : RawStmt)
    (run : s.mapExprsM RawExpr.uncheck = .ok out) :
    ElabV2.stmtHeight out ≤ ElabV2.stmtHeight s := by
  have own : ElabCallHeight.heights out.exprs ≤ ElabV2.stmtHeight s := by
    rw [← ElabV3.exprPotentials_v2Weights]
    apply ElabV3.potentials_le
    intro e he
    rw [ElabV3.exprPotential_v2Weights]
    simpa using RawStmt.mapExprsM_own_height RawExpr.uncheck s out run e he 1 0
      (by decide) (fun x y h => by simpa using uncheck_height_le x y h)
  cases s <;> simp only [RawStmt.mapExprsM] at run
  all_goals repeat' (obtain ⟨_, _, run⟩ := bindOk run)
  all_goals cases run
  all_goals simp only [ElabV2.stmtHeight, RawStmt.exprs] at own ⊢
  all_goals try simp only [ElabCallHeight.heights, Nat.max_zero] at own ⊢
  all_goals try omega
  rename_i f args callee hc args' hargs original
  have argsBound := uncheck_heights_le args args' hargs
  cases callee <;> try exact own
  case name g =>
    have same := uncheck_name_reflect f g hc
    subst f
    simp only [ElabCallHeight.height] at own ⊢
    omega

omit [FreshNames] in
private theorem heights_append (xs ys : List RawExpr) :
    ElabCallHeight.heights (xs ++ ys) =
      max (ElabCallHeight.heights xs) (ElabCallHeight.heights ys) := by
  induction xs with
  | nil => simp [ElabCallHeight.heights]
  | cons x xs ih => simp only [List.cons_append, ElabCallHeight.heights, ih, Nat.max_assoc]

omit [FreshNames] in
private theorem uncheck_optional_height (e out : Option RawExpr)
    (run : e.mapM RawExpr.uncheck = .ok out) :
    ElabCallHeight.heights out.toList ≤ ElabCallHeight.heights e.toList := by
  cases e with
  | none => cases run; exact Nat.le_refl _
  | some e =>
    obtain ⟨o, h, run⟩ := bindOk run
    cases run
    simpa only [Option.toList_some, ElabCallHeight.heights, Nat.max_zero] using uncheck_height_le e o h

omit [FreshNames] in
/-- Actual unchecked statement preprocessing never increases v2 list height,
including calls, nested blocks and unchanged loop specifications. -/
theorem uncheckStmts_height (ss out : List RawStmt) (run : uncheckStmts ss = .ok out) :
    ElabV2.listHeight out ≤ ElabV2.listHeight ss := by
  suffices bound : ∀ n ss, CalleeKernel.listWeight ss = n →
      ElabNarrowBounds.Obs (uncheckStmts ss) (fun out => ElabV2.listHeight out ≤ ElabV2.listHeight ss) from
    bound _ ss rfl out run
  clear ss out run
  have own (s : RawStmt) : ElabNarrowBounds.Obs (s.mapExprsM RawExpr.uncheck)
      (fun out => ElabV2.stmtHeight out ≤ ElabV2.stmtHeight s) := uncheck_own_stmt_height s
  have expr (e : RawExpr) : ElabNarrowBounds.Obs e.uncheck
      (fun out => ElabCallHeight.height out ≤ ElabCallHeight.height e) := uncheck_height_le e
  have exprs (es : List RawExpr) : ElabNarrowBounds.Obs (es.mapM RawExpr.uncheck)
      (fun out => ElabCallHeight.heights out ≤ ElabCallHeight.heights es) := uncheck_heights_le es
  have optional (e : Option RawExpr) : ElabNarrowBounds.Obs (e.mapM RawExpr.uncheck)
      (fun out => ElabCallHeight.heights out.toList ≤ ElabCallHeight.heights e.toList) := uncheck_optional_height e
  have refusal {α β : Type} (err : String) (f : α → Except String β) (Q : β → Prop) :
      ElabNarrowBounds.Obs ((throw err : Except String α) >>= f) Q := by intro out h; cases h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ss hn
    subst n
    cases ss with
    | nil => rw [uncheckStmts.eq_def]; exact ElabNarrowBounds.obs_pure (Nat.le_refl _)
    | cons s ss =>
      have recCall (b : List RawStmt)
          (hb : CalleeKernel.listWeight b < CalleeKernel.listWeight (s :: ss)) :
          ElabNarrowBounds.Obs (uncheckStmts b)
            (fun out => ElabV2.listHeight out ≤ ElabV2.listHeight b) := ih _ hb b rfl
      have finish (head : RawStmt) (hh : ElabV2.stmtHeight head ≤ ElabV2.stmtHeight s) :
          ElabNarrowBounds.Obs (do let tail ← uncheckStmts ss; pure (head :: tail))
            (fun out => ElabV2.listHeight out ≤ ElabV2.listHeight (s :: ss)) := by
        with_reducible apply ElabNarrowBounds.obs_bind (recCall ss (by
          have positive := CalleeKernel.stmtWeight_pos s
          simp only [CalleeKernel.listWeight]; omega))
        intro tail ht
        with_reducible apply ElabNarrowBounds.obs_pure
        change max (ElabV2.stmtHeight head) (ElabV2.listHeight tail) ≤
          max (ElabV2.stmtHeight s) (ElabV2.listHeight ss)
        omega
      rw [uncheckStmts.eq_def]
      cases s
      case' checked o b => cases o
      all_goals simp only [pure_bind]
      all_goals repeat' first
        | (with_reducible apply finish
           simp only [ElabV2.stmtHeight, RawStmt.exprs,
             heights_append, ElabCallHeight.heights, ElabCallHeight.height] at *
           omega)
        | (with_reducible exact refusal _ _ _)
        | (with_reducible apply ElabNarrowBounds.obs_bind (recCall _ (by
             simp only [CalleeKernel.listWeight, CalleeKernel.stmtWeight]; omega))
           intro outTail hTail)
        | (with_reducible apply ElabNarrowBounds.obs_bind (own _); intro out h)
        | (with_reducible apply ElabNarrowBounds.obs_bind (expr _)
           intro out h
           have positive := ElabCallHeight.height_pos out)
        | (with_reducible apply ElabNarrowBounds.obs_bind (exprs _); intro out h)
        | (with_reducible apply ElabNarrowBounds.obs_bind (optional _); intro out h)
        | split

omit [FreshNames] in
/-- Every actual normalized unchecked child decreases in the existing v2 rank.
Preprocessing refusals have no children; no rank admission premise is assumed. -/
theorem unchecked_child_rank (C : Contract) (sc : ElabScope)
    (ss out : List RawStmt) (s : RawStmt)
    (run : uncheckStmts ss = .ok out) (member : s ∈ out) :
    WellFoundedRelation.rel
      (ElabV2.rank C (.stmt s) {sc with unchecked := true, top := false})
      (ElabV2.rank C (.stmt (.unchecked ss)) sc) := by
  apply ElabV2.rank_stmt C sc (ElabV2.callRank_branch C sc)
  have bounds := ElabV2.mem_le member
  have loops := uncheckStmts_loopCount ss out run
  have weight := uncheckStmts_weight ss out run
  have height := uncheckStmts_height ss out run
  simp only [ElabLoopMeasure.stmtCount, ElabV2.stmtHeight, CalleeKernel.stmtWeight]
  omega

omit [FreshNames] in
/-- Agreement only at the recorded complete invocations preserves a trace's
entire result. No scope-only measure or cut equation is required. -/
theorem trace_agree_sites {C : Contract} {k other : ElabAgree.DecodeKnot C}
    {β : Type} {F : ElabAgree.DecodeKnot C → ElabM β} {sc st memo sites}
    (trace : ElabAgree.DecodeTrace C k F sc st memo sites)
    (same : ∀ site ∈ sites, k site.entry site.scope site.state site.memo =
      other site.entry site.scope site.state site.memo) :
    F k sc st memo = F other sc st memo := by
  induction trace with
  | constant => rfl
  | call i sc st memo => exact same ⟨i,sc,st,memo⟩ (by simp)
  | @bindError β γ F G sc st memo es err prior failed ih =>
    apply ElabAgree.StmtConditional.bind_agree_at sc st memo _ _ _ _ (ih same)
    intro v next nextMemo run
    rw [failed] at run
    cases run
  | @bindOk β γ F G sc st memo es v next nextMemo fs prior returned suffix ihPrefix ihSuffix =>
    have hp := ihPrefix (fun site hs => same site (List.mem_append.mpr (Or.inl hs)))
    have hq := ihSuffix (fun site hs => same site (List.mem_append.mpr (Or.inr hs)))
    apply ElabAgree.StmtConditional.bind_agree_at sc st memo _ _ _ _ hp
    intro v' next' nextMemo' run
    cases Except.ok.inj (returned.symm.trans run)
    exact hq
  | reader f inner ih => exact ih same

omit [FreshNames] in
/-- The caught-error trace extension preserves the same exact-site agreement.
Handlers retain their original scope, state and memo, including failed prefixes. -/
theorem traceV2_agree_sites {C : Contract} {k other : ElabAgree.DecodeKnot C}
    {β : Type} {F : ElabAgree.DecodeKnot C → ElabM β} {sc st memo sites}
    (trace : ElabAgree.StmtTraceExistence.DecodeTraceV2 C k F sc st memo sites)
    (same : ∀ site ∈ sites, k site.entry site.scope site.state site.memo =
      other site.entry site.scope site.state site.memo) :
    F k sc st memo = F other sc st memo := by
  induction trace with
  | ofV1 trace => exact trace_agree_sites trace same
  | @bindError β γ F G sc st memo es err prior failed ih =>
    apply ElabAgree.StmtConditional.bind_agree_at sc st memo _ _ _ _ (ih same)
    intro v next nextMemo run
    rw [failed] at run
    cases run
  | @bindOk β γ F G sc st memo es v next nextMemo fs prior returned suffix ihPrefix ihSuffix =>
    have hp := ihPrefix (fun site hs => same site (List.mem_append.mpr (Or.inl hs)))
    have hq := ihSuffix (fun site hs => same site (List.mem_append.mpr (Or.inr hs)))
    apply ElabAgree.StmtConditional.bind_agree_at sc st memo _ _ _ _ hp
    intro v' next' nextMemo' run
    cases Except.ok.inj (returned.symm.trans run)
    exact hq
  | reader f inner ih => exact ih same
  | @catchOk β F H sc st memo es out prior returned ih =>
    have hp := ih same
    change Except.tryCatch (F k sc st memo) (fun err => H k err sc st memo) =
      Except.tryCatch (F other sc st memo) (fun err => H other err sc st memo)
    rw [← hp, returned]
    rfl
  | @catchError β F H sc st memo es err fs prior failed handler ihPrior ihHandler =>
    have hp := ihPrior (fun site hs => same site (List.mem_append.mpr (Or.inl hs)))
    have hh := ihHandler (fun site hs => same site (List.mem_append.mpr (Or.inr hs)))
    change Except.tryCatch (F k sc st memo) (fun err => H k err sc st memo) =
      Except.tryCatch (F other sc st memo) (fun err => H other err sc st memo)
    simpa only [← hp, failed, Except.tryCatch] using hh

/-- Exact named writeback never invokes any field of the recursive record. -/
theorem assignRaw_independent (C : Contract) (rc other : ElabRec C) (d r : String) :
    UncheckedNegationProducerV2.assignRaw C rc d r =
      UncheckedNegationProducerV2.assignRaw C other d r := by
  have named := ElabAgree.StmtConditional.nonCall_assign_independent
    C rc other (.name d) (.name r) rfl
  simp only [UncheckedNegationProducerV2.assignRaw,
    UncheckedNegationComputationV2.assignRaw, named]

/-- The selected producer is independent of every callback for all widths.
This preserves complete successful outputs and errors, not only emitted code. -/
theorem produceRaw_independent (C : Contract) (rc other : ElabRec C)
    (n : Nat) (d a : String) :
    UncheckedNegationProducerV2.produceRaw C rc n d a =
      UncheckedNegationProducerV2.produceRaw C other n d a :=
  UncheckedPublicEntryV2.producer_callback_independent C rc other n d a

/-- The guarded signed-local negation branch invokes no recursive callback.
The guards select the existing endpoint; no width or alias admission is added. -/
theorem closedStatement_neg_independent (C : Contract) (rc other : ElabRec C)
    (Γ : ECtx) (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo) (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    closedStatement C rc (.assign (.name d) (.unop .neg (.name a))) sc (Γ,counter) memo =
      closedStatement C other (.assign (.name d) (.unop .neg (.name a))) sc (Γ,counter) memo := by
  rw [closedStatement_neg C rc Γ d a m n counter rd ra sc memo unc hd ha,
    closedStatement_neg C other Γ d a m n counter rd ra sc memo unc hd ha,
    produceRaw_independent C _ {other with elabStmtP := elabStmtPClosedWith C other} n d a]

/-- The installed final field satisfies the frozen closed final-arm equation. -/
theorem recursiveCallbacks_final (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (s : RawStmt) :
    (recursiveCallbacks C k).elabStmt1 s =
      elabStmt1With C (recursiveCallbacks C k) s :=
  ElabAgree.StmtConditional.statementFinal_eq C k s

/-- The installed preparation field uses the actual hoisting arm. -/
theorem recursiveCallbacks_prepare (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (s : RawStmt) :
    (recursiveCallbacks C k).hoistStmt s =
      hoistStmtWith C (recursiveCallbacks C k) s :=
  ElabAgree.StmtConditional.statementPrepare_eq C k s

/-- The entire closed unchecked statement reaches actual preprocessing and
branch execution, including errors, scope restoration, final counter and memo. -/
theorem functional_unchecked (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (ss : List RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    functional C k (.stmt (.unchecked ss)) sc (Γ,n) memo = (do
      let body ← uncheckStmts ss
      let ((p,(_,finalCounter)),finalMemo) ←
        elabStmtsPWith C (fun t => k (.stmt t)) body
          {sc with unchecked := true, top := false} (Γ,n) memo
      pure ((p,(Γ,finalCounter)),finalMemo)) := by
  change closedStatement C (recursiveCallbacks C k) (.unchecked ss) sc (Γ,n) memo = _
  rw [closedStatement_dispatch]
  change knotF C k (.stmt (.unchecked ss)) sc (Γ,n) memo = _
  rw [ElabAgree.StmtConditional.knotF_unchecked]
  cases uncheckStmts ss <;> rfl

/-- The actual unchecked action agrees with its rank-restricted callback,
because every normalized child strictly decreases. This is a proved routing
law, not installation of a rejecting cut or construction of a public knot. -/
theorem functional_unchecked_rank_agree (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (ss : List RawStmt)
    (sc : ElabScope) (Γ : ECtx) (counter : Nat) (memo : CallMemo) :
    functional C k (.stmt (.unchecked ss)) sc (Γ,counter) memo =
      functional C (ElabV2.cut (ElabV2.rank C) (ElabV2.rank C (.stmt (.unchecked ss)) sc) k)
        (.stmt (.unchecked ss)) sc (Γ,counter) memo := by
  rw [functional_unchecked, functional_unchecked]
  cases run : uncheckStmts ss with
  | error err => rfl
  | ok body =>
    have same := ElabAgree.elabStmtsPWith_agree C (fun s => k (.stmt s))
      (fun s => ElabV2.cut (ElabV2.rank C) (ElabV2.rank C (.stmt (.unchecked ss)) sc) k (.stmt s))
      {sc with unchecked := true, top := false} body (fun s member => by
        intro st store
        have smaller := unchecked_child_rank C sc ss body s run member
        simp only [ElabV2.cut, if_pos smaller, ReaderT.run])
    simp only [bind, Except.bind]
    rw [same (Γ,counter) memo]

omit [FreshNames] in
private theorem stmts_single (C : Contract) (stmt : RawStmt → ElabM (SProg C))
    (s : RawStmt) : elabStmtsPWith C stmt [s] = stmt s := by
  simp only [elabStmtsPWith, pure_bind, List.append_nil, bind_pure]

/-- Actual singleton preprocessing reaches exactly the supplied child callback,
including refusal; no binding, width or callback-success premise is needed. -/
theorem functional_unchecked_neg (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (d a : String)
    (sc : ElabScope) (Γ : ECtx) (counter : Nat) (memo : CallMemo) :
    functional C k (.stmt (.unchecked [.assign (.name d) (.unop .neg (.name a))]))
      sc (Γ,counter) memo = UncheckedNegationProducerV2.uncheckedScope
        (k (.stmt (.assign (.name d) (.unop .neg (.name a))))) sc (Γ,counter) memo := by
  rw [functional_unchecked, UncheckedNegationProducerV2.uncheckedScope_run]
  have lower : uncheckStmts [.assign (.name d) (.unop .neg (.name a))] =
      .ok [.assign (.name d) (.unop .neg (.name a))] := by
    have fuel (e : RawExpr) : RawExpr.mapMSlack + e.fuel = (4294967294 + e.fuel) + 2 := by
      simp only [RawExpr.mapMSlack]
      omega
    simp only [uncheckStmts, RawStmt.mapExprsM, RawExpr.uncheck, RawExpr.mapM, fuel]
    rfl
  rw [lower]
  simp only [bind, Except.bind, pure, Except.pure, stmts_single]

omit [FreshNames] in
/-- The actual normalized child decreases; this is not an all-route rank. -/
theorem unchecked_neg_rank (C : Contract) (sc : ElabScope) (d a : String) :
    let s : RawStmt := .assign (.name d) (.unop .neg (.name a))
    WellFoundedRelation.rel (ElabV2.rank C (.stmt s) {sc with unchecked := true, top := false})
      (ElabV2.rank C (.stmt (.unchecked [s])) sc) := by
  apply ElabV2.rank_child C (b := [.assign (.name d) (.unop .neg (.name a))])
    (ElabV2.callRank_branch C sc) (by simp [RawStmt.blocks]) (by simp)

/-- Two applications reach the repaired producer through actual explicit
unchecked preprocessing. This is a finite-step law, not a recursive entry. -/
theorem functional_twice_unchecked_neg (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    functional C (functional C k)
      (.stmt (.unchecked [.assign (.name d) (.unop .neg (.name a))])) sc (Γ,counter) memo =
    UncheckedNegationProducerV2.uncheckedScope
      (UncheckedNegationProducerV2.produceRaw C
        {recursiveCallbacks C k with elabStmtP := elabStmtPClosedWith C (recursiveCallbacks C k)}
        n d a) sc (Γ,counter) memo := by
  rw [functional_unchecked_neg]
  simp only [UncheckedNegationProducerV2.uncheckedScope_run]
  change (do
    let ((p,(_,j)),m') ← closedStatement C (recursiveCallbacks C k)
      (.assign (.name d) (.unop .neg (.name a)))
      {sc with unchecked := true, top := false} (Γ,counter) memo
    pure ((p,(Γ,j)),m')) = _
  rw [closedStatement_neg C _ Γ d a m n counter rd ra _ memo rfl hd ha]

/-- Two actual functional steps on an explicit unchecked negation have the
same complete result for every supplied knot, including every returned error.
This finite stabilization does not construct an all-route recursive entry. -/
theorem functional_twice_neg_independent (C : Contract)
    (k other : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    functional C (functional C k)
      (.stmt (.unchecked [.assign (.name d) (.unop .neg (.name a))])) sc (Γ,counter) memo =
    functional C (functional C other)
      (.stmt (.unchecked [.assign (.name d) (.unop .neg (.name a))])) sc (Γ,counter) memo := by
  rw [functional_unchecked_neg, functional_unchecked_neg]
  simp only [UncheckedNegationProducerV2.uncheckedScope_run]
  change (do let ((p,(_,j)),m') ← closedStatement C (recursiveCallbacks C k)
               (.assign (.name d) (.unop .neg (.name a)))
               {sc with unchecked := true, top := false} (Γ,counter) memo
             pure ((p,(Γ,j)),m')) = _
  rw [closedStatement_neg_independent C _ (recursiveCallbacks C other) Γ d a m n counter
    rd ra _ memo rfl hd ha]
  change (do let ((p,(_,j)),m') ← functional C other
               (.stmt (.assign (.name d) (.unop .neg (.name a))))
               {sc with unchecked := true, top := false} (Γ,counter) memo
             pure ((p,(Γ,j)),m')) = _
  cases functional C other (.stmt (.assign (.name d) (.unop .neg (.name a))))
      {sc with unchecked := true, top := false} (Γ,counter) memo with
  | error err => rfl
  | ok out => rcases out with ⟨⟨p,Γ',j⟩,m'⟩; rfl

/-- Place the program actually returned by one functional application.
The supplied callback is explicit; this definition is not a public fixed point. -/
def placedFunctional (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (s : RawStmt)
    (sc : ElabScope) (Γ : ECtx) (counter : Nat) (memo : CallMemo) :
    Except String ((Blk C Γ.toNCtx.ctx × (ECtx × Nat)) × CallMemo) := do
  let ((ss,st),memo') ← functional C k (.stmt s) sc (Γ,counter) memo
  let program ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx ss
  pure ((program,st),memo')

/-- Actual two-step placement inherits the approved raw producer's placement,
with original locals restored and all counters, memos and errors retained. -/
theorem placedFunctional_twice_neg (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    placedFunctional C (functional C k)
      (.unchecked [.assign (.name d) (.unop .neg (.name a))]) sc Γ counter memo = (do
      let ((p,(_,finalCounter)),finalMemo) ←
        UncheckedNegationProducerV2.placedRaw C
          {recursiveCallbacks C k with elabStmtP := elabStmtPClosedWith C (recursiveCallbacks C k)}
          n d a {sc with unchecked := true, top := false} Γ counter memo
      pure ((p,(Γ,finalCounter)),finalMemo)) := by
  rw [placedFunctional, functional_twice_unchecked_neg C k Γ d a m n counter rd ra sc memo hd ha,
    UncheckedNegationProducerV2.uncheckedScope_run, UncheckedNegationProducerV2.placedRaw]
  cases hrun : UncheckedNegationProducerV2.produceRaw C
    {recursiveCallbacks C k with elabStmtP := elabStmtPClosedWith C (recursiveCallbacks C k)}
    n d a {sc with unchecked := true, top := false} (Γ,counter) memo with
  | error err => rfl
  | ok result =>
    rcases result with ⟨⟨ss,Γ',finalCounter⟩,finalMemo⟩
    simp only [bind, Except.bind, pure, Except.pure]
    cases SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx ss <;> rfl

/-- The finite two-step run emits the approved captures/writeback for every
supported signed width, with arbitrary raw aliases and metadata. No callback
result or emitted-program premise is assumed. The public fixed point is separate. -/
theorem functional_twice_neg_run (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (Γ : ECtx) (d a : String)
    (n m counter : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (ra rd : List (String × Nat)) (ia id : Idx Γ.toNCtx.ctx (.val .int))
    (ha : UncheckedNegationProducerV2.rawFind Γ a = some ⟨.val .int n ra,ia⟩)
    (hd : UncheckedNegationProducerV2.rawFind Γ d = some ⟨.val .int m rd,id⟩)
    (sc : ElabScope) (memo : CallMemo) :
    let scope := {sc with unchecked := true, top := false}
    let j := UncheckedNegationProducerV2.start C Γ scope d a counter
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::(toString (Var.fresh "se" j),.val .uint 256)::Γ
    functional C (functional C k)
      (.stmt (.unchecked [.assign (.name d) (.unop .neg (.name a))])) sc (Γ,counter) memo = (do
      fitCheck C after .int m (.name y)
      pure ((UncheckedNegationProducerV2.emitted C Γ n j ia id,(Γ,j+2)),memo)) := by
  have ha' : Semantics.lookupBy a Γ = some (.val .int n ra) := by
    rw [← UncheckedNegationProducerV2.rawFind_type, ha]; rfl
  have hd' : Semantics.lookupBy d Γ = some (.val .int m rd) := by
    rw [← UncheckedNegationProducerV2.rawFind_type, hd]; rfl
  dsimp only
  rw [functional_twice_unchecked_neg C k Γ d a m n counter rd ra sc memo hd' ha',
    UncheckedNegationProducerV2.uncheckedScope_run,
    UncheckedNegationProducerV2.produceRaw_run C _ Γ d a n m counter valid ra rd ia id ha hd]
  generalize UncheckedNegationProducerV2.start C Γ {sc with unchecked := true, top := false} d a counter = j
  cases fitCheck C ((toString (Var.fresh "se" (j+1)),.val .int n)::(toString (Var.fresh "se" j),.val .uint 256)::Γ)
    .int m (.name (toString (Var.fresh "se" (j+1)))) <;> rfl

omit [FreshNames] in
/-- The original compound-statement child is strictly smaller than its
compound expression, for all operators and operands. -/
theorem opAssign_rank (C : Contract) (sc : ElabScope)
    (op : BinOp) (l r : RawExpr) :
    WellFoundedRelation.rel
      (ElabV2.rank C (.stmt (.opAssign op l r)) sc)
      (ElabV2.rank C (.hoist (.opAssign op l r)) sc) := by
  apply ElabV2.rank_written C sc (.inl rfl) rfl
  simp only [ElabV2.stmtHeight, RawStmt.exprs,
    ElabCallHeight.heights, ElabCallHeight.height, Nat.max_zero]
  omega

/-- Actual compound-assignment hoisting preserves its complete result when
callbacks are restricted by the proved child decrease. This local equation
includes effectful-target refusals; it does not install a global cut. -/
theorem functional_opAssign_rank_agree (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (op : BinOp) (l r : RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    functional C k (.hoist (.opAssign op l r)) sc st memo =
      functional C
        (ElabV2.cut (ElabV2.rank C)
          (ElabV2.rank C (.hoist (.opAssign op l r)) sc) k)
        (.hoist (.opAssign op l r)) sc st memo := by
  rw [functional_hoist, functional_hoist]
  apply ElabAgree.hoistWith_opAssign_agree C _ _ sc op l r ?_ st memo
  intro _
  change ElabAgree.Agree sc
    (elabStmtsPWith C (fun s => k (.stmt s)) [.opAssign op l r])
    (elabStmtsPWith C
      (fun s => ElabV2.cut (ElabV2.rank C)
        (ElabV2.rank C (.hoist (.opAssign op l r)) sc) k (.stmt s))
      [.opAssign op l r])
  apply ElabAgree.elabStmtsPWith_agree C
  intro s member state store
  have same : s = .opAssign op l r := by
    simpa only [List.mem_singleton] using member
  subst s
  simp only [ElabV2.cut,
    if_pos (opAssign_rank C sc op l r), ReaderT.run]

open ElabV3 ElabCaptureProof

/-- Local weights for the generated-power bound, not an installed global rank. -/
def powerBodyWeights : ExprWeights :=
  { v2Weights with binary := fun op => if op == .pow then 5 else 1 }

private theorem powerNumerals (ns : List Nat) :
    exprPotentials powerBodyWeights (ns.map RawExpr.num) ≤ 1 := by
  induction ns with
  | nil => decide
  | cons n ns ih =>
    simp only [List.map_cons, exprPotentials, exprPotential, powerBodyWeights, v2Weights] at ih ⊢
    omega

private theorem powerBytes (bs : List Nat) :
    exprPotential powerBodyWeights (.bytesLit bs) ≤ 2 := by
  simpa only [RawExpr.bytesLit, exprPotential, powerBodyWeights, v2Weights,
    show ElabCallHeight.cost bytesLitName = 1 from rfl] using
    Nat.add_le_add_left (powerNumerals bs) 1

private theorem powerAtom {e : RawExpr} (h : CaptureAtom e) :
    exprPotential powerBodyWeights e ≤ 2 := by
  simpa only [powerBodyWeights, v2Weights,
    show ElabCallHeight.cost bytesLitName = 1 from rfl] using
    ElabV3.captureAtom_potential_le powerBodyWeights e h

private theorem powerBodyBound {a b : RawExpr} {ss : List RawStmt}
    (body : ElabAgree.PowerBody a b ss) (ha : CaptureAtom a) (hb : CaptureAtom b) :
    exprPotentials powerBodyWeights (ss.flatMap (RawStmt.flatMapDeep RawStmt.exprs)) ≤ 4 := by
  have ha := powerAtom ha
  have hb := powerAtom hb
  have hp := powerBytes ((Semantics.encodePanic 0x11).map UInt8.toNat)
  cases body
  simp only [List.flatMap_cons, List.flatMap_nil, RawStmt.flatMapDeep,
    RawStmt.exprs, RawLoopSpec.exprs, Option.toList, List.cons_append,
    List.nil_append, List.append_nil, exprPotentials]
  generalize exprPotential powerBodyWeights
    (.bytesLit ((Semantics.encodePanic 0x11).map UInt8.toNat)) = panicPotential at hp ⊢
  simp [exprPotential, powerBodyWeights, v2Weights] at ha hb ⊢
  omega

/-- The actual guarded-power capture and generated body have a strict local
potential gap in either evaluation order. No global ordering is selected. -/
theorem powerBody_capture_potential_lt (C : Contract)
    (H : RawExpr → ElabM (SProg C × RawExpr)) (sc : ElabScope)
    (a b : RawExpr) (P : SProg C) (first last : RawExpr) (n : Nat) (r i : String)
    (run : ElabAgree.Out sc (eagerArgsWith C H
      (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a])
      false [some .uint, some .uint]) (P, [first, last])) :
    let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
    exprPotentials powerBodyWeights
      ((ElabAgree.HoistPowerConditional.selectedBody operands.1 operands.2 n r i).flatMap
        (RawStmt.flatMapDeep RawStmt.exprs)) <
      exprPotential powerBodyWeights (.binop .pow a b) := by
  obtain ⟨st, memo, st', memo', run⟩ := run
  have atoms : CaptureAtom first ∧ CaptureAtom last := by
    have pair : ∃ x y, [first, last] = [x, y] ∧ CaptureAtom x ∧ CaptureAtom y := by
      split at run
      · exact eagerArgs_pair_captureAtoms C H a b .uint .uint
          sc st st' memo memo' (P, [first, last]) run
      · exact eagerArgs_pair_captureAtoms C H b a .uint .uint
          sc st st' memo memo' (P, [first, last]) run
    obtain ⟨x, y, same, hx, hy⟩ := pair
    simp only [List.cons.injEq, and_true] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨hx, hy⟩
  dsimp only
  split
  · have bound := powerBodyBound
      (ElabAgree.HoistPowerConditional.selectedBody_power first last n r i) atoms.1 atoms.2
    dsimp only
    change _ < 5 + max (exprPotential powerBodyWeights a) (exprPotential powerBodyWeights b)
    omega
  · have bound := powerBodyBound
      (ElabAgree.HoistPowerConditional.selectedBody_power last first n r i) atoms.2 atoms.1
    dsimp only
    change _ < 5 + max (exprPotential powerBodyWeights a) (exprPotential powerBodyWeights b)
    omega

#print axioms powerBody_capture_potential_lt

/-- The actual compound-assignment action retains its target refusal, exact
child errors and complete state/memo threading through the supplied callback. -/
theorem functional_opAssign (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (op : BinOp) (l r : RawExpr) :
    functional C k (.hoist (.opAssign op l r)) = (do
      if l.hasIncDec then
        throw s!"{(RawExpr.opAssign op l r).toStr}: a compound assignment's value, its target with an effect"
      let Q ← k (.stmt (.opAssign op l r))
      pure (Q, l)) := by
  rw [functional_hoist]
  have fold : (liftM (RawExpr.opAssign op l r).foldConst : ElabM RawExpr) =
      pure (.opAssign op l r) := rfl
  unfold hoistWith
  rw [fold]
  simp -zeta only [pure_bind]
  change (do
    if l.hasIncDec then
      throw s!"{(RawExpr.opAssign op l r).toStr}: a compound assignment's value, its target with an effect"
    let Q ← elabStmtsPWith C (fun s => k (.stmt s)) [.opAssign op l r]
    pure (Q, l)) = _
  rw [stmts_single]
  simp only [pure_bind]

/-- Every successful compound-assignment hoist returns the original target,
independently of the callback's program and its returned context and memo. -/
theorem functional_opAssign_output (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (op : BinOp) (l r : RawExpr) :
    ElabControlProof.Obs (functional C k (.hoist (.opAssign op l r)))
      (fun out => out.2 = l) := by
  rw [functional_opAssign]
  repeat first
    | (with_reducible apply ElabControlProof.obs_pure; rfl)
    | (with_reducible exact ElabControlProof.obs_throw)
    | (with_reducible apply ElabControlProof.obs_any; intro value)
    | split

/-- Compound-assignment output does not increase any nonnegative constructor
potential. No output invariant or equation is assumed for the child callback. -/
theorem functional_opAssign_output_potential (w : ElabV3.ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (op : BinOp) (l r : RawExpr) :
    ElabControlProof.Obs (functional C k (.hoist (.opAssign op l r)))
      (fun out => ElabV3.exprPotential w out.2 ≤
        ElabV3.exprPotential w (.opAssign op l r)) := by
  intro sc st memo out st' memo' run
  rw [functional_opAssign_output C k op l r sc st memo out st' memo' run]
  simp only [ElabV3.exprPotential]
  omega

/-- A successful allocation hoist returns an actual captured name, even when
its size callback has no output-shape invariant. All original refusals remain. -/
theorem functional_newArr_output_name (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (T : RawTy) (n : RawExpr) :
    ElabControlProof.Obs (functional C k (.hoist (.newArr T n)))
      (fun out => ∃ x, out.2 = .name x) := by
  rw [functional_hoist]
  have fold : (liftM (RawExpr.newArr T n).foldConst : ElabM RawExpr) =
      pure (.newArr T n) := rfl
  unfold hoistWith
  extract_lets
  rw [fold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  repeat' first
    | (with_reducible apply ElabControlProof.obs_pure; exact ⟨_, rfl⟩)
    | exact ElabControlProof.obs_throw
    | (with_reducible apply ElabControlProof.obs_any; intro value)
    | split

/-- Increment/decrement captures a name on success; callback outputs and
numeric-type refusals require no extra premise. -/
theorem functional_incDec_output_name (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (op : IncDec) (e : RawExpr) :
    ElabControlProof.Obs (functional C k (.hoist (.incDec op e)))
      (fun out => ∃ x, out.2 = .name x) := by
  rw [functional_hoist]
  have fold : (liftM (RawExpr.incDec op e).foldConst : ElabM RawExpr) =
      pure (.incDec op e) := rfl
  unfold hoistWith
  extract_lets
  rw [fold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  repeat' first
    | (with_reducible apply ElabControlProof.obs_pure; exact ⟨_, rfl⟩)
    | exact ElabControlProof.obs_throw
    | (with_reducible apply ElabControlProof.obs_any; intro value)
    | split

/-- Allocation output has exactly the atom potential for arbitrary weights. -/
theorem functional_newArr_output_potential (w : ElabV3.ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (T : RawTy) (n : RawExpr) :
    ElabControlProof.Obs (functional C k (.hoist (.newArr T n)))
      (fun out => ElabV3.exprPotential w out.2 = w.atom) := by
  intro sc st memo out st' memo' run
  obtain ⟨name, shape⟩ := functional_newArr_output_name C k T n sc st memo out st' memo' run
  rw [shape]
  rfl

/-- Increment/decrement output has exactly the atom potential for arbitrary weights. -/
theorem functional_incDec_output_potential (w : ElabV3.ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (op : IncDec) (e : RawExpr) :
    ElabControlProof.Obs (functional C k (.hoist (.incDec op e)))
      (fun out => ElabV3.exprPotential w out.2 = w.atom) := by
  intro sc st memo out st' memo' run
  obtain ⟨name, shape⟩ := functional_incDec_output_name C k op e sc st memo out st' memo' run
  rw [shape]
  rfl

section WeightedHoist
open Semantics ElabControlProof ElabV3

/-- Actual argument preparation preserves the input maximum, including captures.
Callback bounds remain explicit obligations for the supplied argument list. -/
theorem args_output_potential (w : ExprWeights) (hz : w.atom = 0) (C : Contract)
    (H : RawExpr → ElabM (SProg C × RawExpr)) (args : List RawExpr)
    (hh : ∀ a, a ∈ args → Obs (H a) (fun out => exprPotential w out.2 ≤ exprPotential w a)) :
    Obs (hoistArgsWith C H args) (fun out => exprPotentials w out.2 ≤ exprPotentials w args) := by
  intro sc st m out st' m' run
  have hn : ∀ x, exprPotential w (.name x) ≤ exprPotentials w args := by
    intro x
    simp only [exprPotential, hz]
    exact Nat.zero_le _
  have hcallback : ∀ e, e ∈ args →
      Obs (H e) (fun out => exprPotential w out.2 ≤ exprPotentials w args) := by
    intro e he sc st m out st' m' hrun
    exact Nat.le_trans (hh e he sc st m out st' m' hrun) (argument_le w he)
  exact potentials_le w out.2 _
    (ElabCallArgsGood.ordinary_good C _ hn H args hcallback sc st m out st' m' run)

/-- Weighted output preservation through the actual unop arm. -/
theorem unop_output_potential (w : ExprWeights) (hz : w.atom = 0) (C : Contract) (rc : ElabRec C) (e a : RawExpr) (op : UnOp)
    (hf : e.foldConst = .ok (.unop op a))
    (ha : Obs (rc.hoist a) (fun out => exprPotential w out.2 ≤ exprPotential w a)) :
    Obs (hoistWith C rc e) (fun out => exprPotential w out.2 ≤ exprPotential w (.unop op a)) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.unop op a) := by rw [hf]; rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  with_reducible apply obs_bind ha
  rintro ⟨P, a'⟩ ha'
  with_reducible apply obs_bind (narrowCapture_potential_bound w hz C (.unop op a'))
  rintro ⟨Q, out⟩ hout
  apply obs_pure
  simp only [exprPotential, hz] at hout ⊢
  exact Nat.le_trans hout (Nat.add_le_add_left ha' w.unary)

/-- Weighted output preservation through the actual field arm. -/
theorem field_output_potential (w : ExprWeights) (hz : w.atom = 0) (C : Contract) (rc : ElabRec C) (e a : RawExpr) (f : String)
    (hf : e.foldConst = .ok (.field a f))
    (ha : Obs (rc.hoist a) (fun out => exprPotential w out.2 ≤ exprPotential w a)) :
    Obs (hoistWith C rc e) (fun out => exprPotential w out.2 ≤ exprPotential w (.field a f)) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.field a f) := by rw [hf]; rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  with_reducible apply obs_bind ha
  rintro ⟨P, a'⟩ ha'
  repeat' first
    | (with_reducible apply obs_bind (captureExpr_potential_bound w hz C a'); rintro ⟨Pc, a''⟩ hcap)
    | (with_reducible apply obs_pure; simp only [exprPotential, hz] at *; omega)
    | (with_reducible apply obs_any; intro value)
    | split

/-- Weighted output preservation through the actual index arm. -/
theorem index_output_potential (w : ExprWeights) (hz : w.atom = 0) (C : Contract) (rc : ElabRec C) (e a b : RawExpr)
    (hf : e.foldConst = .ok (.index a b))
    (ha : Obs (rc.hoist a) (fun out => exprPotential w out.2 ≤ exprPotential w a))
    (hb : Obs (rc.hoist b) (fun out => exprPotential w out.2 ≤ exprPotential w b)) :
    Obs (hoistWith C rc e) (fun out => exprPotential w out.2 ≤ exprPotential w (.index a b)) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.index a b) := by rw [hf]; rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  with_reducible apply obs_bind ha
  rintro ⟨P, a'⟩ ha'
  repeat' first
    | (with_reducible apply obs_bind (captureExpr_potential_bound w hz C a'); rintro ⟨Pc, a''⟩ hcap)
    | (with_reducible apply obs_bind (forceArg_potential_bound w hz C a' none); rintro ⟨Pc, a''⟩ hcap)
    | (with_reducible apply obs_bind hb; rintro ⟨Q, b'⟩ hb')
    | (with_reducible apply obs_pure; simp only [exprPotential, hz] at *; omega)
    | (with_reducible apply obs_any; intro value)
    | split

/-- Weighted output preservation through the actual ternary arm. -/
theorem ternary_output_potential (w : ExprWeights) (hz : w.atom = 0) (C : Contract) (rc : ElabRec C) (e c a b : RawExpr)
    (hf : e.foldConst = .ok (.ternary c a b))
    (hc : Obs (rc.hoist c) (fun out => exprPotential w out.2 ≤ exprPotential w c)) :
    Obs (hoistWith C rc e) (fun out => exprPotential w out.2 ≤ exprPotential w (.ternary c a b)) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.ternary c a b) := by rw [hf]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  with_reducible apply obs_bind hc
  rintro ⟨P, c'⟩ hc'
  have hname (Q : SProg C) (x : String) :
      Obs (pure (Q, RawExpr.name x) : ElabM (SProg C × RawExpr))
        (fun out => exprPotential w out.2 ≤ exprPotential w (.ternary c a b)) := by
    apply obs_pure
    simp only [exprPotential, hz]
    exact Nat.zero_le _
  have hkeep (Q : SProg C) :
      Obs (pure (Q, RawExpr.ternary c' a b) : ElabM (SProg C × RawExpr))
        (fun out => exprPotential w out.2 ≤ exprPotential w (.ternary c a b)) := by
    apply obs_pure
    simp only [exprPotential, hz]
    simp only at hc'
    omega
  repeat' first
    | (with_reducible exact hname _ _)
    | (with_reducible exact hkeep _)
    | (with_reducible exact obs_throw)
    | (with_reducible apply obs_any; intro value)
    | split

/-- The signed `**` arm returns a fresh name, of no weight. -/
theorem signedPowerAfter_potential (w : ExprWeights) (hz : w.atom = 0) (C : Contract)
    (P : SProg C) (n : Nat) (vs : List RawExpr) (e : RawExpr) :
    Obs (signedPowerAfter C P n vs) (fun out => exprPotential w out.2 ≤ exprPotential w e) := by
  unfold signedPowerAfter signedPowerTail
  split
  all_goals repeat' first
    | (with_reducible apply obs_pure; simp only [exprPotential, hz]; omega)
    | (with_reducible exact obs_throw)
    | (with_reducible apply obs_any; intro value)

/-- Weighted output preservation through the actual binary arm. -/
theorem binary_output_potential (w : ExprWeights) (hz : w.atom = 0) (C : Contract) (rc : ElabRec C) (e a b : RawExpr) (op : BinOp)
    (hf : e.foldConst = .ok (.binop op a b))
    (ha : Obs (rc.hoist a) (fun out => exprPotential w out.2 ≤ exprPotential w a))
    (hbin : Obs (rc.hoistBinop op a b)
      (fun out => exprPotential w out.2 ≤ exprPotential w (.binop op a b))) :
    Obs (hoistWith C rc e) (fun out => exprPotential w out.2 ≤ exprPotential w (.binop op a b)) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.binop op a b) := by rw [hf]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  repeat' first
    | (with_reducible apply obs_bind ha; rintro ⟨P, a'⟩ ha')
    | (with_reducible apply obs_bind hbin; rintro ⟨P, e'⟩ he')
    | (with_reducible apply obs_bind (narrowCapture_potential_bound w hz C e'); rintro ⟨Q, out⟩ hout)
    | (with_reducible apply obs_bind (signedPowerAfter_potential w hz C _ _ _ (.binop op a b)); rintro ⟨Q, out⟩ hout)
    | (with_reducible apply obs_pure; simp only [exprPotential, hz] at *; omega)
    | (with_reducible exact obs_throw)
    | (with_reducible apply obs_any; intro value)
    | split

/-- Weighted output preservation through the actual modular arm. -/
theorem modular_output_potential (w : ExprWeights) (hz : w.atom = 0) (C : Contract) (rc : ElabRec C) (e a b k : RawExpr) (op : ModOp)
    (hf : e.foldConst = .ok (.modular op a b k))
    (hk : Obs (rc.hoist k) (fun out => exprPotential w out.2 ≤ exprPotential w k))
    (hleft : Obs (rc.hoistArgs [a, b, k]) (fun out => exprPotentials w out.2 ≤ exprPotentials w [a, b, k]))
    (hright : Obs (rc.hoistArgs [b, a]) (fun out => exprPotentials w out.2 ≤ exprPotentials w [b, a])) :
    Obs (hoistWith C rc e) (fun out => exprPotential w out.2 ≤ exprPotential w (.modular op a b k)) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.modular op a b k) := by rw [hf]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  repeat' first
    | (with_reducible apply obs_bind hk; rintro ⟨P, k'⟩ hk')
    | (with_reducible apply obs_bind hleft; rintro ⟨P, args⟩ hargs)
    | (with_reducible apply obs_bind hright; rintro ⟨Q, args⟩ hargs)
    | (with_reducible apply obs_bind (captureExpr_potential_bound w hz C k'); rintro ⟨Pc, k''⟩ hcap)
    | (with_reducible apply obs_pure; simp_all only [exprPotential, exprPotentials, hz]; omega)
    | (with_reducible exact obs_throw)
    | (with_reducible apply obs_any; intro value)
    | split

/-- Weighted output preservation through the actual assignment arm. -/
theorem assignment_output_potential (w : ExprWeights) (hz : w.atom = 0) (C : Contract) (rc : ElabRec C) (e l r : RawExpr)
    (hf : e.foldConst = .ok (.assign l r))
    (hr : Obs (rc.hoist r) (fun out => exprPotential w out.2 ≤ exprPotential w r)) :
    Obs (hoistWith C rc e) (fun out => exprPotential w out.2 ≤ exprPotential w r) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.assign l r) := by rw [hf]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  with_reducible apply obs_bind hr
  rintro ⟨P, r'⟩ hr'
  repeat' first
    | (with_reducible apply obs_bind (captureExpr_potential_bound w hz C r'); rintro ⟨Pc, r''⟩ hcap)
    | (with_reducible apply obs_bind (forceArg_potential_bound w hz C r' none); rintro ⟨Pc, r''⟩ hcap)
    | (with_reducible apply obs_pure; exact Nat.le_trans hcap hr')
    | (with_reducible apply obs_any; intro value)
    | split

/-- Constant folding is nonincreasing at zero atom and unary reserves. This
includes the negative-literal syntax produced by the actual folder. -/
theorem foldConst_output_potential (w : ExprWeights) (hz : w.atom = 0)
    (hu : w.unary = 0) (e out : RawExpr) (run : e.foldConst = .ok out) :
    exprPotential w out ≤ exprPotential w e := by
  rcases ElabHoist.foldConst_same_or_lit e out run with same | lit
  · exact same ▸ Nat.le_refl _
  · have zero : exprPotential w out = 0 := by
      cases out <;> simp only [RawExpr.isLit, Bool.false_eq_true] at lit
      · exact hz
      · rename_i op a
        cases op <;> cases a <;> simp_all [exprPotential]
    rw [zero]
    exact Nat.zero_le _

/-- Allocation and increment/decrement return captured names on success. -/
private theorem captured_folded_output_potential (w : ExprWeights) (hz : w.atom = 0)
    (C : Contract) (rc : ElabRec C) (e s : RawExpr) (hf : e.foldConst = .ok s)
    (shape : match s with | .newArr .. | .incDec .. => True | _ => False) :
    Obs (hoistWith C rc e) (fun out => exprPotential w out.2 ≤ exprPotential w s) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure s := by rw [hf]; rfl
  cases s <;> simp only at shape
  all_goals try contradiction
  all_goals
    unfold hoistWith
    extract_lets
    rw [hfold]
    simp -zeta only [pure_bind]
    dsimp +zetaDelta only
    repeat' first
      | (with_reducible apply obs_pure; simp only [exprPotential, hz]; omega)
      | (with_reducible exact obs_throw)
      | (with_reducible apply obs_any; intro value)
      | split

/-- All folded structural arms compose the actual helper bounds. -/
theorem structural_folded_output_potential (w : ExprWeights) (hz : w.atom = 0)
    (C : Contract) (rc : ElabRec C) (e s : RawExpr)
    (hf : e.foldConst = .ok s) (hs : ElabHoist.structural s = true)
    (hh : ∀ a, Obs (rc.hoist a) (fun out => exprPotential w out.2 ≤ exprPotential w a))
    (hb : rc.hoistBinop = hoistBinopWith C rc.hoist)
    (hargs : rc.hoistArgs = hoistArgsWith C rc.hoist) :
    Obs (hoistWith C rc e) (fun out => exprPotential w out.2 ≤ exprPotential w s) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure s := by rw [hf]; rfl
  cases s with
  | call f args => simp [ElabHoist.structural] at hs
  | named f ns args => simp [ElabHoist.structural] at hs
  | field a f => exact field_output_potential w hz C rc e a f hf (hh a)
  | index a b => exact index_output_potential w hz C rc e a b hf (hh a) (hh b)
  | unop op a => exact unop_output_potential w hz C rc e a op hf (hh a)
  | binop op a b =>
    apply binary_output_potential w hz C rc e a b op hf (hh a)
    rw [hb]; exact ElabV3.binop_output_potential w hz C rc.hoist op a b (hh a) (hh b)
  | ternary c a b => exact ternary_output_potential w hz C rc e c a b hf (hh c)
  | modular op a b k =>
    apply modular_output_potential w hz C rc e a b k op hf (hh k)
    all_goals rw [hargs]; exact args_output_potential w hz C rc.hoist _ (fun x _ => hh x)
  | assign l r =>
    intro sc st m out st' m' run
    have bound := assignment_output_potential w hz C rc e l r hf (hh r) sc st m out st' m' run
    simp only [exprPotential]; omega
  | opAssign op l r =>
    intro sc st m out st' m' run
    have shape := ElabCallHeight.compound_assignment_output C rc e l r op hf sc st m out st' m' run
    simp only [shape, exprPotential]; omega
  | incDec op a => exact captured_folded_output_potential w hz C rc e _ hf trivial
  | newArr T a => exact captured_folded_output_potential w hz C rc e _ hf trivial
  | _ =>
    unfold hoistWith
    extract_lets
    rw [hfold]
    simp -zeta only [pure_bind]
    try dsimp +zetaDelta only
    repeat' first
      | (with_reducible apply obs_pure; simp only [exprPotential, hz]; omega)
      | (with_reducible exact obs_throw)
      | (with_reducible apply obs_any; intro value)
      | split

/-- Every successful structural preprocessing result respects the original potential. -/
theorem structural_output_potential (w : ExprWeights) (hz : w.atom = 0)
    (hu : w.unary = 0) (C : Contract) (rc : ElabRec C) (e : RawExpr)
    (hs : ElabHoist.structural e = true)
    (hh : ∀ a, Obs (rc.hoist a) (fun out => exprPotential w out.2 ≤ exprPotential w a))
    (hb : rc.hoistBinop = hoistBinopWith C rc.hoist)
    (hargs : rc.hoistArgs = hoistArgsWith C rc.hoist) :
    Obs (hoistWith C rc e) (fun out => exprPotential w out.2 ≤ exprPotential w e) := by
  cases hf : e.foldConst with
  | error err =>
    have hfold : (liftM e.foldConst : ElabM RawExpr) = throw err := by rw [hf]; rfl
    unfold hoistWith
    extract_lets
    rw [hfold]
    exact obs_throw
  | ok s =>
    have hs' : ElabHoist.structural s = true := by
      rcases ElabHoist.foldConst_same_or_lit e s hf with same | lit
      · subst s; exact hs
      · cases s <;> simp_all only [ElabHoist.structural, RawExpr.isLit, Bool.false_eq_true]
    intro sc st m out st' m' run
    exact Nat.le_trans (structural_folded_output_potential w hz C rc e s hf hs' hh hb hargs
      sc st m out st' m' run) (foldConst_output_potential w hz hu e s hf)

/-- Successful named rewriting respects the bound even with defaults and duplicates. -/
theorem named_output_potential (w : ExprWeights) (hz : w.atom = 0)
    (C : Contract) (rc : ElabRec C) (f : String) (ns : List String) (args : List RawExpr)
    (hh : ∀ a, Obs (rc.hoist a) (fun out => exprPotential w out.2 ≤ exprPotential w a)) :
    Obs (hoistWith C rc (.named f ns args))
      (fun out => exprPotential w out.2 ≤ exprPotential w (.named f ns args)) := by
  have hrequest : Obs (rc.hoist (.call f ((C.structFields f).map fun p =>
      (lookupBy p.1 (ns.zip args)).getD (.num 0))))
      (fun out => exprPotential w out.2 ≤ exprPotential w (.named f ns args)) := by
    intro sc st m out st' m' run
    have bound := hh _ sc st m out st' m' run
    have sel : exprPotentials w ((C.structFields f).map fun p =>
        (lookupBy p.1 (ns.zip args)).getD (.num 0)) ≤ exprPotentials w args := by
      simpa only [List.map_map, Function.comp_def, hz, Nat.zero_max] using
        named_selection_potential w ((C.structFields f).map Prod.fst) ns args
    apply Nat.le_trans bound
    simp only [exprPotential]
    omega
  have hfold : (liftM (RawExpr.named f ns args).foldConst : ElabM RawExpr) =
      pure (.named f ns args) := rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  simp only [List.map_map, Function.comp_def]
  repeat' first
    | (with_reducible exact hrequest)
    | (with_reducible exact obs_throw)
    | (with_reducible apply obs_any; intro value)
    | split

/-- The actual structural-and-named wrapper preserves a supplied fallback
output bound. This proves neither fallback termination nor recursive equations. -/
theorem hoistWithCallbacks_output_potential (w : ExprWeights) (hz : w.atom = 0)
    (hu : w.unary = 0) (C : Contract)
    (fallback : RawExpr → ElabM (SProg C × RawExpr))
    (stmt : RawStmt → ElabM (SProg C)) (callRet : (f : String) → (args : List RawExpr) → (res : Option (Var × PrimTy)) →
      Nat → Bool → Bool → Bool → Bool →
      ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)))
    (hh : ∀ e, Obs (fallback e) (fun out => exprPotential w out.2 ≤ exprPotential w e)) :
    ∀ e, Obs (hoistWithCallbacks C fallback stmt callRet e)
      (fun out => exprPotential w out.2 ≤ exprPotential w e) := by
  unfold hoistWithCallbacks ElabHoist.namedStructural ElabHoist.hoistStructural
  have named (rc : ElabRec C) (e : RawExpr) :
      Obs (ElabHoist.namedClosure C rc fallback e)
        (fun out => exprPotential w out.2 ≤ exprPotential w e) := by
    cases e <;> simp only [ElabHoist.namedClosure] <;> try exact hh _
    exact named_output_potential w hz C _ _ _ _ hh
  have fuel (record) (stmts) (n : Nat) (e : RawExpr) :
      Obs (ElabHoist.hoistFuel C record stmts (ElabHoist.namedClosure C (record fallback) fallback) n e)
        (fun out => exprPotential w out.2 ≤ exprPotential w e) := by
    induction n generalizing e with
    | zero => exact named _ e
    | succ n ih =>
      simp only [ElabHoist.hoistFuel]
      split
      · exact structural_output_potential w hz hu C _ e ‹_› ih rfl rfl
      · exact named _ e
  exact fun e => fuel _ _ e.nodes e

/-- The actual named-to-ordinary request decreases when its reserve is positive. -/
theorem named_request_potential_lt (w : ExprWeights) (hz : w.atom = 0)
    (hn : 0 < w.named) (C : Contract) (f : String) (ns : List String) (args : List RawExpr) :
    exprPotential w (.call f (((C.structFields f).map Prod.fst).map
      fun p => (lookupBy p (ns.zip args)).getD (.num 0))) <
      exprPotential w (.named f ns args) := by
  have bound := named_selection_potential w ((C.structFields f).map Prod.fst) ns args
  simp only [exprPotential, hz, Nat.zero_max] at *
  omega

#print axioms args_output_potential
#print axioms structural_output_potential
#print axioms hoistWithCallbacks_output_potential
/-- The enum membership check changes the program, but every successful
capture returns a name, for arbitrary member counts and complete input states. -/
theorem enumCapture_name (C : Contract) (members : Nat) (e : RawExpr) :
    Obs (enumCapture C members e) (fun out => ∃ x, out.2 = .name x) := by
  unfold enumCapture
  repeat' first
    | (with_reducible apply obs_pure; exact ⟨_, rfl⟩)
    | (with_reducible apply obs_any; intro value)
    | split

/-- Address conversion either retains the actual operand or captures a name.
The marked-address and checked-literal passthroughs remain unchanged. -/
theorem addressCapture_shape (C : Contract) (e : RawExpr) :
    Obs (addressCapture C e) (fun out => out.2 = e ∨ ∃ x, out.2 = .name x) := by
  simp only [addressCapture, pure_bind]
  repeat' first
    | (apply obs_pure; exact Or.inl rfl)
    | (apply obs_pure; exact Or.inr ⟨_, rfl⟩)
    | (with_reducible apply obs_any; intro value)
    | split

/-- Conversion captures preserve successful output potential at zero atom
reserve. This concerns the returned expression, not the emitted program. -/
theorem conversion_capture_output_potential (w : ExprWeights) (hz : w.atom = 0)
    (C : Contract) (arm : ElabAgree.Conversion.Arm) (f : String) (e : RawExpr) :
    Obs (arm.capture C f e) (fun out => exprPotential w out.2 ≤ exprPotential w e) := by
  intro sc st memo out st' memo' run
  cases arm with
  | address =>
    dsimp only [ElabAgree.Conversion.Arm.capture] at run
    rcases addressCapture_shape C e sc st memo out st' memo' run with h | ⟨x, h⟩
    · rw [h]; exact Nat.le_refl _
    · rw [h]; simp only [exprPotential, hz]; exact Nat.zero_le _
  | enum members =>
    dsimp only [ElabAgree.Conversion.Arm.capture] at run
    obtain ⟨x, h⟩ := enumCapture_name C members e sc st memo out st' memo' run
    rw [h]; simp only [exprPotential, hz]; exact Nat.zero_le _
  | cast =>
    dsimp only [ElabAgree.Conversion.Arm.capture] at run
    obtain ⟨x, h⟩ := castCapture_name C f e sc st memo out st' memo' run
    rw [h]; simp only [exprPotential, hz]; exact Nat.zero_le _

/-- The actual conversion argument/capture schedule preserves the call's
potential when the supplied argument callback preserves its input potential.
All arity refusals remain in the action and produce no successful observation. -/
theorem conversion_run_output_potential (w : ExprWeights) (hz : w.atom = 0)
    (C : Contract) (h : RawExpr → ElabM (SProg C × RawExpr))
    (arm : ElabAgree.Conversion.Arm) (f : String) (args : List RawExpr)
    (hh : ∀ a ∈ args, Obs (h a) (fun out => exprPotential w out.2 ≤ exprPotential w a)) :
    Obs (arm.run C h f args)
      (fun out => exprPotential w out.2 ≤ exprPotential w (.call f args)) := by
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact obs_throw
  · unfold ElabAgree.Conversion.Arm.run
    with_reducible apply obs_bind (hh a (by simp))
    rintro ⟨P, a'⟩ ha
    with_reducible apply obs_bind (conversion_capture_output_potential w hz C arm f a')
    rintro ⟨Q, e⟩ he
    with_reducible apply obs_pure
    simp only [Prod.snd] at ha he
    simp only [exprPotential, exprPotentials, Nat.max_zero]
    omega
  · exact obs_throw

/-- Transfer the bound through the exact production selector, including its
builtin/enum/cast priority. The selector premise identifies an arm, not a new
public admission condition; other ordinary-call families remain separate. -/
theorem hoist_conversion_output_potential (w : ExprWeights) (hz : w.atom = 0)
    (C : Contract) (rc : ElabRec C) (f : String) (args : List RawExpr)
    (arm : ElabAgree.Conversion.Arm) (sc : ElabScope)
    (selected : ElabAgree.Conversion.select C sc f args = some arm)
    (hh : ∀ a ∈ args, Obs (rc.hoist a)
      (fun out => exprPotential w out.2 ≤ exprPotential w a))
    (st : ECtx × Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (st' : ECtx × Nat) (memo' : CallMemo)
    (run : hoistWith C rc (.call f args) sc st memo = .ok ((out, st'), memo')) :
    exprPotential w out.2 ≤ exprPotential w (.call f args) := by
  rw [ElabAgree.Conversion.hoistWith_conversion C rc sc f args arm selected st memo] at run
  exact conversion_run_output_potential w hz C rc.hoist arm f args hh
    sc st memo out st' memo' run

/-- Numeric and enum captures always return names. Address passthroughs are
excluded from this helper's arm classification, not from public source inputs. -/
theorem conversion_capture_name (C : Contract) (arm : ElabAgree.Conversion.Arm)
    (captured : arm ≠ .address) (f : String) (e : RawExpr) :
    Obs (arm.capture C f e) (fun out => ∃ x, out.2 = .name x) := by
  cases arm with
  | address => exact (captured rfl).elim
  | enum members => exact enumCapture_name C members e
  | cast => exact castCapture_name C f e

/-- The selected numeric/enum schedule needs no invariant of its argument
callback to prove its successful result is captured. Arity errors are retained. -/
theorem conversion_run_name (C : Contract)
    (h : RawExpr → ElabM (SProg C × RawExpr))
    (arm : ElabAgree.Conversion.Arm) (captured : arm ≠ .address)
    (f : String) (args : List RawExpr) :
    Obs (arm.run C h f args) (fun out => ∃ x, out.2 = .name x) := by
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact obs_throw
  · unfold ElabAgree.Conversion.Arm.run
    with_reducible apply obs_any
    rintro ⟨P, a'⟩
    with_reducible apply obs_bind (conversion_capture_name C arm captured f a')
    rintro ⟨Q, e⟩ he
    with_reducible apply obs_pure
    exact he
  · exact obs_throw

/-- Actual selected numeric/enum calls have exactly the atom potential on
success, with arbitrary callback outputs and no zero-weight assumption. -/
theorem hoist_captured_conversion_output_potential (w : ExprWeights)
    (C : Contract) (rc : ElabRec C) (f : String) (args : List RawExpr)
    (arm : ElabAgree.Conversion.Arm) (captured : arm ≠ .address) (sc : ElabScope)
    (selected : ElabAgree.Conversion.select C sc f args = some arm)
    (st : ECtx × Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (st' : ECtx × Nat) (memo' : CallMemo)
    (run : hoistWith C rc (.call f args) sc st memo = .ok ((out, st'), memo')) :
    exprPotential w out.2 = w.atom := by
  rw [ElabAgree.Conversion.hoistWith_conversion C rc sc f args arm selected st memo] at run
  obtain ⟨x, shape⟩ := conversion_run_name C rc.hoist arm captured f args
    sc st memo out st' memo' run
  rw [shape]
  rfl

/-- Encoding returns a captured name irrespective of callback outputs.
The bound is on the returned expression, not the emitted encoding program. -/
theorem encode_output_potential (w : ExprWeights) (C : Contract) (rc : ElabRec C)
    (std strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) :
    Obs (abiEncodeWith C rc std strs args marks sel)
      (fun out => exprPotential w out.2 = w.atom) := by
  intro sc st memo out st' memo' run
  obtain ⟨x, shape⟩ := encode_result_name C rc std strs args marks sel
    sc st st' memo memo' out run
  rw [shape]
  rfl

/-- Actual builtin hash dispatch returns a name even with arbitrary supplied
callbacks. Shadowed names are not silently treated as builtin calls. -/
theorem functional_hash_output_potential (w : ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (kind : HashKind) (args : List RawExpr) (sc : ElabScope)
    (builtin : sc.funs.all (·.1 != kind.toStr) = true)
    (st : ECtx × Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (st' : ECtx × Nat) (memo' : CallMemo)
    (run : functional C k (.hoist (.call kind.toStr args)) sc st memo =
      .ok ((out, st'), memo')) :
    exprPotential w out.2 = w.atom := by
  change knotF C k (.hoist (.call kind.toStr args)) sc st memo = _ at run
  rw [ElabAgree.HoistConditional.hash_entry_run k kind args sc st memo builtin] at run
  obtain ⟨x, shape⟩ := hash_result_name C _ _ _ kind.toStr args
    sc st st' memo memo' out run
  rw [shape]
  rfl

/-- The actual internal decoder returns a name on success, without a callback
output hypothesis. This does not cover the public decoder's forwarding arm. -/
theorem functional_internalDecode_output_potential (w : ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (args : List RawExpr) (sc : ElabScope)
    (builtin : sc.funs.all (·.1 != abiDecodeName) = true)
    (st : ECtx × Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (st' : ECtx × Nat) (memo' : CallMemo)
    (run : functional C k (.hoist (.call abiDecodeName args)) sc st memo =
      .ok ((out, st'), memo')) :
    exprPotential w out.2 = w.atom := by
  change knotF C k (.hoist (.call abiDecodeName args)) sc st memo = _ at run
  rw [ElabAgree.HoistConditional.decode_entry_run k abiDecodeName args sc st memo
    (Or.inr rfl) builtin] at run
  obtain ⟨x, shape⟩ := decode_internal_result_name C _ _ _ _ abiDecodeName args
    (by decide) sc st st' memo memo' out run
  rw [shape]
  rfl

/-- The nonliteral ERC-7201 request preserves operand potential when its
specific generated operators and calls have zero reserve. No global weights
or successful execution are asserted here. -/
theorem erc7201_request_potential (w : ExprWeights) (hz : w.atom = 0)
    (band : w.binary .band = 0) (sub : w.binary .subW = 0)
    (cast : w.call "uint256" = 0) (hash : w.call "keccak256" = 0)
    (encode : w.call "abi.encode" = 0) (a : RawExpr) :
    exprPotential w (ElabAgree.erc7201Synth a) = exprPotential w a := by
  simp only [ElabAgree.erc7201Synth, exprPotential, exprPotentials,
    hz, band, sub, cast, hash, encode, Nat.zero_add, Nat.max_zero]

/-- With a positive outer reserve, the actual nonliteral ERC-7201 request
strictly decreases potential. Reaching that request remains a separate fact. -/
theorem erc7201_request_potential_lt (w : ExprWeights) (hz : w.atom = 0)
    (band : w.binary .band = 0) (sub : w.binary .subW = 0)
    (cast : w.call "uint256" = 0) (hash : w.call "keccak256" = 0)
    (encode : w.call "abi.encode" = 0) (reserve : 0 < w.call "erc7201") (a : RawExpr) :
    exprPotential w (ElabAgree.erc7201Synth a) < exprPotential w (.call "erc7201" [a]) := by
  rw [erc7201_request_potential w hz band sub cast hash encode]
  simp only [exprPotential, exprPotentials, Nat.max_zero]
  omega

/-- The public decoder's exact internal request preserves both input
expressions and adds only two zero-potential numeric arguments. The strict
reserve inequality is local to this syntactic edge, not a public admission. -/
theorem decode_request_potential_lt (w : ExprWeights) (hz : w.atom = 0)
    (reserve : w.call abiDecodeName < w.call "abi.decode")
    (C : Contract) (b T : RawExpr) :
    exprPotential w (.call abiDecodeName [b, T, .num 0, .num (decodeHeadWords C T)]) <
      exprPotential w (.call "abi.decode" [b, T]) := by
  simp only [exprPotential, exprPotentials, hz, Nat.max_zero]
  omega

/-- Public decoding forwards to the actual generated internal request.
The callback bound is needed only for a well-shaped argument list; all original
arity and tuple refusals remain in the computation. -/
theorem publicDecode_output_potential (w : ExprWeights) (hz : w.atom = 0)
    (reserve : w.call abiDecodeName ≤ w.call "abi.decode")
    (C : Contract) (rc : ElabRec C) (args : List RawExpr)
    (hh : ∀ b T, args = [b, T] → Obs
      (rc.hoist (.call abiDecodeName [b, T, .num 0, .num (decodeHeadWords C T)]))
      (fun out => exprPotential w out.2 ≤
        exprPotential w (.call abiDecodeName [b, T, .num 0, .num (decodeHeadWords C T)]))) :
    Obs (abiDecodeWith C rc.hoist rc.abiMemBytes rc.elabStmtsP rc.abiDecodeBytes
      "abi.decode" args) (fun out => exprPotential w out.2 ≤ exprPotential w (.call "abi.decode" args)) := by
  rcases args with _ | ⟨b, _ | ⟨T, _ | ⟨extra, rest⟩⟩⟩
  · exact obs_throw
  · exact obs_throw
  · rw [decode_front_eq]
    split
    · exact obs_throw
    · intro sc st memo out st' memo' run
      have bound := hh b T rfl sc st memo out st' memo' run
      simp only [exprPotential, exprPotentials, hz, Nat.max_zero] at bound ⊢
      omega
  · exact obs_throw

/-- Lift the public decoder bound through actual builtin dispatch. The
forwarded callback obligation remains explicit, rather than an assumed public
recursive equation or a proof that decoding succeeds. -/
theorem functional_publicDecode_output_potential (w : ExprWeights) (hz : w.atom = 0)
    (reserve : w.call abiDecodeName ≤ w.call "abi.decode") (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (args : List RawExpr)
    (hh : ∀ b T, args = [b, T] → Obs
      ((ElabAgree.callBodyRec C k).hoist
        (.call abiDecodeName [b, T, .num 0, .num (decodeHeadWords C T)]))
      (fun out => exprPotential w out.2 ≤
        exprPotential w (.call abiDecodeName [b, T, .num 0, .num (decodeHeadWords C T)])))
    (sc : ElabScope) (builtin : sc.funs.all (·.1 != "abi.decode") = true)
    (st : ECtx × Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (st' : ECtx × Nat) (memo' : CallMemo)
    (run : functional C k (.hoist (.call "abi.decode" args)) sc st memo =
      .ok ((out, st'), memo')) :
    exprPotential w out.2 ≤ exprPotential w (.call "abi.decode" args) := by
  change knotF C k (.hoist (.call "abi.decode" args)) sc st memo = _ at run
  rw [ElabAgree.HoistConditional.decode_entry_run k "abi.decode" args sc st memo
    (Or.inl rfl) builtin] at run
  exact publicDecode_output_potential w hz reserve C (ElabAgree.callBodyRec C k)
    args hh sc st memo out st' memo' run

/-- ERC-7201's helper preserves output potential from the exact nonliteral
request's bound; literal folding and malformed arities need no callback bound. -/
theorem erc7201_output_potential (w : ExprWeights) (hz : w.atom = 0)
    (band : w.binary .band = 0) (sub : w.binary .subW = 0)
    (cast : w.call "uint256" = 0) (hash : w.call "keccak256" = 0)
    (encode : w.call "abi.encode" = 0) (C : Contract)
    (H : RawExpr → ElabM (SProg C × RawExpr)) (args : List RawExpr)
    (hh : ∀ a, args = [a] → a.bytesLit? = none → Obs (H (ElabAgree.erc7201Synth a))
      (fun out => exprPotential w out.2 ≤ exprPotential w (ElabAgree.erc7201Synth a))) :
    Obs (hoistERC7201With C H args)
      (fun out => exprPotential w out.2 ≤ exprPotential w (.call "erc7201" args)) := by
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact obs_throw
  · cases literal : a.bytesLit? with
    | none =>
      rw [ElabAgree.hoistERC7201With_synth C H a literal]
      intro sc st memo out st' memo' run
      have bound := hh a rfl literal sc st memo out st' memo' run
      rw [erc7201_request_potential w hz band sub cast hash encode] at bound
      simp only [exprPotential, exprPotentials, Nat.max_zero]
      omega
    | some bs =>
      rw [ElabAgree.hoistERC7201With_literal C H a bs literal]
      apply obs_pure
      simp only [exprPotential, hz]
      exact Nat.zero_le _
  · exact obs_throw

/-- Actual packed encoding and concatenation return captured names after
argument preparation, independently of all supplied callback outputs. -/
theorem functional_packed_output_potential (w : ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (f : String) (args : List RawExpr)
    (route : f = "abi.encodePacked" ∨ f = "string.concat" ∨ f = "bytes.concat")
    (sc : ElabScope) (builtin : sc.funs.all (·.1 != f) = true)
    (st : ECtx × Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (st' : ECtx × Nat) (memo' : CallMemo)
    (run : functional C k (.hoist (.call f args)) sc st memo = .ok ((out, st'), memo')) :
    exprPotential w out.2 = w.atom := by
  change knotF C k (.hoist (.call f args)) sc st memo = _ at run
  rw [ElabAgree.HoistConditional.packed_entry_run k f args sc st memo route builtin] at run
  have bound : Obs (ElabAgree.HoistConditional.packedEntry k f args)
      (fun out => exprPotential w out.2 = w.atom) := by
    unfold ElabAgree.HoistConditional.packedEntry
    with_reducible apply obs_any
    intro marks
    with_reducible apply obs_any
    rintro ⟨P, args'⟩
    with_reducible apply obs_bind (encode_output_potential w C _ false _ _ marks none)
    rintro ⟨Q, e⟩ he
    with_reducible apply obs_pure
    exact he
  exact bound sc st memo out st' memo' run

/-- Actual selector/signature/encodeCall dispatch retains its preparation and
refusals; successful output has atom potential regardless of callback outputs. -/
theorem functional_selector_output_potential (w : ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (f : String) (args : List RawExpr)
    (route : f = "abi.encodeWithSelector" ∨ f = "abi.encodeWithSignature" ∨ f = "abi.encodeCall")
    (sc : ElabScope) (builtin : sc.funs.all (·.1 != f) = true)
    (st : ECtx × Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (st' : ECtx × Nat) (memo' : CallMemo)
    (run : functional C k (.hoist (.call f args)) sc st memo = .ok ((out, st'), memo')) :
    exprPotential w out.2 = w.atom := by
  change knotF C k (.hoist (.call f args)) sc st memo = _ at run
  rw [ElabAgree.HoistConditional.selector_entry_run k f args sc st memo route builtin] at run
  have bound : Obs (do
      let (P, sel, rest, marks) ← ElabAgree.HoistConditional.selectorPreparation k f args
      let (Q, e) ← abiEncodeWith C (ElabAgree.callBodyRec C k) true false rest marks (some sel)
      pure (P ++ Q, e)) (fun out => exprPotential w out.2 = w.atom) := by
    with_reducible apply obs_any
    rintro ⟨P, sel, rest, marks⟩
    with_reducible apply obs_bind (encode_output_potential w C _ true false rest marks (some sel))
    rintro ⟨Q, e⟩ he
    with_reducible apply obs_pure
    exact he
  exact bound sc st memo out st' memo' run

/-- Actual ERC-7201 dispatch transports the helper bound with builtin shadowing. -/
theorem functional_erc7201_output_potential (w : ExprWeights) (hz : w.atom = 0)
    (band : w.binary .band = 0) (sub : w.binary .subW = 0)
    (cast : w.call "uint256" = 0) (hash : w.call "keccak256" = 0)
    (encode : w.call "abi.encode" = 0) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (args : List RawExpr)
    (hh : ∀ a, args = [a] → a.bytesLit? = none →
      Obs ((ElabAgree.callBodyRec C k).hoist (ElabAgree.erc7201Synth a))
        (fun out => exprPotential w out.2 ≤ exprPotential w (ElabAgree.erc7201Synth a)))
    (sc : ElabScope) (builtin : sc.funs.all (·.1 != "erc7201") = true)
    (st : ECtx × Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (st' : ECtx × Nat) (memo' : CallMemo)
    (run : functional C k (.hoist (.call "erc7201" args)) sc st memo =
      .ok ((out, st'), memo')) :
    exprPotential w out.2 ≤ exprPotential w (.call "erc7201" args) := by
  change hoistWith C (ElabAgree.callBodyRec C k) (.call "erc7201" args) sc st memo = _ at run
  have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
      (read >>= F) sc st memo = F sc sc st memo := rfl
  have fold : (liftM (RawExpr.call "erc7201" args).foldConst : ElabM RawExpr) =
      pure (.call "erc7201" args) := rfl
  unfold hoistWith at run
  rw [fold] at run
  simp -zeta only [pure_bind] at run
  change ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo = _ at run
  rw [read_at] at run
  have hprefix : "erc7201".startsWith "#bytesPrefix" = false := by decide
  have name : ("erc7201" == "erc7201") = true := rfl
  simp -zeta only [builtin, hprefix, name, Bool.true_and, Bool.false_eq_true,
    if_false, if_true, bind_pure] at run
  exact erc7201_output_potential w hz band sub cast hash encode C
    (ElabAgree.callBodyRec C k).hoist args hh sc st memo out st' memo' run

end WeightedHoist

#print axioms functional_newArr_output_name
#print axioms functional_incDec_output_name
#print axioms functional_newArr_output_potential
#print axioms functional_incDec_output_potential

#print axioms functional_opAssign
#print axioms functional_opAssign_output
#print axioms functional_opAssign_output_potential

#print axioms opAssign_rank
#print axioms functional_opAssign_rank_agree

#print axioms functional_unchecked_rank_agree
#print axioms unchecked_child_rank
#print axioms uncheckStmts_height
#print axioms uncheck_name_reflect
#print axioms uncheck_height_le
#print axioms trace_agree_sites
#print axioms traceV2_agree_sites
#print axioms closedStatement_neg_independent
#print axioms functional_twice_neg_independent
#print axioms produceRaw_independent
#print axioms functional_unchecked_neg
#print axioms unchecked_neg_rank
#print axioms functional_twice_neg_run
#print axioms functional_twice_unchecked_neg
#print axioms placedFunctional_twice_neg

#print axioms functional_unchecked
end Solidity.UncheckedNegationEntryV2
