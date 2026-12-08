import Solidity.Syntax.Elab.UncheckedNegationEntryV2
import Solidity.Syntax.Elab.UncheckedPublicEntryV2
import Solidity.Syntax.Elab.MeasureV3
import Solidity.Correctness.Elab.HoistWriteCongruence
import Solidity.Correctness.Elab.KnotStable.HoistPowerConditional
import Solidity.Correctness.Elab.KnotStable.StmtConditional
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Final

/-! Full-action routes for the additive functional. These are not equations
for a recursive public fixed point, whose construction remains separate. -/
namespace Solidity.UncheckedNegationEntryV2
variable [FreshNames]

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
