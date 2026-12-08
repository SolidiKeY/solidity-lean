import Solidity.Syntax.Elab.UncheckedNegationEntryV2
import Solidity.Correctness.Elab.KnotStable.StmtConditional

/-! Full-action routes for the additive functional. These are not equations
for a recursive public fixed point, whose construction remains separate. -/
namespace Solidity.UncheckedNegationEntryV2
variable [FreshNames]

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

#print axioms functional_unchecked_neg
#print axioms unchecked_neg_rank
#print axioms functional_twice_neg_run
#print axioms functional_twice_unchecked_neg
#print axioms placedFunctional_twice_neg

#print axioms functional_unchecked
end Solidity.UncheckedNegationEntryV2
