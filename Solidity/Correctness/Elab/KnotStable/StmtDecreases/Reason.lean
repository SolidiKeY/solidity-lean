import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Target

/-! `require` with a message and literal reasons: the condition's hoists, then the
one generated revert statement. -/

namespace Solidity.ElabAgree.StmtDecreases

open Semantics ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The callback-free checks and rewriting passes of statement preparation. -/
scoped macro "single_stages" : tactic => `(tactic|
  repeat' first
    | check_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done)))

/-- The one-expression passes, also past composed checks. -/
scoped macro "single_preprocess" : tactic => `(tactic|
  (refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
   unfold elabStmtPWith
   single_stages))

/-- The arm of `if (c) { } else { s }`: that one statement. -/
theorem reject_below (c : RawExpr) (s : RawStmt) (sc st memo)
    (body : ∀ st memo, B ⟨.stmt s, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.ite c [] [s])) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  exact arm_below c [] [s] sc st memo (by simpa using body)

/-- A literal reason is kept whole and allocates nothing. -/
theorem revertReason_shape {m : RawExpr} (lit : m.bytesLit?.isSome = true) (K : DecodeKnot C) :
    (callBodyRec C K).hoistStmt (.revertReason m) = pure ([], .revertReason m) := by
  rw [StmtConditional.statementPrepare_eq]; unfold hoistStmtWith; dsimp only; rw [if_pos lit]

/-- The final arm emits a literal reason directly. -/
theorem revertReason_final {m : RawExpr} (lit : m.bytesLit?.isSome = true) (sc st memo) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.revertReason m)) sc st memo := by
  obtain ⟨bs, eq⟩ := Option.isSome_iff_exists.mp lit
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  unfold elabStmt1With
  dsimp only
  rw [eq]
  exact .const _ _ _ _

/-- `revert(s);` at a literal `s`: no callback. -/
theorem revertReason_below (m : RawExpr) (sc st memo)
    (literal : ∀ m', Prepared C sc st.1 (.revertReason m) (.revertReason m') → m'.bytesLit?.isSome = true) :
    Below C k B (fun K => knotF C K (.stmt (.revertReason m))) sc st memo := by
  single_preprocess
  all_goals
    have lit := literal _ own_recorded
    simp only [revertReason_shape lit, pure_bind]
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (revertReason_final lit _ _ _) fun _ _ _ _ => ?_
    target_finish

/-- `requireMsg_below` for any hoist of the condition. -/
theorem requireMsg_hoists (c : RawExpr) (m : String) (sc st memo)
    (own : ∀ c', Prepared C sc st.1 (.requireMsg c m) (.requireMsg c' m) → Hoists k B sc c')
    (body : ∀ st memo, B ⟨.stmt (.revertMsg m), {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.requireMsg c m))) sc st memo := by
  own_preprocess
  all_goals
    own_hoists (.requireMsg · m) by own
    unfold elabStmt1With
    dsimp only
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .ite (fun _ => reject_below _ _ _ _ _ body) fun _ => ?_
    refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
    unfold elabStmt1With
    exact .const _ _ _ _

/-- `require(c, "m");`: the condition's requests and, where the data is read, the
generated revert. -/
theorem requireMsg_below (c : RawExpr) (m : String) (sc st memo)
    (own : ∀ c', Prepared C sc st.1 (.requireMsg c m) (.requireMsg c' m) → quiet c' = true ∧
      ∀ r ∈ requests C c', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩)
    (body : ∀ st memo, B ⟨.stmt (.revertMsg m), {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.requireMsg c m))) sc st memo :=
  requireMsg_hoists c m sc st memo (fun _ h => quiet_hoists (own _ h)) body

/-- `requireReason_hoist` for any hoist of the condition. -/
theorem requireReason_hoist_any (c m : RawExpr) (lit : m.bytesLit?.isSome = true) {sc} (h : Hoists k B sc c)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P c' st memo, Below C k B (fun K => G K (P, .requireReason c' m)) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (.requireReason c m) >>= G K) sc st memo := by
  simp only [StmtConditional.statementPrepare_eq]
  unfold hoistStmtWith
  dsimp only
  simp only [bind_assoc, if_pos lit, pure_bind]
  repeat' first
    | exact tail _ _ _ _
    | exact .refused _ _ _ _ _
    | refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    | refine .bind (h _ _) fun _ _ _ _ => ?_
    | refine .ite (fun _ => ?_) (fun _ => ?_)
    | split

/-- With a literal reason, only the condition is hoisted. -/
theorem requireReason_hoist (c m : RawExpr) (lit : m.bytesLit?.isSome = true) (hq : quiet c = true)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (sc st memo)
    (h : ∀ r ∈ requests C c, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩)
    (tail : ∀ P c' st memo, Below C k B (fun K => G K (P, .requireReason c' m)) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (.requireReason c m) >>= G K) sc st memo :=
  requireReason_hoist_any c m lit (quiet_hoists ⟨hq, h⟩) G st memo tail

/-- After hoisting a reason, certify the generated revert and finish the statement. -/
scoped macro "require_reason_finish " body:term:max : tactic => `(tactic|
  (refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
   refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
   refine .bind (.transfer (G := fun K => (callBodyRec _ K).elabStmt1 (.ite _ [] [.revertReason _]))
     (fun K => by rw [StmtConditional.statementFinal_eq]; rfl) (reject_below _ _ _ _ _ $body)) fun _ _ _ _ => ?_
   target_finish))

/-- Use the literal-reason hoister before the shared finishing stages. -/
scoped macro "literal_finish " lit:ident hoists:ident body:term:max : tactic => `(tactic|
  (refine requireReason_hoist_any _ _ $lit $hoists _ _ _ fun _ _ _ _ => ?_
   require_reason_finish $body))

/-- `requireReason_below` for any hoist of the condition. -/
theorem requireReason_hoists (c m : RawExpr) (sc st memo)
    (own : ∀ c' m', Prepared C sc st.1 (.requireReason c m) (.requireReason c' m') →
      m'.bytesLit?.isSome = true ∧ Hoists k B sc c' ∧
      ∀ st memo, B ⟨.stmt (.revertReason m'), {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.requireReason c m))) sc st memo := by
  pair_preprocess
  all_goals
    obtain ⟨lit, hc, body⟩ := own _ _ own_recorded
    literal_finish lit hc body

/-- `require(c, s);` at a literal `s`: the condition's requests and the generated revert. -/
theorem requireReason_below (c m : RawExpr) (sc st memo)
    (own : ∀ c' m', Prepared C sc st.1 (.requireReason c m) (.requireReason c' m') →
      m'.bytesLit?.isSome = true ∧ quiet c' = true ∧
      (∀ r ∈ requests C c', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) ∧
      ∀ st memo, B ⟨.stmt (.revertReason m'), {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.requireReason c m))) sc st memo :=
  requireReason_hoists c m sc st memo fun c' m' h =>
    have ⟨lit, hq, reqs, body⟩ := own c' m' h
    ⟨lit, quiet_hoists ⟨hq, reqs⟩, body⟩

end Solidity.ElabAgree.StmtDecreases
