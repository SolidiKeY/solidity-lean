import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Reason

/-! Computed revert data: the reason's hoists, then one memory local generated from
what they return. -/

namespace Solidity.ElabAgree.StmtDecreases

open Semantics ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The memory local generated to hold the data `m`. -/
abbrev holder (T x : String) (m : RawExpr) : RawStmt := .declMemory (.named T) x (some m)

/-- The holder of whatever hoisting `m` returns is admitted, under every name. -/
def Held (k : DecodeKnot C) (B : DecodeSite → Prop) (T : String) (sc : ElabScope) (m : RawExpr) : Prop :=
  ∀ v st memo st' memo', (callBodyRec C k).hoist m sc st memo = .ok ((v, st'), memo') →
    ∀ x st memo, B ⟨.stmt (holder T x v.2), sc, st, memo⟩

/-- Data already in a memory local is read there; other data is held first. -/
theorem abiMem_below (m : RawExpr) (sc st memo) (body : ∀ x st memo, B ⟨.stmt (holder "bytes" x m), sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).abiMemBytes m) sc st memo := by
  change Below C k B (fun K => abiMemBytesWith C (fun s => K (.stmt s)) m) sc st memo
  have held (st memo) : Below C k B (fun K => do
      let x := toString (← freshCapture "mv")
      pure (← elabStmtsPWith C (fun s => K (.stmt s)) [.declMemory (.named "bytes") x (some m)], x)) sc st memo :=
    .bind (.const _ _ _ _) fun _ _ _ _ => .bind (stmts_below _ _ _ _ fun t ht st memo => by
      rw [List.mem_singleton.mp ht]; exact body _ st memo) fun _ _ _ _ => .const _ _ _ _
  unfold abiMemBytesWith
  split
  · refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    split
    · exact .const _ _ _ _
    · exact held _ _
  · exact held _ _

/-- The arm of revert data: the holder only. -/
theorem revertData_final {w : RawExpr → RawStmt} (form : w = .revertReason ∨ w = .revertRaw) (m : RawExpr)
    (sc st memo) (body : ∀ x st memo, B ⟨.stmt (holder "bytes" x m), sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (w m)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  rcases form with rfl | rfl
  all_goals
    unfold elabStmt1With
    dsimp only
    repeat' first
      | exact .const _ _ _ _
      | refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      | refine .bind (abiMem_below m sc _ _ body) fun _ _ _ _ => ?_
      | split

/-- The data is hoisted, unless it is the literal reason of a `revert`; the final
arm of what is left reaches the holder only. -/
theorem revertData_hoist {w : RawExpr → RawStmt} (form : w = .revertReason ∨ w = .revertRaw) (m : RawExpr)
    {sc} (hoists : Hoists k B sc m) (held : Held k B "bytes" sc m)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P m' st memo, (∀ st memo, Below C k B (fun K => (callBodyRec C K).elabStmt1 (w m')) sc st memo) →
      Below C k B (fun K => G K (P, w m')) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (w m) >>= G K) sc st memo := by
  have computed (st memo) : Below C k B (fun K => ((callBodyRec C K).hoist m >>= fun v =>
      pure (v.1, w v.2)) >>= G K) sc st memo := by
    simp only [bind_assoc, pure_bind]
    exact .bind (hoists _ _) fun v _ _ run => tail _ _ _ _ fun st memo =>
      revertData_final form _ _ _ _ (held v _ _ _ _ run)
  rcases form with rfl | rfl <;> simp only [StmtConditional.statementPrepare_eq] <;>
    unfold hoistStmtWith <;> dsimp only
  · by_cases lit : m.bytesLit?.isSome = true
    · simp only [if_pos lit, pure_bind]
      refine tail _ _ _ _ fun st memo => ?_
      obtain ⟨bs, eq⟩ := Option.isSome_iff_exists.mp lit
      refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
      unfold elabStmt1With; dsimp only; rw [eq]; exact .const _ _ _ _
    · simp only [if_neg lit]; exact computed _ _
  · exact computed _ _

/-- `revert(s);` and raw revert data: the data's requests, then its holder. -/
theorem revertData_below {w : RawExpr → RawStmt} (form : w = .revertReason ∨ w = .revertRaw) (m : RawExpr)
    (sc st memo) (own : ∀ m', Prepared C sc st.1 (w m) (w m') → Hoists k B sc m' ∧ Held k B "bytes" sc m') :
    Below C k B (fun K => knotF C K (.stmt (w m))) sc st memo := by
  have shape := form
  rcases form with rfl | rfl
  all_goals
    refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
    unfold elabStmtPWith
    repeat' first
      | check_stage
      | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
    obtain ⟨hoists, held⟩ := own _ own_recorded
    refine revertData_hoist shape _ hoists held _ _ _ fun _ _ _ _ final => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (final _ _) fun _ _ _ _ => ?_
    target_finish

/-- With a computed reason, the condition, the reason and its holder come first;
the statement then reads the holder. -/
theorem requireHeld_hoist (c m : RawExpr) {sc} (lit : m.bytesLit? = none) (hc : Hoists k B sc c)
    (hm : Hoists k B sc m) (held : Held k B "string" sc m)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P c' x st memo, Below C k B (fun K => G K (P, .requireReason c' (.name x))) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (.requireReason c m) >>= G K) sc st memo := by
  simp only [StmtConditional.statementPrepare_eq]
  unfold hoistStmtWith
  dsimp only
  simp only [lit, Option.isSome_none, Bool.false_eq_true, if_false, ite_self, bind_assoc, pure_bind]
  refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
  refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
  refine .bind (hc _ _) fun _ _ _ _ => ?_
  refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
  refine .bind (hm _ _) fun v _ _ run => ?_
  refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
  refine .bind (stmts_below [holder "string" _ v.2] _ _ _ fun t ht st memo => ?_) fun _ _ _ _ => tail _ _ _ _ _
  rw [List.mem_singleton.mp ht]; exact held v _ _ _ _ run _ st memo

/-- After the passes: the hoists, the holder and the generated revert that reads it. -/
scoped macro "held_finish " lit:ident hc:ident hm:ident held:ident body:ident : tactic => `(tactic|
  (refine requireHeld_hoist _ _ $lit $hc $hm $held _ _ _ fun _ _ _ _ _ => ?_
   refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
   refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
   refine .bind (.transfer (G := fun K => (callBodyRec _ K).elabStmt1 (.ite _ [] [.revertReason _]))
     (fun K => by rw [StmtConditional.statementFinal_eq]; rfl) (reject_below _ _ _ _ _ ($body _))) fun _ _ _ _ => ?_
   target_finish))

/-- `require(c, s);` at a computed `s`: the condition's hoists, the reason's, its
holder, and the generated revert that reads the holder. -/
theorem requireHeld_below (c m : RawExpr) (sc st memo)
    (own : ∀ c' m', Prepared C sc st.1 (.requireReason c m) (.requireReason c' m') →
      m'.bytesLit? = none ∧ Hoists k B sc c' ∧ Hoists k B sc m' ∧ Held k B "string" sc m')
    (body : ∀ x st memo, B ⟨.stmt (.revertReason (.name x)), {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.requireReason c m))) sc st memo := by
  pair_preprocess
  all_goals
    obtain ⟨lit, hc, hm, held⟩ := own _ _ own_recorded
    held_finish lit hc hm held body

end Solidity.ElabAgree.StmtDecreases
