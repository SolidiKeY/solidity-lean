import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Hoist

/-!
# The callback helpers refine with their callbacks

`ProdUp` is the refinement of two producer records at a scope and at its nested
blocks.  The two self-call bodies observe a refusal, so there alone the inlined
call must agree exactly (`self`, `receive`); every other field refines.
-/

namespace Solidity.ElabRefine

open Solidity Semantics ElabAgree

variable (C : Contract)

/-- Refinement of two producer records at a scope and at its nested blocks. -/
structure ProdUp (b : String) (sc : ElabScope) (rc rd : PanicProducerRec C) : Prop where
  extDispatch : ∀ h ty ps rs as res w n,
    Up b sc (rc.extDispatch h ty ps rs as res w n) (rd.extDispatch h ty ps rs as res w n)
  elabStmtsP : ∀ ss, Up b sc (rc.elabStmtsP ss) (rd.elabStmtsP ss)
  elabScope : ∀ Γ ss, Up b sc (rc.elabScope Γ ss) (rd.elabScope Γ ss)
  branchStmtsP : ∀ ss, Up b { sc with top := false } (rc.elabStmtsP ss) (rd.elabStmtsP ss)
  branchScope : ∀ Γ ss, Up b { sc with top := false } (rc.elabScope Γ ss) (rd.elabScope Γ ss)
  elabCallRet : ∀ f as res w t c n sf, (c = true → sc.top = true) →
    Up b sc (rc.elabCallRet f as res w t c n sf) (rd.elabCallRet f as res w t c n sf)
  self : ∀ g as t, (sc.funs.find? (·.1 == g)).isSome →
    Agree sc (rc.elabCallRet g as none 256 t false false true)
      (rd.elabCallRet g as none 256 t false false true)
  receive : ∀ as funs v, (sc.funs.find? (·.1 == "receive")).isSome →
    funs.map (·.1) = sc.funs.map (·.1) →
    Agree { sc with funs := funs, selfValue := v }
      (rc.elabCallRet "receive" as none 256 true false false true)
      (rd.elabCallRet "receive" as none 256 true false false true)

variable [FreshNames] {C} {b : String} {sc : ElabScope}
variable {H K : RawExpr → ElabM (SProg C × RawExpr)} {S T : RawStmt → ElabM (SProg C)}
variable {A B : List RawStmt → ElabM (SProg C)} {pc pd : PanicProducerRec C}

theorem hoistCallArgsWith_up (h : ∀ e, Up b sc (H e) (K e)) (hs : ∀ s, Up b sc (S s) (T s))
    (f : String) (args : List RawExpr) :
    Up b sc (hoistCallArgsWith C H S f args) (hoistCallArgsWith C K T f args) := by
  unfold hoistCallArgsWith
  up_run
  all_goals first | exact hoistArgsWith_up h _ | exact h _ | exact elabStmtsPWith_up hs _

theorem hoistTopWith_up (h : ∀ e, Up b sc (H e) (K e)) (e : RawExpr) :
    Up b sc (hoistTopWith C H e) (hoistTopWith C K e) := by
  unfold hoistTopWith
  up_run
  all_goals first | exact h _ | exact hoistBinopWith_up h _ _ _

theorem hoistAssignWith_up (h : ∀ e, Up b sc (H e) (K e)) (l r : RawExpr) :
    Up b sc (hoistAssignWith C H l r) (hoistAssignWith C K l r) := by
  unfold hoistAssignWith
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let t ← Lean.Meta.deltaExpand (← g.getType) (·.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq t]
  up_run
  all_goals first | exact h _ | exact hoistTopWith_up h _

theorem abiMemBytesWith_up (hs : ∀ s, Up b sc (S s) (T s)) (a : RawExpr) :
    Up b sc (abiMemBytesWith C S a) (abiMemBytesWith C T a) := by
  unfold abiMemBytesWith
  up_run
  all_goals exact elabStmtsPWith_up hs _

theorem abiDecodeBytesWith_up (hs : ∀ s, Up b sc (S s) (T s)) (ty d h n) :
    Up b sc (abiDecodeBytesWith C S ty d h n) (abiDecodeBytesWith C T ty d h n) := by
  unfold abiDecodeBytesWith
  up_run
  all_goals exact elabStmtsPWith_up hs _

theorem loopExprWith_up (h : ∀ e, Up b sc (H e) (K e)) (Γ p e w) :
    Up b sc (loopExprWith C H Γ p e w) (loopExprWith C K Γ p e w) := by
  unfold loopExprWith
  up_run

theorem loopQWith_up {L M : (Γ : NCtx) → (p : PrimTy) → RawExpr → String → ElabM (Val C Γ.ctx p)}
    (h : ∀ Γ p e w, Up b sc (L Γ p e w) (M Γ p e w)) (Γ : NCtx) (q : RawInv) :
    Up b sc (loopQWith C L Γ q) (loopQWith C M Γ q) := by
  induction q generalizing Γ with
  | expr e | imp e e' =>
    unfold loopQWith
    up_run
    all_goals exact h _ _ _ _
  | all p x q ih =>
    unfold loopQWith
    up_run
    exact ih _

omit [FreshNames] in
theorem elabBranchWith_up (hb : ∀ s, Up b { sc with top := false } (S s) (T s))
    (ss : List RawStmt) : Up b sc (elabBranchWith C S ss) (elabBranchWith C T ss) := by
  unfold elabBranchWith
  up_run
  exact up_reader (f := fun sc => { sc with top := false }) (elabStmtsPWith_up hb ss)

theorem elabScopeWith_up (h : ∀ ss, Up b sc (A ss) (B ss)) (Γ ss) :
    Up b sc (elabScopeWith C A Γ ss) (elabScopeWith C B Γ ss) := by
  unfold elabScopeWith
  up_run

theorem extDispatchWith_up (h : ∀ ss, Up b sc (A ss) (B ss)) (g ty ps rs as res w n) :
    Up b sc (extDispatchWith C A g ty ps rs as res w n)
      (extDispatchWith C B g ty ps rs as res w n) := by
  unfold extDispatchWith
  up_run
  all_goals exact h _

theorem fnDispatchWith_up (h : ProdUp C b sc pc pd) (g ty as res w n) :
    Up b sc (fnDispatchWith C pc g ty as res w n) (fnDispatchWith C pd g ty as res w n) := by
  unfold fnDispatchWith
  up_run
  all_goals first
    | exact h.extDispatch _ _ _ _ _ _ _ _
    | (refine up_reader (f := fun sc => { sc with top := false }) ?_
       up_run
       all_goals first | exact h.branchStmtsP _ | exact h.branchScope _ _)

theorem fnMemoryDispatchWith_up (h : ProdUp C b sc pc pd) (g ty as) :
    Up b sc (fnMemoryDispatchWith C pc g ty as) (fnMemoryDispatchWith C pd g ty as) := by
  unfold fnMemoryDispatchWith
  up_run
  all_goals exact h.elabStmtsP _

attribute [local irreducible] fnDispatchWith fnMemoryDispatchWith

theorem callValueWith_up (h : ProdUp C b sc pc pd) (hb : ∀ ss, Up b sc (A ss) (B ss))
    (g as res w n) :
    Up b sc (callValueWith C A pc g as res w n) (callValueWith C B pd g as res w n) := by
  unfold callValueWith
  up_run
  all_goals first | exact hb _ | exact h.elabCallRet _ _ _ _ _ _ _ _ nofun

omit [FreshNames] in
theorem elabCallWith_up (h : ProdUp C b sc pc pd) (f as res w n) :
    Up b sc (elabCallWith C pc f as res w n) (elabCallWith C pd f as res w n) := by
  unfold elabCallWith
  up_run
  exact h.elabCallRet _ _ _ _ _ _ _ _ nofun

theorem elabMemCallWith_up (h : ProdUp C b sc pc pd) (f as R k) :
    Up b sc (elabMemCallWith C pc f as R k) (elabMemCallWith C pd f as R k) := by
  unfold elabMemCallWith
  up_run
  all_goals first
    | exact h.elabCallRet _ _ _ _ _ _ _ _ nofun
    | exact fnMemoryDispatchWith_up h _ _ _

omit [FreshNames] in
theorem elabStorageCallWith_up (h : ProdUp C b sc pc pd) (f as R k) :
    Up b sc (elabStorageCallWith C pc f as R k) (elabStorageCallWith C pd f as R k) := by
  unfold elabStorageCallWith
  up_run
  exact h.elabCallRet _ _ _ _ _ _ _ _ nofun

omit [FreshNames] in
theorem elabCallReceiverWith_up (h : ProdUp C b sc pc pd) (f as k) :
    Up b sc (elabCallReceiverWith C pc f as k) (elabCallReceiverWith C pd f as k) := by
  unfold elabCallReceiverWith
  up_run
  exact h.elabCallRet _ _ _ _ _ _ _ _ nofun

-- The receiver matcher has no generated splitter; reduce its definition.
set_option smartUnfolding false in
theorem elabCallReceiverPushWith_up (h : ProdUp C b sc pc pd) (hh : ∀ e, Up b sc (H e) (K e))
    (f as a) : Up b sc (elabCallReceiverPushWith C pc H f as a)
      (elabCallReceiverPushWith C pd K f as a) := by
  unfold elabCallReceiverPushWith
  refine up_bind (up_refl _ _ _) fun caller _ =>
    up_bind (h.elabCallRet _ _ _ _ _ _ _ _ nofun) fun out ho => ?_
  clear ho
  rcases out with ⟨P, metadata, locals⟩
  rcases P with _ | ⟨⟨Γ, Δ, s⟩, _ | _⟩ <;> try exact up_refl _ _ _
  cases s <;> try exact up_refl _ _ _
  rename_i ret
  cases ret <;> dsimp only [elabCallReceiverWith.match_1] <;> try exact up_refl _ _ _
  case rets =>
    rename_i bs
    cases bs <;> exact up_refl _ _ _
  case storage =>
    rename_i R r body
    cases R <;> try exact up_refl _ _ _
    exact up_bind (hh a) fun _ _ => up_refl _ _ _

omit [FreshNames] in
theorem elabCtorWith_up (h : ProdUp C b sc pc pd) (as) :
    Up b sc (elabCtorWith C pc as) (elabCtorWith C pd as) := by
  unfold elabCtorWith
  refine up_read_bind ?_
  by_cases ht : sc.top = true
  · simp only [ht, ↓reduceIte]
    up_run
    exact h.elabCallRet _ _ _ _ _ _ _ _ fun _ => ht
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    exact up_throw_bind _ _ _

theorem trySelfBodyWith_up (h : ProdUp C b sc pc pd) (g) {Γ : NCtx} (as : List (ExtArg C Γ.ctx)) (ρ) :
    Up b sc (trySelfBodyWith C pc g as ρ) (trySelfBodyWith C pd g as ρ) := by
  unfold trySelfBodyWith
  up_run
  exact up_catch (agree_bind (h.self _ _ _ (by simp [*])) fun _ _ => agree_refl _ _)
    fun _ => up_refl _ _ _

omit [FreshNames] in
theorem receiveSelfBodyWith_up (h : ProdUp C b sc pc pd) {Γ : NCtx} (v) :
    Up b sc (receiveSelfBodyWith C pc (Γ := Γ) v) (receiveSelfBodyWith C pd (Γ := Γ) v) := by
  unfold receiveSelfBodyWith
  up_run
  refine up_catch (agree_bind (x := withReader _ _) (h.receive _ _ _ ?_ ?_)
    fun _ _ => agree_refl _ _) fun _ => up_refl _ _ _
  · exact Option.isSome_iff_exists.2 ⟨_, ‹_ = some _›⟩
  rw [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  dsimp only [Function.comp]
  split <;> rfl

theorem elabValueCallWith_up (h : ProdUp C b sc pc pd) (Γ ix n e a) :
    Up b sc (elabValueCallWith C pc Γ ix n e a) (elabValueCallWith C pd Γ ix n e a) := by
  unfold elabValueCallWith
  up_run
  all_goals first
    | exact receiveSelfBodyWith_up h _
    | exact h.elabStmtsP _
    | exact h.elabScope _ _

theorem elabTupleWith_up {rc rd : ElabRec C} (hr : RecUp C b sc rc rd) (h : ProdUp C b sc pc pd)
    (ts r d) : Up b sc (elabTupleWith C rc pc ts r d) (elabTupleWith C rd pd ts r d) := by
  unfold elabTupleWith fnTupleDispatchWith
  up_run
  all_goals first
    | exact h.elabStmtsP _
    | exact hr.hoistCallArgs _ _
    | exact h.elabCallRet _ _ _ _ _ _ _ _ nofun

end Solidity.ElabRefine
