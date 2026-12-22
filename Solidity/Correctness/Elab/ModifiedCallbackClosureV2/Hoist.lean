import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Refine
import Solidity.Syntax.Elab.Stmt

/-!
# The expression arm refines with its callbacks

`RecUp b sc rc rd`: every field of `rc` refines the field of `rd` at the scope
`sc`, blocks also in the two scopes of `unchecked` and `checked`.  No premise
describes an arm's result, a rank or a reached site.
-/

namespace Solidity.ElabRefine

open Solidity Semantics ElabAgree

variable (C : Contract)

/-- Fieldwise refinement of two callback records at one scope. -/
structure RecUp (b : String) (sc : ElabScope) (rc rd : ElabRec C) : Prop where
  hoist : ∀ e, Up b sc (rc.hoist e) (rd.hoist e)
  hoistBinop : ∀ op x y, Up b sc (rc.hoistBinop op x y) (rd.hoistBinop op x y)
  hoistTop : ∀ e, Up b sc (rc.hoistTop e) (rd.hoistTop e)
  hoistAssign : ∀ l r, Up b sc (rc.hoistAssign l r) (rd.hoistAssign l r)
  hoistArgs : ∀ as, Up b sc (rc.hoistArgs as) (rd.hoistArgs as)
  abiMemBytes : ∀ a, Up b sc (rc.abiMemBytes a) (rd.abiMemBytes a)
  abiDecodeBytes : ∀ T d h n, Up b sc (rc.abiDecodeBytes T d h n) (rd.abiDecodeBytes T d h n)
  abiEncode : ∀ std strs as ms sel,
    Up b sc (rc.abiEncode std strs as ms sel) (rd.abiEncode std strs as ms sel)
  hoistCallArgs : ∀ f as, Up b sc (rc.hoistCallArgs f as) (rd.hoistCallArgs f as)
  fnDispatch : ∀ h ty as res w n, Up b sc (rc.fnDispatch h ty as res w n) (rd.fnDispatch h ty as res w n)
  fnMemoryDispatch : ∀ h ty as, Up b sc (rc.fnMemoryDispatch h ty as) (rd.fnMemoryDispatch h ty as)
  callValue : ∀ h as res w n, Up b sc (rc.callValue h as res w n) (rd.callValue h as res w n)
  elabCall : ∀ f as res w n, Up b sc (rc.elabCall f as res w n) (rd.elabCall f as res w n)
  elabMemCall : ∀ f as R k, Up b sc (rc.elabMemCall f as R k) (rd.elabMemCall f as R k)
  elabStorageCall : ∀ f as R k, Up b sc (rc.elabStorageCall f as R k) (rd.elabStorageCall f as R k)
  elabCallReceiver : ∀ f as k, Up b sc (rc.elabCallReceiver f as k) (rd.elabCallReceiver f as k)
  elabCallReceiverPush : ∀ f as a,
    Up b sc (rc.elabCallReceiverPush f as a) (rd.elabCallReceiverPush f as a)
  trySelfBody : ∀ g (Γ : NCtx) as ρ,
    Up b sc (rc.trySelfBody g (Γ := Γ) as ρ) (rd.trySelfBody g (Γ := Γ) as ρ)
  elabValueCall : ∀ Γ ix n e a, Up b sc (rc.elabValueCall Γ ix n e a) (rd.elabValueCall Γ ix n e a)
  elabCtor : ∀ as, Up b sc (rc.elabCtor as) (rd.elabCtor as)
  hoistStmt : ∀ s, Up b sc (rc.hoistStmt s) (rd.hoistStmt s)
  elabStmtP : ∀ s, Up b sc (rc.elabStmtP s) (rd.elabStmtP s)
  elabStmt1 : ∀ s, Up b sc (rc.elabStmt1 s) (rd.elabStmt1 s)
  loopExpr : ∀ Γ p e w, Up b sc (rc.loopExpr Γ p e w) (rd.loopExpr Γ p e w)
  loopQ : ∀ Γ q, Up b sc (rc.loopQ Γ q) (rd.loopQ Γ q)
  elabStmtsP : ∀ ss, Up b sc (rc.elabStmtsP ss) (rd.elabStmtsP ss)
  elabBranch : ∀ ss, Up b sc (rc.elabBranch ss) (rd.elabBranch ss)
  uncheckedBranch : ∀ ss, Up b { sc with unchecked := true } (rc.elabBranch ss) (rd.elabBranch ss)
  checkedBranch : ∀ o ss, Up b { sc with overflow := some o } (rc.elabBranch ss) (rd.elabBranch ss)
  elabScope : ∀ Γ ss, Up b sc (rc.elabScope Γ ss) (rd.elabScope Γ ss)
  elabTuple : ∀ ts r d, Up b sc (rc.elabTuple ts r d) (rd.elabTuple ts r d)

variable [FreshNames] {C} {b : String} {sc : ElabScope}

/-- Expose a matched arm to the engine: elaborator metadata is dropped first. -/
local macro "up_arm" : tactic => `(tactic| run_tac do
  let g ← Lean.Elab.Tactic.getMainGoal
  let g ← g.replaceTargetDefEq (← g.getType).consumeMData
  Lean.Elab.Tactic.replaceMainGoal (← Engine.run [] (← IO.mkRef 0) g))

omit [FreshNames] in
theorem elabStmtsPWith_up {S T : RawStmt → ElabM (SProg C)} (h : ∀ s, Up b sc (S s) (T s))
    (ss : List RawStmt) : Up b sc (elabStmtsPWith C S ss) (elabStmtsPWith C T ss) := by
  induction ss with
  | nil => exact up_refl _ _ _
  | cons s ss ih =>
    simp only [elabStmtsPWith]
    exact up_bind (h s) fun P _ => up_bind ih fun Q _ => up_refl _ _ _

theorem hoistArgsWith_up {H K : RawExpr → ElabM (SProg C × RawExpr)}
    (h : ∀ e, Up b sc (H e) (K e)) (xs : List RawExpr) :
    Up b sc (hoistArgsWith C H xs) (hoistArgsWith C K xs) := by
  induction xs with
  | nil => exact up_refl _ _ _
  | cons a as ih =>
    simp only [hoistArgsWith]
    up_run
    all_goals first | exact h _ | exact ih

theorem hoistBinopWith_up {H K : RawExpr → ElabM (SProg C × RawExpr)}
    (h : ∀ e, Up b sc (H e) (K e)) (op : BinOp) (x y : RawExpr) :
    Up b sc (hoistBinopWith C H op x y) (hoistBinopWith C K op x y) := by
  unfold hoistBinopWith hoistPairWith
  up_run
  all_goals exact h _

theorem eagerArgsWith_up {H K : RawExpr → ElabM (SProg C × RawExpr)}
    (h : ∀ e, Up b sc (H e) (K e)) (args : List RawExpr) (discard : Bool)
    (expected : List (Option PrimTy)) :
    Up b sc (eagerArgsWith C H args discard expected)
      (eagerArgsWith C K args discard expected) := by
  unfold eagerArgsWith
  up_run

omit [FreshNames] in
theorem hoistERC7201With_up (H K : RawExpr → ElabM (SProg C × RawExpr)) (args : List RawExpr)
    (h : ∀ e, Up b sc (H e) (K e)) :
    Up b sc (hoistERC7201With C H args) (hoistERC7201With C K args) := by
  unfold hoistERC7201With
  up_run
  all_goals exact h _

theorem hoistHashWith_up (H K : RawExpr → ElabM (SProg C × RawExpr))
    (B D : RawExpr → ElabM (SProg C × String)) (S T : List RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr) (hh : ∀ e, Up b sc (H e) (K e))
    (hb : ∀ e, Up b sc (B e) (D e)) (hs : ∀ ss, Up b sc (S ss) (T ss)) :
    Up b sc (hoistHashWith C H B S f args) (hoistHashWith C K D T f args) := by
  unfold hoistHashWith
  up_run
  all_goals first | exact hh _ | exact hb _ | exact hs _

theorem abiDecodeWith_up (H K : RawExpr → ElabM (SProg C × RawExpr))
    (B D : RawExpr → ElabM (SProg C × String)) (S T : List RawStmt → ElabM (SProg C))
    (U V : String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (f : String) (args : List RawExpr) (hh : ∀ e, Up b sc (H e) (K e))
    (hb : ∀ e, Up b sc (B e) (D e)) (hs : ∀ ss, Up b sc (S ss) (T ss))
    (hd : ∀ ty d i n, Up b sc (U ty d i n) (V ty d i n)) :
    Up b sc (abiDecodeWith C H B S U f args) (abiDecodeWith C K D T V f args) := by
  unfold abiDecodeWith
  up_run 0 1 2
  all_goals first | exact hh _ | exact hb _ | exact hs _ | exact hd _ _ _ _

theorem abiEncodeWith_up {rc rd : ElabRec C} (h : RecUp C b sc rc rd) (std strs : Bool)
    (args : List RawExpr) (marks : List (Option AbiKind)) (sel : Option RawExpr) :
    Up b sc (abiEncodeWith C rc std strs args marks sel)
      (abiEncodeWith C rd std strs args marks sel) := by
  unfold abiEncodeWith abiEncodeNested?
  up_run
  all_goals first | exact h.abiMemBytes _ | exact h.elabStmtsP _

attribute [local irreducible] hoistERC7201With hoistHashWith abiDecodeWith

/-- **The expression arm** refines with its callbacks. -/
theorem hoistWith_up {rc rd : ElabRec C} (h : RecUp C b sc rc rd) (e : RawExpr) :
    Up b sc (hoistWith C rc e) (hoistWith C rd e) := by
  unfold hoistWith
  extract_lets
  refine up_bind (up_refl _ _ _) fun e' _ => ?_
  split
  all_goals up_arm
  all_goals first
    | up_field h
    | exact hoistERC7201With_up _ _ _ h.hoist
    | exact hoistHashWith_up _ _ _ _ _ _ _ _ h.hoist h.abiMemBytes h.elabStmtsP
    | exact abiDecodeWith_up _ _ _ _ _ _ _ _ _ _ h.hoist h.abiMemBytes h.elabStmtsP h.abiDecodeBytes
    | exact eagerArgsWith_up h.hoist _ _ _

end Solidity.ElabRefine
