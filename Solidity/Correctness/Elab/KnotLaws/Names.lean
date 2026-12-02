import Solidity.Syntax.Elab.KnotV2

/-! Naming equations for the measured knot. Only the recursive call-return
arm needs stability; the record projections are definitional for every measure.
No sibling knot-law module is used. -/
namespace Solidity

open Semantics

variable [FreshNames] {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]
  (μ : ElabV2.Call → ElabScope → α) (C : Contract)

/-- The measured counterpart of the public statement helper, with the same
callback-record projection as `elabStmt1`. -/
def elabStmt1V2 : RawStmt → ElabM (SProg C) :=
  (elabRecWithCallbacks C (hoistV2 μ C) (elabStmtPV2 μ C)
    (@elabCallRetV2 _ _ _ _ μ C)).elabStmt1

/-- All naming projections, in `Goals.ElabKernelNames` order. The right sides
are the measured helpers or the unchanged defining arms over measured callbacks.
In particular the dependent self-body field retains its receiver context. -/
def ElabKernelNameProjectionsV2 : Prop :=
  let rc := elabRecV2 μ C ()
  let h := hoistV2 μ C
  let s := elabStmtPV2 μ C
  let pr := panicProducerWithCallbacks C s (@elabCallRetV2 _ _ _ _ μ C)
  rc.hoist = h ∧
  rc.hoistBinop = hoistBinopWith C h ∧
  rc.hoistTop = hoistTopWith C h ∧
  rc.hoistAssign = hoistAssignWith C h ∧
  rc.hoistArgs = hoistArgsWith C h ∧
  rc.abiMemBytes = abiMemBytesWith C s ∧
  rc.abiDecodeBytes = abiDecodeBytesWith C s ∧
  rc.abiEncode = abiEncodeWith C rc ∧
  rc.hoistCallArgs = hoistCallArgsWith C h s ∧
  rc.fnDispatch = fnDispatchWith C pr ∧
  rc.fnMemoryDispatch = fnMemoryDispatchWith C pr ∧
  rc.callValue = callValueWith C (elabBranchWith C s) pr ∧
  rc.elabCall = elabCallWith C pr ∧
  rc.elabMemCall = elabMemCallWith C pr ∧
  rc.elabStorageCall = elabStorageCallWith C pr ∧
  rc.elabCallReceiver = elabCallReceiverWith C pr ∧
  rc.elabCallReceiverPush = elabCallReceiverPushWith C pr h ∧
  (∀ g Γ args ρ, rc.trySelfBody g (Γ := Γ) args ρ =
    trySelfBodyWith C pr g (Γ := Γ) args ρ) ∧
  rc.elabValueCall = elabValueCallWith C pr ∧
  rc.elabCtor = elabCtorWith C pr ∧
  rc.hoistStmt = hoistStmtWith C rc ∧
  rc.elabStmtP = s ∧
  rc.elabStmt1 = elabStmt1V2 μ C ∧
  rc.loopExpr = loopExprWith C h ∧
  rc.loopQ = loopQWith C (loopExprWith C h) ∧
  rc.elabStmtsP = elabStmtsPV2 μ C ∧
  rc.elabBranch = elabBranchWith C s ∧
  rc.elabScope = elabScopeWith C (elabBranchWith C s) ∧
  rc.elabTuple = elabTupleWith C rc pr

-- Keep producer bodies folded, as in the public naming equations.
attribute [local irreducible] fnDispatchWith fnMemoryDispatchWith

/-- Projection equations require only the existing measure and naming instances. -/
theorem elabRecV2_names : ElabKernelNameProjectionsV2 μ C := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, by intros; rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The recursive naming clause follows directly from the call-return projection
of the measured fixed-point theorem. Every call-return argument is preserved. -/
theorem elabCallRetV2_eq
    (h : ElabV2.Stable μ (knotF C) (knotWith μ C))
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool) :
    elabCallRetV2 μ C f args res resW targets ctor resNew selfFrame =
      elabCallRetWith C (elabRecV2 μ C ())
        f args res resW targets ctor resNew selfFrame := by
  exact congrFun (ElabV2.fix_fixed h)
    (.callRet f args res resW targets ctor resNew selfFrame)

/-- The measured analogue of the complete names law, with precisely the original
stability premise on its recursive arm. -/
def ElabKernelNamesV2 : Prop :=
  let rc := elabRecV2 μ C ()
  let h := hoistV2 μ C
  let s := elabStmtPV2 μ C
  let pr := panicProducerWithCallbacks C s (@elabCallRetV2 _ _ _ _ μ C)
  rc.hoist = h ∧
  rc.hoistBinop = hoistBinopWith C h ∧
  rc.hoistTop = hoistTopWith C h ∧
  rc.hoistAssign = hoistAssignWith C h ∧
  rc.hoistArgs = hoistArgsWith C h ∧
  rc.abiMemBytes = abiMemBytesWith C s ∧
  rc.abiDecodeBytes = abiDecodeBytesWith C s ∧
  rc.abiEncode = abiEncodeWith C rc ∧
  rc.hoistCallArgs = hoistCallArgsWith C h s ∧
  rc.fnDispatch = fnDispatchWith C pr ∧
  rc.fnMemoryDispatch = fnMemoryDispatchWith C pr ∧
  rc.callValue = callValueWith C (elabBranchWith C s) pr ∧
  rc.elabCall = elabCallWith C pr ∧
  rc.elabMemCall = elabMemCallWith C pr ∧
  rc.elabStorageCall = elabStorageCallWith C pr ∧
  rc.elabCallReceiver = elabCallReceiverWith C pr ∧
  rc.elabCallReceiverPush = elabCallReceiverPushWith C pr h ∧
  (∀ g Γ args ρ, rc.trySelfBody g (Γ := Γ) args ρ =
    trySelfBodyWith C pr g (Γ := Γ) args ρ) ∧
  rc.elabValueCall = elabValueCallWith C pr ∧
  rc.elabCtor = elabCtorWith C pr ∧
  rc.hoistStmt = hoistStmtWith C rc ∧
  rc.elabStmtP = s ∧
  rc.elabStmt1 = elabStmt1V2 μ C ∧
  rc.loopExpr = loopExprWith C h ∧
  rc.loopQ = loopQWith C (loopExprWith C h) ∧
  rc.elabStmtsP = elabStmtsPV2 μ C ∧
  rc.elabBranch = elabBranchWith C s ∧
  rc.elabScope = elabScopeWith C (elabBranchWith C s) ∧
  rc.elabTuple = elabTupleWith C rc pr ∧
  (∀ f args res resW targets ctor resNew selfFrame,
    elabCallRetV2 μ C f args res resW targets ctor resNew selfFrame =
      elabCallRetWith C (elabRecV2 μ C ())
        f args res resW targets ctor resNew selfFrame)

/-- Combine the unconditional projections and the stable recursive naming arm. -/
theorem elabKernelNamesV2
    (h : ElabV2.Stable μ (knotF C) (knotWith μ C)) :
    ElabKernelNamesV2 μ C := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, by intros; rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, elabCallRetV2_eq μ C h⟩

end Solidity
