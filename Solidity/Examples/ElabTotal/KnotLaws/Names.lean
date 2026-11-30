import Solidity.Correctness.Elab.KnotLaws.Names

/-! Checks for measured naming projections, dependent receivers, and the stable
call-return clause with every argument. -/

namespace Solidity.Examples.ElabTotal.KnotLaws.Names

open Semantics

variable [FreshNames] {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]
  (μ : ElabV2.Call → ElabScope → α) (C : Contract)

-- All fields are covered with no stability assumption.
example : ElabKernelNameProjectionsV2 μ C := elabRecV2_names μ C

-- The dependent receiver is arbitrary, including its intrinsic context.
example (g : String) (Γ : NCtx) (args : List (ExtArg C Γ.ctx)) (ρ : Ctx) :
    (elabRecV2 μ C ()).trySelfBody g (Γ := Γ) args ρ =
      trySelfBodyWith C
        (panicProducerWithCallbacks C (elabStmtPV2 μ C) (@elabCallRetV2 _ _ _ _ μ C))
        g (Γ := Γ) args ρ := rfl

-- The receiver operation remains dependent in both its context and element type.
example (f : String) (args : List RawExpr)
    (op : (Γ : NCtx) → (E : Ty) → ElabM (ReceiverOp C Γ.ctx E)) :
    (elabRecV2 μ C ()).elabCallReceiver f args op =
      elabCallReceiverWith C
        (panicProducerWithCallbacks C (elabStmtPV2 μ C) (@elabCallRetV2 _ _ _ _ μ C))
        f args op := rfl

-- Statement naming is a definitional projection, as for the public helper.
example : (elabRecV2 μ C ()).elabStmt1 = elabStmt1V2 μ C := rfl

-- No optional argument is defaulted or specialized in the recursive clause.
example (h : ElabV2.Stable μ (knotF C) (knotWith μ C))
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat) (targets ctor resNew selfFrame : Bool) :
    elabCallRetV2 μ C f args res resW targets ctor resNew selfFrame =
      elabCallRetWith C (elabRecV2 μ C ())
        f args res resW targets ctor resNew selfFrame :=
  elabCallRetV2_eq μ C h f args res resW targets ctor resNew selfFrame

example (h : ElabV2.Stable μ (knotF C) (knotWith μ C)) :
    ElabKernelNamesV2 μ C := elabKernelNamesV2 μ C h

#print axioms elabRecV2_names
#print axioms elabCallRetV2_eq
#print axioms elabKernelNamesV2

end Solidity.Examples.ElabTotal.KnotLaws.Names
