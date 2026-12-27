import Solidity.Syntax.Elab.Production.Arms
import Solidity.Syntax.Elab.MeasureV2

/-! The three recursive entries, closed with a computable measure cut.
No stability or agreement with the partial knot is asserted. -/
namespace Solidity

open Semantics

variable [FreshNames] {C : Contract}

variable (C)

/-- The original three bodies, with their recursive entries supplied by `k`. -/
def knotF (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C) :=
  let h := fun e => k (.hoist e)
  let s := fun t => k (.stmt t)
  let r := fun f args res w targets ctor resNew selfFrame =>
    k (.callRet f args res w targets ctor resNew selfFrame)
  fun i => match i with
  | .hoist e =>
    hoistWith C (elabRecWithProducers C
      (elabRecWithCallbacks C (hoistWithCallbacks C h s r) s r)
      (panicProducerWithCallbacks C s r)) e
  | .stmt t =>
    elabStmtPClosedWith C (elabRecWithProducers C
      (elabRecWithCallbacks C (hoistWithCallbacks C h s r) s r)
      (panicProducerWithCallbacks C s r)) t
  | .callRet f args res w targets ctor resNew selfFrame =>
    elabCallRetWith C (elabRecWithProducers C
      (elabRecWithCallbacks C (hoistWithCallbacks C h s r) s r)
      (panicProducerWithCallbacks C s r)) f args res w targets ctor resNew selfFrame

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The knot of the unchanged bodies, cut by `μ`. -/
def knotWith (μ : ElabV2.Call → ElabScope → α) (C : Contract) := ElabV2.fix μ (knotF C)

/-- Call expansion entry of the measured knot. -/
def hoistCallCoreV2 (μ : ElabV2.Call → ElabScope → α) (C : Contract) (e : RawExpr) : ElabM (SProg C × RawExpr) :=
  knotWith μ C (.hoist e)

/-- Statement entry of the measured knot. -/
def elabStmtPV2 (μ : ElabV2.Call → ElabScope → α) (C : Contract) (s : RawStmt) : ElabM (SProg C) :=
  knotWith μ C (.stmt s)

/-- Call return entry of the measured knot. -/
def elabCallRetV2 (μ : ElabV2.Call → ElabScope → α) (C : Contract) (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (resW : Nat := 256) (targets : Bool := false) (ctor : Bool := false)
    (resNew : Bool := false) (selfFrame : Bool := false) :
    ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)) :=
  knotWith μ C (.callRet f args res resW targets ctor resNew selfFrame)

/-- Structural hoisting around the measured entries. -/
def hoistV2 (μ : ElabV2.Call → ElabScope → α) (C : Contract) (e : RawExpr) : ElabM (SProg C × RawExpr) :=
  hoistWithCallbacks C (hoistCallCoreV2 μ C) (elabStmtPV2 μ C) (@elabCallRetV2 _ _ _ _ μ C) e

/-- The public record built from the measured callbacks and panic producers. -/
def elabRecV2 (μ : ElabV2.Call → ElabScope → α) (C : Contract) (_ : Unit) : ElabRec C :=
  elabRecWithProducers C
    (elabRecWithCallbacks C (hoistV2 μ C) (elabStmtPV2 μ C) (@elabCallRetV2 _ _ _ _ μ C))
    (panicProducerWithCallbacks C (elabStmtPV2 μ C) (@elabCallRetV2 _ _ _ _ μ C))

/-- Blocks over the measured statement entry. -/
def elabStmtsPV2 (μ : ElabV2.Call → ElabScope → α) (C : Contract) : List RawStmt → ElabM (SProg C) :=
  elabStmtsPWith C (elabStmtPV2 μ C)

end Solidity
