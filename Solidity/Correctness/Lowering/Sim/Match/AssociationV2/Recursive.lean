import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Provenance
import Solidity.Correctness.Lowering.Sim.Match.AssociationV2
import Solidity.Goals.ElabTotal

/-! Recursive association composition for `Solidity.Goals.loweringBySimulation`.
The public equations below use exactly the existing kernel obligation. Trace
existence retains an optional event: it does not assert fresh-frame presence.
Existential Coverage and the universal recursive TotalV2 obligation are distinct.
-/
namespace Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive

open Solidity.ElabCallTrace

variable (hk : Solidity.Goals.elabKernelTotal) (C : Solidity.Contract) [FreshNames]
include hk

/-- Extract the public call equation without replacing the kernel obligation
by an assumed producer equation or dropping any call-header parameter. -/
theorem public_call_eq (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor fresh self : Bool) :
    elabCallRet C f args res w targets ctor fresh self =
      elabCallRetWith C (elabRec C ()) f args res w targets ctor fresh self := by
  have hn := (hk.1 C).2.1
  rcases hn with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, h⟩
  exact h f args res w targets ctor fresh self

/-- Public erasure is an equality of complete computations, including errors
and both mutable state layers. It does not choose or invent an event. -/
theorem public_trace_erase (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor fresh self : Bool) :
    Prod.fst <$> elabCallRetWithTraceV2 C (elabRec C ())
        f args res w targets ctor fresh self =
      elabCallRet C f args res w targets ctor fresh self := by
  rw [elabCallRetWithTraceV2_erase, public_call_eq hk]

/-- The public successful computation and its traced counterpart have exactly
the same result, local context, fresh counter and memo. -/
theorem public_success_iff_trace (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor fresh self : Bool)
    (sc : ElabScope) (st finalSt : ECtx × Nat) (memo finalMemo : CallMemo)
    (out : CallResult C) :
    elabCallRet C f args res w targets ctor fresh self sc st memo =
        .ok ((out, finalSt), finalMemo) ↔
      ∃ event, elabCallRetWithTraceV2 C (elabRec C ())
        f args res w targets ctor fresh self sc st memo =
          .ok (((out, event), finalSt), finalMemo) := by
  rw [public_call_eq hk]
  exact elabCallRetWith_eq_ok_iff_traceV2 C (elabRec C ())
    f args res w targets ctor fresh self sc st finalSt memo finalMemo out

end Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive
