import Solidity.Correctness.Lowering.Sim.Match.AssociationV2
import Solidity.Syntax.Elab.CallFrameTrace

/-! Association contract checks, the trivial frozen-association embedding,
and controls for the standalone recursive frame runner.
These supply no full compatibility, initial-matching, coverage or provenance
proof for the proposed association contract. -/
namespace Solidity.Examples.Lowering.Sim.AssociationV2

/-- The proposed compatibility, initial matching and coverage obligations form
one well-typed proposition, not a claimed theorem. -/
example : Prop := Solidity.Correctness.Lowering.Sim.AssociationV2.Contract

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

/-- The existing association enters only the preserved branch of the new one. -/
example (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ)
    (h : Solidity.Correctness.Lowering.Sim.Assoc b u m) :
    Solidity.Correctness.Lowering.Sim.AssociationV2.AssocV2 b u m :=
  Solidity.Correctness.Lowering.Sim.AssociationV2.of_assoc h

open Solidity.ElabCallTrace

/-- Callback failures are preserved before placement. -/
example [FreshNames] {C : Contract} {F : Ctx}
    (input : RecursiveFrameInput C F) (err : String) :
    runRecursiveFrame (fun _ => throw err) input = .error err := rfl

/-- The detailed runner keeps both actual final mutable states. -/
example [FreshNames] {C : Contract} {F : Ctx}
    (input : RecursiveFrameInput C F) (after : ECtx × Nat) (memo : CallMemo) :
    (runRecursiveFrame
      (fun _ => do set after; modifyThe CallMemo (fun _ => memo); pure []) input).map
        (fun output => (output.afterLocals, output.afterMemo)) = .ok (after, memo) := rfl

/-- Erasure retains the produced block and counter while dropping the memo.
This is a frame-runner control, not an actual recursive-caller witness. -/
example [FreshNames] {C : Contract} {F : Ctx}
    (input : RecursiveFrameInput C F) (after : ECtx × Nat) (memo : CallMemo) :
    (runRecursiveFrame
      (fun _ => do set after; modifyThe CallMemo (fun _ => memo); pure []) input).map
        RecursiveFrameOutput.erase = .ok (.cons (.block .nil) .nil, after.2) := by
  rw [runRecursiveFrame_erase]
  rfl

end Solidity.Examples.Lowering.Sim.AssociationV2
