import Solidity.Syntax.Elab.KnotV2
import Solidity.Goals.ElabTotal

/-! Measured induction at a refusing measure and at the candidate call rank. -/
namespace Solidity.Examples.ElabTotal.KnotLaws.Induction

open Semantics Goals Correctness.Elab.KnotLaws

variable [FreshNames] (C : Contract)

/-- Even a measure cutting every recursive entry retains all five conclusions. -/
example : ElabKernelInduction C (elabRecV2 (fun _ _ => (0 : Nat)) C ()) :=
  elabRecV2_induction (fun _ _ => (0 : Nat)) C

/-- The candidate rank needs no stability premise for successful-run induction. -/
example : ElabKernelInduction C (elabRecV2 (ElabV2.rank C) C ()) :=
  elabRecV2_induction (ElabV2.rank C) C

/-- At the zero measure, every recursive callback is refused. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (i : ElabV2.Call) (sc : ElabScope) :
    (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k i).run sc =
      (throw "" : ElabM (ElabV2.Call.Res C i)).run sc := by
  rfl

/-- The empty block succeeds despite recursive cuts, preserving state and memo. -/
example (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    ElabRan ((elabRecV2 (fun _ _ => (0 : Nat)) C ()).elabStmtsP []) sc st [] st := by
  exact ⟨m, m, rfl⟩

/-- Structural literal hoisting succeeds even when recursive entries are cut. -/
example (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    ElabRan ((elabRecV2 (fun _ _ => (0 : Nat)) C ()).hoist (.num 7))
      sc st ([], .num 7) st := by
  exact ⟨m, m, rfl⟩

end Solidity.Examples.ElabTotal.KnotLaws.Induction
