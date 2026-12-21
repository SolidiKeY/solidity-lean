import Solidity.Backend.AbiWorld.PublicCompilerTotal
import Solidity.Storage.Representation.Transport
import Solidity.Backend.Passes.Bytes.Stage
import Solidity.Yul.World.LoadV2Port
import Solidity.Backend.Passes.ClosedValues
import Solidity.Evm.MachineV3
import Solidity.Backend.MemoryOps.PhysicalByteJournal

/-!
# Original compiler inputs do not bound a dense all-local byte layout

The accepted empty program has inhabited original inputs at arbitrary finite
uint contexts, even from the fresh fragment. Thus a footprint covering every
local at byte offset 32*cell cannot follow from that input alone. This does not
exclude a program-sensitive footprint or another representation or producer.
-/
namespace Solidity.Examples.Backend.BytesFullMachine.DenseLocals
open Evm
open Backend.AbiWorld.PublicCompilerTotal
open Backend.Passes.Bytes.FullMachine.V2
open Backend.MemoryOps.Physical (WordFrame)

/-- The empty Solidity block is accepted in every finite uint context. -/
theorem accepted (C : Contract) (n : Nat) :
    ProgOk (C := C) (Γ := List.replicate n (.val .uint)) [] .nil := .nil

/-- Existing simulation constructors inhabit every such initial context. -/
theorem simulation (C : Contract) (n : Nat) :
    ∃ (source : Solidity.State C (List.replicate n (.val .uint))) (machine : Machine),
      Sim C 1 0 (Frag.init _) source machine := by
  induction n with
  | zero =>
    exact ⟨_, _, Sim.init C 0 W_pos (fun _ => 0) ⟨0, W_pos⟩ rfl⟩
  | succ n ih =>
    obtain ⟨source, machine, sim⟩ := ih
    exact ⟨source.push (PrimTy.dflt .uint), _, sim.pushVal (ReprV.dflt_zero .uint)⟩

/-- The public compiler succeeds and its unchanged Input is inhabited. -/
theorem input (C : Contract) (n : Nat) :
    ∃ (r : Compiler.Compilation 0 (Frag.init (List.replicate n (.val .uint)))
        (Solidity.Prog.nil (C := C)))
      (source : Solidity.State C (List.replicate n (.val .uint))) (machine : Machine),
      Compiler.compile 0 (Frag.init _) .nil = some r ∧
      r.Input 1 0 (fun _ => ⟨0, W_pos⟩) source machine := by
  obtain ⟨source, machine, sim⟩ := simulation C n
  refine ⟨.core (Frag.init _) rfl, source, machine, rfl, sim, ?_⟩
  change 1 ≤ Lmax
  decide

/-- Dense representation of every local fails at an inhabited original Input.
The empty program need not access these cells; no general producer is refuted. -/
theorem input_not_dense (C : Contract) :
    ∃ (r : Compiler.Compilation 0 (Frag.init (List.replicate (W + 1) (.val .uint)))
        (Solidity.Prog.nil (C := C)))
      (source : Solidity.State C (List.replicate (W + 1) (.val .uint)))
      (machine : Machine),
      ProgOk [] (Solidity.Prog.nil (C := C) (Γ := List.replicate (W + 1) (.val .uint))) ∧
      Compiler.compile 0 (Frag.init _) .nil = some r ∧
      r.Input 1 0 (fun _ => ⟨0, W_pos⟩) source machine ∧
      ∀ bytes : Backend.Environment.Memory,
        ¬ WordFrame { machine with mem := LocalCoordinates.view 0 machine.mem }
          bytes (fun cell => cell < W + 1) := by
  obtain ⟨r, source, machine, compiled, original⟩ := input C (W + 1)
  refine ⟨r, source, machine, accepted C (W + 1), compiled, original, ?_⟩
  intro bytes frame
  have impossible := frame.fits W (Nat.lt_succ_self W)
  change 32 * W + 32 ≤ W at impossible
  omega

#print axioms accepted
#print axioms simulation
#print axioms input
#print axioms input_not_dense

end Solidity.Examples.Backend.BytesFullMachine.DenseLocals
