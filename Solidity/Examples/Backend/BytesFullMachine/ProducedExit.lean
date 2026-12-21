import Solidity.Storage.Representation.Transport
import Solidity.Backend.Passes.Bytes.Stage
import Solidity.Yul.World.LoadV2Port
import Solidity.Backend.Passes.ClosedValues
import Solidity.Evm.MachineV3
import Solidity.Backend.MemoryOps.PhysicalByteJournal
import Solidity.Backend.Scalar.Shifts
import Solidity.Backend.Failure.Observe

/-! Controls for the produced program's exit views, from `entry_of_input` of the
compiled source `require(c)`. Master's scalar selection rejects that compilation
(`compiled`), so the literal check is the static body `literalCheck`, not
`produce`: `require(false)` reverts as its source prescribes, `require(true)`
FAULTS although its source succeeds, and `produce` fails closed to `refused`. -/
namespace Solidity.Examples.Backend.BytesFullMachine.ProducedExit
open Solidity.Backend
open Backend.Passes.Bytes.FullMachine
open Backend.Passes.Bytes.FullMachine.V2
open Backend.Passes.Bytes.FullMachine.V2.ProducerEntry

/-- `require(condition)` on a Boolean literal, in the empty context. -/
def source (C : Contract) (condition : Bool) : Solidity.Prog C [] [] :=
  CheckFragment.source false (.simple (.bool condition))

/-- The static body selecting the literal check of that source. -/
def literalCheck (condition : Bool) : Body := fun _ _ _ _ _ _ _ =>
  (SymbolicCheck.artifact condition false []).code

/-- The compiler accepts the source, with an inhabited original Input; the
scalar selection rejects its code. -/
theorem compiled (C : Contract) (condition : Bool) :
    ∃ (r : Evm.Compiler.Compilation 0 (Evm.Frag.init []) (source C condition))
      (σ : Solidity.State C []) (m : Evm.Machine),
      Evm.Compiler.compile 0 (Evm.Frag.init []) (source C condition) = some r ∧
      r.Input 1 0 (fun _ => ⟨0, Evm.W_pos⟩) σ m ∧ Selection.compileScalar r.code = none := by
  refine ⟨.core (Evm.Frag.init []) (by cases condition <;> rfl), _, _, ?_,
    ⟨Evm.Sim.init C 0 Evm.W_pos (fun _ => 0) ⟨0, Evm.W_pos⟩ rfl, ?_⟩, ?_⟩
  · cases condition <;> rfl
  · cases condition <;> exact (by decide : 1 ≤ Evm.Lmax)
  · cases condition <;> rfl

/-- Failing condition: every exit view of the produced bytes is the
source-prescribed one, the empty revert restoring the entry. -/
theorem require_false (C : Contract) (raw : V2.State) (tail : Scalar.Stack)
    (capacity : tail.length + 6 ≤ 1024) :
    ∃ (r : Evm.Compiler.Compilation 0 (Evm.Frag.init []) (source C false))
      (σ : Solidity.State C []) (m : Evm.Machine) (s : V2.State),
      Evm.Compiler.compile 0 (Evm.Frag.init []) (source C false) = some r ∧
      Entry r 1 0 tail.length (fun _ => ⟨0, Evm.W_pos⟩) σ m s ∧
      (∀ (encodeReturn : Solidity.Out C σ.H [] → List UInt8)
        (commit : Solidity.Out C σ.H [] → V2.State) (view : ExitView),
        ObservesExit (producedBytes (producer (literalCheck false)) 0 1 0 tail.length _ _ r)
          s view ↔ sourceExit encodeReturn commit s ((source C false).run σ) = some view) ∧
      ObservesExit (producedBytes (producer (literalCheck false)) 0 1 0 tail.length _ _ r) s
        (.reverted [] s) := by
  obtain ⟨r, σ, m, found, input, _⟩ := compiled C false
  have entry := entry_of_input r input raw tail
  have agrees := fun encodeReturn commit view => ProducedExit.symbolic_false (literalCheck false)
    tail.length r entry capacity false [] rfl encodeReturn commit view
  refine ⟨r, σ, m, _, found, entry, agrees, (agrees (fun _ => []) (fun _ => raw) _).mpr ?_⟩
  rw [CheckFragment.source_false false _ σ rfl]
  rfl

/-- Passing condition: the source succeeds, yet every exit view of the produced
bytes is the fault at the entry, so no agreement holds for the relocated check. -/
theorem require_true (C : Contract) (raw : V2.State) (tail : Scalar.Stack)
    (capacity : tail.length + 6 ≤ 1024) :
    ∃ (r : Evm.Compiler.Compilation 0 (Evm.Frag.init []) (source C true))
      (σ : Solidity.State C []) (m : Evm.Machine) (s : V2.State),
      Evm.Compiler.compile 0 (Evm.Frag.init []) (source C true) = some r ∧
      Entry r 1 0 tail.length (fun _ => ⟨0, Evm.W_pos⟩) σ m s ∧
      (source C true).run σ = .ok ⟨σ, List.prefix_refl _⟩ ∧
      (∀ view, ObservesExit (producedBytes (producer (literalCheck true)) 0 1 0 tail.length
        _ _ r) s view ↔ view = .fault s) ∧
      ∀ (encodeReturn : Solidity.Out C σ.H [] → List UInt8)
        (commit : Solidity.Out C σ.H [] → V2.State),
        sourceExit encodeReturn commit s ((source C true).run σ) ≠ some (.fault s) := by
  obtain ⟨r, σ, m, found, input, _⟩ := compiled C true
  have ran : (source C true).run σ = .ok ⟨σ, List.prefix_refl _⟩ :=
    CheckFragment.source_true false (.simple (.bool true)) σ rfl
  refine ⟨r, σ, m, _, found, entry_of_input r input raw tail, ran, fun view =>
    ProducedExit.symbolic_true_faults (literalCheck true) tail.length r
      (entry_of_input r input raw tail) capacity false rfl view, fun _ _ => ?_⟩
  rw [ran]
  exact fun same => nomatch same

/-- Fail closed: `produce` gives this compilation the `INVALID` body; the only
exit view is `refused` (not a fault: `INVALID` is unsupported). -/
theorem produce_closed (C : Contract) (condition : Bool) (raw : V2.State)
    (tail : Scalar.Stack) (capacity : tail.length + 6 ≤ 1024) :
    ∃ (r : Evm.Compiler.Compilation 0 (Evm.Frag.init []) (source C condition))
      (σ : Solidity.State C []) (m : Evm.Machine) (s : V2.State),
      Evm.Compiler.compile 0 (Evm.Frag.init []) (source C condition) = some r ∧
      Entry r 1 0 tail.length (fun _ => ⟨0, Evm.W_pos⟩) σ m s ∧
      ∀ view, ObservesExit (producedBytes produce 0 1 0 tail.length _ _ r) s view ↔
        view = .refused := by
  obtain ⟨r, σ, m, found, input, closed⟩ := compiled C condition
  exact ⟨r, σ, m, _, found, entry_of_input r input raw tail, fun view =>
    ProducedExit.closed_refused tail.length r (entry_of_input r input raw tail) capacity
      closed view⟩

#print axioms compiled
#print axioms require_false
#print axioms require_true
#print axioms produce_closed

end Solidity.Examples.Backend.BytesFullMachine.ProducedExit
