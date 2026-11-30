import Solidity.Backend.Passes.Bytes.FullMachine.CheckedTrace
import Solidity.Backend.Passes.Bytes.FullMachine.MemoryTrace

/-! Checked compatibility for the existing unbounded memory/hash/environment
run. The original successful run supplies coverage. Capacity is an exact local
trace condition; discharging it for a compiler producer remains separate. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- Both directions retain the complete reached state, including changed memory.
A final stack bound alone does not replace intermediate prefix bounds. -/
theorem checked_memory_bytes_iff (p : Program) (before after : List UInt8)
    (s : State) (t : NumericSlice) (positive : 0 < p.length)
    (pc : s.pc = before.length)
    (actual : Environment.LoadV2.run s.frame p s.data.toEnvironment = some t.toEnvironment) :
    checkedAdvance p.length (before ++ (encode p ++ after)) s =
        some (s.withData (size p) t, none) ↔
      ∀ k ≤ p.length, ∀ u,
        advance k (before ++ (encode p ++ after)) s = some (u, none) →
        u.data.stack.length ≤ 1024 := by
  rw [checkedAdvance_continuing_iff _ _ _ _ positive]
  have raw := memory_bytes_of_run p before after s t pc actual
  exact and_iff_right raw

/-- The zero-instruction bridge checks no stack capacity and changes no field. -/
theorem checked_memory_bytes_nil (before after : List UInt8) (s : State) :
    checkedAdvance 0 (before ++ (encode [] ++ after)) s = some (s, none) := rfl

#print axioms checked_memory_bytes_iff
#print axioms checked_memory_bytes_nil

end Solidity.Backend.Passes.Bytes.FullMachine.V2
