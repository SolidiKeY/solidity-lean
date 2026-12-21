import Solidity.Backend.Passes.Bytes.FullMachine.ObservationTotal
import Solidity.Backend.Passes.Bytes.FullMachine.LoopTrace

/-! Composing the approved observation relation through an actual continuing
prefix. This retains every finite state/exit, divergence and coverage refusal. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

theorem observesBytes_of_prefix (bytes : List UInt8) (initial middle : State)
    (count : Nat) (entryRun : checkedAdvance count bytes initial = some (middle, none))
    (observation : ByteObservation) (observed : ObservesBytes bytes middle observation) :
    ObservesBytes bytes initial observation := by
  cases observation with
  | finite final exit =>
    obtain ⟨n, run⟩ := observed
    refine ⟨count + n, ?_⟩
    rw [checkedAdvance_add, entryRun]
    exact run
  | refused =>
    obtain ⟨n, run⟩ := observed
    refine ⟨count + n, ?_⟩
    rw [checkedAdvance_add, entryRun]
    exact run
  | diverges =>
    obtain ⟨states, entry, blocks⟩ := (diverges_iff_blocks bytes middle 1 (by decide)).mp observed
    exact diverges_of_prefix_blocks bytes initial states count 1
      (by simpa only [entry] using entryRun) (by decide) blocks

/-- Reflection uses the already proved totality and uniqueness, not a new
execution predicate or a restriction on the observation being reflected. -/
theorem observesBytes_prefix_iff (bytes : List UInt8) (initial middle : State)
    (count : Nat) (entryRun : checkedAdvance count bytes initial = some (middle, none))
    (observation : ByteObservation) :
    ObservesBytes bytes initial observation ↔ ObservesBytes bytes middle observation := by
  constructor
  · intro observed
    obtain ⟨actual, found⟩ := observesBytes_exists bytes middle
    have same := observesBytes_unique bytes initial observation actual observed
      (observesBytes_of_prefix bytes initial middle count entryRun actual found)
    rw [same]
    exact found
  · exact observesBytes_of_prefix bytes initial middle count entryRun observation

#print axioms observesBytes_of_prefix
#print axioms observesBytes_prefix_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2
