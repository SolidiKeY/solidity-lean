import Solidity.Calculus.Sum.Syntax
import Solidity.Examples.Benchmark.Defi.StakingRewards

/-!
# Staking rewards calculator: the port has no stakes and no total to sum

The property asked about `Benchmark/Defi/StakingRewards.lean` is that the staked balances sum to the
total supply. The port cannot state it: the port is the two reward equations, and the balance and
the supply are *arguments* of them, not state. Proved here, about that port:

* `functions`: it declares `rewardPerToken` and `earned` only, and no constructor. Neither `stake`
  nor `withdraw` is there, so no function changes a stake.
* `no_reference`: it has no storage reference of any type, so there is no supply variable and no
  entry of a stake mapping; `no_mapping`: there is no mapping for `MapSlot.sum` to add up. So the
  invariant and the bound of one stake by the total have no instance here.
* `storage_unique`: all its storages are equal. Hence `run_frame`: **any** program over the port
  that commits leaves the storage as it was; `rewardPerToken_frame` and `earned_frame` are the
  port's two functions, the reward bookkeeping, and `commits` runs both.
* `keeps_all`: no program over the port breaks any storage predicate, so a withdrawal that lowers
  only the stake, the control asked for, cannot be written over the port.

The frame theorems hold because there is no state; they say nothing about a pool that has some.
`StakingPool.lean` proves the sum for the imported original, without `notifyRewardAmount`.
-/

namespace Solidity.Examples.SumInvariants.StakingRewards
open MappingSum
open Solidity.Examples.Benchmark.Defi.StakingRewards (StakingRewards)

/-- The port's functions are the two reward equations, and it declares no constructor. -/
theorem functions : StakingRewards.funs.map (·.1) = ["rewardPerToken", "earned"] ∧
    StakingRewards.ctor = none := ⟨rfl, rfl⟩
/-- It declares no state variable. -/
theorem no_state (n : Name) : StakingRewards.rootType n = none := rfl
/-- There is no storage reference: no supply variable, no entry of a mapping. -/
theorem no_reference {T : Ty} (r : SRef StakingRewards T) : False :=
  nomatch (no_state r.root).symm.trans r.hroot
/-- There is no mapping whose entries could be summed. -/
theorem no_mapping (m : MapSlot StakingRewards) : False :=
  nomatch (no_state m.name).symm.trans m.typed
/-- All storages of the port are equal. -/
theorem storage_unique : (s t : Storage StakingRewards) → s = t
  | .nil, .nil => rfl

section
variable {Γ Δ : Ctx} {P : Prog StakingRewards Γ Δ}
/-- A committed run of any program over the port leaves the storage as it was. -/
theorem run_frame {σ : State StakingRewards Γ} {o} (_ : Prog.run σ P = .ok o) :
    o.st.storage = σ.storage := storage_unique ..
/-- So every storage predicate is kept, by every program over the port. -/
theorem keeps_all (I : Storage StakingRewards → Prop) : Keeps I P :=
  fun _ _ hi hr => run_frame hr ▸ hi
end

/-- `rewardPerToken` writes no storage. -/
theorem rewardPerToken_frame {σ : State StakingRewards _} {o} :
    Prog.run σ sumCall[StakingRewards]{ rewardPerToken } = .ok o → o.st.storage = σ.storage :=
  run_frame
/-- `earned` writes no storage. -/
theorem earned_frame {σ : State StakingRewards _} {o} :
    Prog.run σ sumCall[StakingRewards]{ earned } = .ok o → o.st.storage = σ.storage := run_frame

private abbrev w (n : Nat) (h : PrimTy.uint.inRange n = true := by rfl) : PrimTy.uint.Denote := ⟨n, h⟩
/-- A call with four `uint` arguments, the last one first. -/
private def entering (tx : TTx) (s : Storage StakingRewards) (d c b a : PrimTy.uint.Denote) :
    State StakingRewards [.val .uint, .val .uint, .val .uint, .val .uint] :=
  { storage := s, H := [], heap := Heap.empty, env := (d, (c, (b, (a, ())))), tx := tx }
/-- Both functions commit on these arguments, so the two frames are not vacuous:
`rewardPerToken(3, 0, 6, 1)` and `earned(3, 2e18, 0, 0)`. -/
theorem commits (tx : TTx) (s : Storage StakingRewards) :
    (Prog.run (entering tx s (w 1) (w 6) (w 0) (w 3))
      sumCall[StakingRewards]{ rewardPerToken }).isOk = true ∧
    (Prog.run (entering tx s (w 0) (w 0) (w 2000000000000000000) (w 3))
      sumCall[StakingRewards]{ earned }).isOk = true := ⟨rfl, rfl⟩

/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.functions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms functions
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.no_reference' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms no_reference
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.no_mapping' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms no_mapping
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.storage_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms storage_unique
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.run_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_frame
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.keeps_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms keeps_all
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.rewardPerToken_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rewardPerToken_frame
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.earned_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms earned_frame
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms commits
end Solidity.Examples.SumInvariants.StakingRewards
