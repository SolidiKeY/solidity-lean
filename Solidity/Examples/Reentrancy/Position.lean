import Solidity.Calculus.Surface
import Solidity.Calculus.CallerModel
import Solidity.Tools.Counterexample

/-!
# A lending position with a callback: the two contracts

The scenario of Verity's `ReentrancyRelyGuarantee` example (lfglabs-dev/verity
at `c8e9371c`), as Solidity: slots `bool healthy; bool locked; bool
liquidated;`, and two entrypoints.  `take()` makes the position unhealthy, runs
the trader's untrusted callback (`payable(msg.sender).transfer(0)`, a callee
that may call back) and closes healthy; `NoLock`'s takes no lock, `Locked`'s
holds `locked` for the trade.  `liquidate()` liquidates an unhealthy, unlocked
position.  The entries are each contract's re-entrant callers (`Reentry`,
`Calculus/CallerModel.lean`), guarded by the lock in `Locked` only.  The
`*_body` theorems check that each formula's program is the entry's body.
-/

namespace Solidity.Examples.Reentrancy.Position

open scoped Scoped

/-- The entrypoints of a position: `take()` and `liquidate()`. -/
inductive Entry where
  | take
  | liquidate
deriving DecidableEq

/-! ## Without a lock -/

/-- The position whose `take()` takes no lock. -/
def NoLock : Contract := contract!{ bool healthy; bool locked; bool liquidated; }

section NoLockSec

local instance : InContract := ⟨NoLock⟩

/-- `take()` without a lock. -/
def NoLock.take : Prog NoLock [] [] :=
  sol{ healthy = false; payable(msg.sender).transfer(0); healthy = true; }

/-- `liquidate()`. -/
def NoLock.liquidate : Prog NoLock [] [] :=
  sol{ require(!healthy); require(!locked); liquidated = true; }

/-- `NoLock`'s re-entrant callers: either entry, neither guarded. -/
def NoLock.entries : Reentry NoLock where
  Entry := Entry
  body
    | .take => NoLock.take
    | .liquidate => NoLock.liquidate
  guarded := fun _ => false
  held := fun st =>
    holds ({ storage := st, H := [], heap := Heap.empty, env := () } : State NoLock [])
      dl!{ locked == true }

/-- **The claim refuted**: a position healthy and not liquidated before
`take()`, and healthy after it, is not liquidated. -/
def NoLock.takeF : Fml NoLock [] := dl!{
  healthy == true ∧ liquidated == false →
    [ healthy = false; payable(msg.sender).transfer(0); healthy = true; ]
      (healthy == true → liquidated == false) }

/-- The same claim with the callback replaced by a re-entrant `liquidate()`
inlined, which the counterexample search (`Tools/Counterexample.lean`) refutes. -/
def NoLock.replayF : Fml NoLock [] := dl!{
  healthy == true ∧ liquidated == false →
    [ healthy = false; require(!healthy); require(!locked); liquidated = true; healthy = true; ]
      (healthy == true → liquidated == false) }

theorem NoLock.takeF_body : ∃ a φ, NoLock.takeF = .imp a (.modal .box NoLock.take .nil φ) :=
  ⟨_, _, rfl⟩

end NoLockSec

/-! ## With a lock -/

/-- The position whose `take()` holds a lock for the trade. -/
def Locked : Contract := contract!{ bool healthy; bool locked; bool liquidated; }

section LockedSec

local instance : InContract := ⟨Locked⟩

/-- `take()` with a lock. -/
def Locked.take : Prog Locked [] [] :=
  sol{ require(!locked); locked = true; healthy = false; payable(msg.sender).transfer(0);
    healthy = true; locked = false; }

/-- `liquidate()`. -/
def Locked.liquidate : Prog Locked [] [] :=
  sol{ require(!healthy); require(!locked); liquidated = true; }

/-- The lock held: `locked == true`. -/
def Locked.held (st : Storage Locked) : Prop :=
  holds ({ storage := st, H := [], heap := Heap.empty, env := () } : State Locked [])
    dl!{ locked == true }

/-- `Locked`'s re-entrant callers: either entry, both guarded by the lock. -/
def Locked.entries : Reentry Locked where
  Entry := Entry
  body
    | .take => Locked.take
    | .liquidate => Locked.liquidate
  guarded := fun _ => true
  held := Locked.held

/-- The invariant `healthy || locked`. -/
def Locked.inv : Invariant Locked := ⟨dl!{ healthy == true ∨ locked == true }, rfl⟩

/-- `take()` keeps `healthy || locked`. -/
def Locked.takeKeepsF : Fml Locked [] := dl!{
  healthy == true ∨ locked == true →
    [ require(!locked); locked = true; healthy = false; payable(msg.sender).transfer(0);
      healthy = true; locked = false; ]
      (healthy == true ∨ locked == true) }

/-- `liquidate()` keeps `healthy || locked`. -/
def Locked.liquidateKeepsF : Fml Locked [] := dl!{
  healthy == true ∨ locked == true →
    [ require(!healthy); require(!locked); liquidated = true; ]
      (healthy == true ∨ locked == true) }

/-- **No liquidation during `take()`**: a position not liquidated before
`take()` is not liquidated after it. -/
def Locked.noLiquidationF : Fml Locked [] := dl!{
  liquidated == false →
    [ require(!locked); locked = true; healthy = false; payable(msg.sender).transfer(0);
      healthy = true; locked = false; ]
      liquidated == false }

theorem Locked.formulas_body :
    (∃ a φ, Locked.takeKeepsF = .imp a (.modal .box Locked.take .nil φ)) ∧
    (∃ a φ, Locked.liquidateKeepsF = .imp a (.modal .box Locked.liquidate .nil φ)) ∧
    ∃ a φ, Locked.noLiquidationF = .imp a (.modal .box Locked.take .nil φ) :=
  ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, _, _, rfl⟩

end LockedSec

end Solidity.Examples.Reentrancy.Position
