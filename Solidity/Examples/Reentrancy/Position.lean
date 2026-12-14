import Solidity.Calculus.Surface
import Solidity.Calculus.CallerModel
import Solidity.Tools.Counterexample

/-!
# A lending position with a callback: the two contracts

The scenario of Verity's `Contracts/ReentrancyRelyGuarantee/Contract.lean`
(lfglabs-dev/verity at `c8e9371c`), written as Solidity.  A position has
three slots:

```solidity
bool healthy;     // the position is collateralised
bool locked;      // a trade on the position is under way
bool liquidated;  // the position was liquidated: bad debt realised, irreversibly
```

and two entrypoints.  `take()` trades against the position: the position is
unhealthy while the trade is open, the trader's callback runs
(`payable(msg.sender).transfer(0)`, an untrusted callee that may call back
into the contract), and the trade closes healthy.  `liquidate()` liquidates
an unhealthy, unlocked position.

* **`NoLock`**: `take()` takes no lock; `healthy = false;
  payable(msg.sender).transfer(0); healthy = true;`.
* **`Locked`**: `take()` takes the position's lock for the trade:
  `require(!locked); locked = true; healthy = false;
  payable(msg.sender).transfer(0); healthy = true; locked = false;`.

Both have the same `liquidate()`:
`require(!healthy); require(!locked); liquidated = true;`.

The entrypoints are each contract's re-entrant callers (`Reentry`,
`Calculus/CallerModel.lean`): a callee that calls back may run either.  Only
the locked contract's entries are guarded by the lock (`guarded`), as both
revert while it is held.  The formulas below are what
`Solidity/Goals/ReentrancyShowcase.lean` states of them; the proofs are in
`Examples/Reentrancy/NoLock.lean` and `Examples/Reentrancy/Locked.lean`.
-/

namespace Solidity.Examples.Reentrancy.Position

open Semantics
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

/-- `take()` without a lock: `healthy = false; payable(msg.sender).transfer(0);
healthy = true;`. -/
def NoLock.take : Prog NoLock [] [] :=
  sol{ healthy = false; payable(msg.sender).transfer(0); healthy = true; }

/-- `liquidate()`: `require(!healthy); require(!locked); liquidated = true;`. -/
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

/-- The same claim with the callback replaced by one re-entrant caller's
choice, a call of `liquidate()`, inlined: a formula with no callback, which
the counterexample search (`Tools/Counterexample.lean`) refutes. -/
def NoLock.replayF : Fml NoLock [] := dl!{
  healthy == true ∧ liquidated == false →
    [ healthy = false; require(!healthy); require(!locked); liquidated = true; healthy = true; ]
      (healthy == true → liquidated == false) }

end NoLockSec

/-! ## With a lock -/

/-- The position whose `take()` holds a lock for the trade. -/
def Locked : Contract := contract!{ bool healthy; bool locked; bool liquidated; }

section LockedSec

local instance : InContract := ⟨Locked⟩

/-- `take()` with a lock: `require(!locked); locked = true; healthy = false;
payable(msg.sender).transfer(0); healthy = true; locked = false;`. -/
def Locked.take : Prog Locked [] [] :=
  sol{ require(!locked); locked = true; healthy = false; payable(msg.sender).transfer(0);
    healthy = true; locked = false; }

/-- `liquidate()`: `require(!healthy); require(!locked); liquidated = true;`. -/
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

/-- The invariant `healthy || locked`: every position is healthy or under a
trade. -/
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

end LockedSec

end Solidity.Examples.Reentrancy.Position
