import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers
import Solidity.Calculus.Recursion

/-!
# `assignable \nothing` is provable for a function that leaves a storage write

**Claim.** `assignable \nothing` in `spec!{f}` says `f` leaves the storage as it found it.

**Culprit.** `Solidity/Calculus/SurfaceSpec.lean:592` (`frameAt`, the `.ref (.array E)` arm at
`:609`): the element frame is guarded by `k < len(storage, p)`; nothing is owed of the words past
the final length, which the run keeps (Examples/Tactics/Dangling.lean (deleted; no longer checked)), as solc does.

**Witness.** From `ps.length == 0`, solc 0.8 runs `poison()` as `push()`, `r` = the slot
`keccak(ps.slot)`, `pop()` (the slot cleared), then `r.age = 5`: an `SSTORE` that stays.
`poison_assigns_nothing` proves the `assignable \nothing` obligation all the same;
`poison_is_seen` proves the write is observable: after `ps.push();`, `ps[0].age` reads `5`
(under solc too), where a reader of `assignable \nothing` expects what was there before.

**Suggested fix.** Owe every index in `frameAt` (no `k < length` guard for the elements a
location does not cover), or refuse the frame obligation of a body that writes through a storage
alias taken before a `pop`/`delete`.
-/

namespace Solidity.Examples.RedTeam.Calculus.StmtAssignableDangling

def K : Contract := contract!{
  struct P { uint age; }
  P[] ps;
  requires ps.length == 0;
  assignable \nothing;
  function poison() public {
    ps.push();
    P storage r = ps[0];
    ps.pop();
    r.age = 5;
  }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- `poison()` meets its specification, `assignable \nothing` included: the element frame
`∀ k < ps.length, …` is vacuous at the final length `0`. -/
theorem poison_assigns_nothing : ⊨ᶠ (Fml.imp dl!{ wt(storage) } spec!{ poison }) := by
  sol_prove

/-- The storage `poison()` "did not assign" holds its `5`: the next element
pushed reads it. -/
theorem poison_is_seen :
    ⊨ᶠ dl!{ wt(storage) → ps.length == 0 →
      [ poison(); ps.push(); uint z = ps[0].age; ] z == 5 } := by
  sol_prove

end Solidity.Examples.RedTeam.Calculus.StmtAssignableDangling
