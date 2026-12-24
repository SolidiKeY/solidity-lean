import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Recursion
import Solidity.Theory.Mutability.Assignable

/-!
# Mutability hunt: an `assignable` key that reads `this.balance` is read after the call

**Claim.** The keys of an `assignable` clause "are read in the pre-state" (`docs/function-specs.md`,
the frame `A`; `SpecLoc.compile` in `Solidity/Calculus/SurfaceSpec.lean`). So `spec!{pay}` below,
entered with `this.balance == 10`, says that `pay` changes no entry of `m` but `m[10]`.

**Culprit.** `assignableFml` compiles the keys against the snapshots `old` and `oldNet`, but
`SpecExpr.term` reads `this.balance` as the current `selfBalance` in every context. After a payout
the frame excuses the entry at the new balance and not the one at the old balance.

**Witness.** `spec_pay` derives the obligation. `pay_writes` and the explicit run `run_writes` show
`m[9]` going from `0` to `1` with `this.balance == 10` on entry: a location outside the clause.

**Controls.** `spec_bump`: a key that is a state variable the function changes is read in the
pre-state, as claimed. `check_refuses`: the static check `assignableCheck` of `Theory/Mutability`
refuses the body of `pay`, so `assignableCheck_sound` is not affected.

**Known cause, new effect.** `Examples/RedTeam/Calculus/SpecOldBalance.lean` records the missing
snapshot of the funds for `\old(this.balance)` in an `ensures`. Here no `\old` is written and the
false statement is a storage frame. `StmtAssignableDangling.lean` (same directory) is another
defect of the frame: words past an array's final length.

**solc.** It has no `assignable` clause, so there is no rule of its own to compare with. The run is
Solidity's: `m[9] = 1` is stored and the transfer takes 1 wei from the contract.

**Suggested fix.** Snapshot the funds where a key reads `this.balance`, or refuse such a key.

**Not covered.** The hunt stops at this finding, as its plan step asks. This file claims nothing
about aliases or returned storage references in `view` functions, hidden reads in `pure` functions,
external calls from `view` functions, `msg.value` in non-payable functions, or `delete`, `push` and
`pop` outside a clause.
-/

namespace Solidity.Examples.RedTeam.Hunt.Mutability

def K : Contract := contract!{
  mapping(uint => uint) m;
  uint i;
  requires this.balance == 10;
  requires msg.sender != this;
  assignable m[this.balance];
  function pay() public { m[9] = 1; msg.sender.transfer(1); }
  assignable m[i], i;
  function bump() public { m[i] = 1; i = 9; }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- `pay` "changes `m[this.balance]` only", for a balance of `10` on entry, is proved. -/
theorem spec_pay : ⊢ spec!{ pay } := by sol_prove

/-- `pay` changes `m[9]`, although `this.balance` was `10` on entry; it is `9` afterwards. -/
theorem pay_writes : ⊢ dl!{ msg.sender != this ∧ address(this).balance == 10 ∧ m[9] == 0 →
    [ pay(); ] (m[9] == 1 ∧ address(this).balance == 9) } := by sol_prove

/--
info: dl{
  (msg.value = 0 ∧ selfBalance = 10 ∧ ¬msg.sender = this) →
    { old := storage }
      [ pay(); ]
        ((∀ uint k1; ¬k1 = selfBalance → find(storage, m[k1]) = find(old, m[k1])) ∧
            find(storage, i) = find(old, i)) } : Fml K []
-/
#guard_msgs in #check spec!{ pay }

/-- The entry state of the run: 10 wei, called by address `7`. -/
def entry : State K [] :=
  { State.init K with selfBalance := ⟨10, rfl⟩, tx := { msgSender := ⟨7, rfl⟩ } }

/-- The explicit run: `m[9]` is `0` on entry and `1` at the end. -/
theorem run_writes : (Prog.run entry
    (sol[K]{ assert(address(this).balance == 10); assert(m[9] == 0); pay(); assert(m[9] == 1);
      assert(address(this).balance == 9); })).halt? = none := by decide +kernel

/-- Control: the key `i` is read in the pre-state although `bump` changes `i`. -/
theorem spec_bump : ⊢ spec!{ bump } := by sol_prove

/--
info: dl{
  ((0 <= find(storage, i) ∧
            find(storage, i) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
        msg.value = 0) →
    { old := storage }
      [ bump(); ] (∀ uint k1; ¬k1 = find(old, i) → find(storage, m[k1]) = find(old, m[k1])) } : Fml K []
-/
#guard_msgs in #check spec!{ bump }

/-- Control: the static check refuses the body of `pay`, which pays. -/
theorem check_refuses : Theory.Mutability.assignableCheck (sol[K]{ pay(); })
    [.index (.root "m") (.field (.name "this") "balance")] = false := by decide +kernel

open Lean Elab Command in
run_elab do
  for target in [``spec_pay, ``pay_writes, ``run_writes, ``spec_bump, ``check_refuses] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.RedTeam.Hunt.Mutability
