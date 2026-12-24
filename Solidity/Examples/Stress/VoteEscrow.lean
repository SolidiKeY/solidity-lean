import Solidity.Examples.Stress.VoteEscrow.Views

/-!
# Stress test: a vote escrow

`VoteEscrow/VoteEscrow.sol` locks a token until a time, for votes that decay to zero at that time.
It was written for this test. This is part 1: what the importer refuses, what `sol_auto` closes,
and the functions that call no token but `transferOwnership`.

| function | contract | proof |
|---|---|---|
| `constructor`, `setPaused` | `VoteEscrow` | `sol_auto`, here |
| `extendLock`, `votingPowerAt`, `votingPower` | `VoteEscrowTry` | by hand, `VoteEscrow/Views.lean` |
| `transferOwnership` | | not in this part; `sol_auto` does not close it |
| `createLock`, `increaseAmount`, `withdraw` | | refused in `VoteEscrow`; not in this part |

Not proved here: that `totalLocked` is the sum of the locks. `⊢` and `⊨ᶠ` read an external call
as changing no storage, and a specification under the box says nothing about a run that reverts:
"reverts unless `c`" is written `ensures c`.
-/
namespace Solidity.Examples.Stress.VoteEscrow
open scoped Scoped
open Semantics (lookupBy)
set_option Elab.async false

/-! ## The import -/

/-- The 3 refused of 11 functions: each tests the value of `token.transfer(…)` in a condition. -/
example : (VoteEscrow.report.filterMap fun r => if r.status matches .elaborated then none else some r.reason) =
    ["VoteEscrow.sol:79: token.transferFrom(…): the callee is not a function value",
     "VoteEscrow.sol:96: token.transferFrom(…): the callee is not a function value",
     "VoteEscrow.sol:129: token.transfer(…): the callee is not a function value"] := by decide
/-- With `try` every function is accepted. -/
example : (VoteEscrowTry.report.map (·.status matches .elaborated)) = List.replicate 11 true := by decide
/-- The functions proved on `VoteEscrowTry` have the parameters, body and specification they have
in `VoteEscrow`: only the position in the source differs. -/
example : ∀ f ∈ ["extendLock", "votingPowerAt", "votingPower"],
    (lookupBy f VoteEscrow.funs).map ({ · with sourceDecl := none }) =
      (lookupBy f VoteEscrowTry.funs).map ({ · with sourceDecl := none }) := by
  simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, nofun⟩

section
local instance : InContract := ⟨VoteEscrow⟩
-- The refusal alone.
/-- error: Solidity elaboration failed: token.transfer(…): the callee is not a function value -/
#guard_msgs in
#check (dl!{ [ if (!token.transfer(msg.sender, 1)) { revert(); }; ] true } : Fml VoteEscrow [])

/-! ## What `sol_auto` closes -/
/-- `constructor(token_)`: `owner` and `token` are set, there is no lock and `totalLocked == 0`. -/ theorem constructor_spec : ⊢ spec!{ constructor } := by sol_auto
/-- `setPaused(paused_)`: only `paused` changes, and only the owner calls it. -/ theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_auto

/-- `end <= block.timestamp + MAX_TIME`, the natural form of the invariant, fails near `2^256` even with
no lock (`end == 0`): the checked sum halts and the comparison is false. The invariant subtracts. -/
theorem sum_form_fails : ⊨ᶠ dl!{ now = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    ¬ (0 <= now + 126144000) } := by sol_close
end

/-! ## What it does not close, on a small contract -/

/-- `struct Slot { uint amount; uint limit; } mapping(uint => uint) plain; mapping(uint => Slot) cells;` -/ def Mini : Contract := contract!{ struct Slot { uint amount; uint limit; } mapping(uint => uint) plain; mapping(uint => Slot) cells; }
local instance : InContract := ⟨Mini⟩

/--
error: sol_auto: no tactic closes leaf1:
  dl{ ∀ uint b, ∀ uint d, ∀ uint m, ∀ uint a; find(storage, plain[a]) <= m, d <= m,
    { storage := save(storage, plain[b], d) }, ∀ uint a ⟹ find(storage, plain[a]) <= m }
-/
#guard_msgs (whitespace := lax) in
/-- `plain[b] = d;` keeps a bound on every key: this stops `extendLock` and the three refused functions. -/
example : ⊨ᶠ dl!{ (∀ uint a; plain[a] <= m) → d <= m → [ plain[b] = d; ] (∀ uint a; plain[a] <= m) } := by sol_auto
/-- The same at one key is closed. -/ theorem bound_at_key : ⊨ᶠ dl!{ (∀ uint a; plain[a] <= m) → d <= m → [ plain[b] = d; ] plain[c] <= m } := by sol_auto

/--
error: sol_auto: no tactic closes leaf1:
  dl{ ∀ uint t, ∀ uint c, ∀ uint m, ∀ uint a; find(storage, cells[a].limit) > m → find(storage, cells[a].limit) - m <= 9,
    find(storage, cells[c].limit) <= t ⟹
    (∀ uint a; find(storage, cells[a].limit) > m → find(storage, cells[a].limit) - m <= 9) ∧
      (find(storage, cells[c].limit) > t →
          0 = find(storage, cells[c].amount) * (find(storage, cells[c].limit) - t) / 126144000) }
-/
#guard_msgs (whitespace := lax) in
/-- The invariant and the formula for the power in one leaf, as in `votingPowerAt`. -/
example : ⊨ᶠ dl!{ (∀ uint a; cells[a].limit > m → cells[a].limit - m <= 9) → cells[c].limit <= t →
    ((∀ uint a; cells[a].limit > m → cells[a].limit - m <= 9) ∧
      (cells[c].limit > t → 0 = cells[c].amount * (cells[c].limit - t) / 126144000)) } := by sol_auto
/-- The formula alone is closed. -/ theorem power_alone : ⊨ᶠ dl!{ e <= t → (e > t → 0 = x * (e - t) / 126144000) } := by sol_close
/-- The five specifications proved in this part. -/
def proved := And.intro constructor_spec (And.intro setPaused_spec (And.intro extendLock_spec (And.intro votingPowerAt_spec votingPower_spec)))
/-- info: 'Solidity.Examples.Stress.VoteEscrow.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proved
end Solidity.Examples.Stress.VoteEscrow
