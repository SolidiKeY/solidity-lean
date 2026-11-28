import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Recursion

/-! # `\old(this.balance)` is the balance after the call: "the funds are kept" proved of a payout

**Claim.** `\old(e)` reads `e` in the state the function was entered with ("`\old(e)` reads `e`
against the snapshots `old`/`oldNet`", `docs/function-specs.md:27`), so
`ensures this.balance == \old(this.balance)` says the function leaves the contract's funds as
they were.

**Culprit.** `Solidity/Calculus/SurfaceSpec.lean:366` (`SpecExpr.term`, the `.field (.name b) m`
arm): `this.balance` compiles to `.env .selfBalance` whatever the context, also under
`SpecCtx.old` (`:128`), which redirects the storage (`old`) and the ledger (`oldNet`) only.  The
update snapshots no funds (`snap`, `:717`).  A memory read under `\old` is refused for the same
missing snapshot (`:268`); this one is accepted silently.  No doc states it.

**Witness.** `pay()` transfers 1 wei to its sender.  Its clause `this.balance == \old(this.balance)`
compiles to `selfBalance = selfBalance` (the print) and is proved (`spec_pay`); yet from a balance
of `10` the call leaves `9` whenever the sender is not the contract itself (`pay_debits`), as under
solc.  Not shown: a false theorem about a caller (a caller's obligation inlines `pay`); the
`payable` booking of `msg.value` is not involved (`pay` is not `payable`).

**Suggested fix.** Snapshot the funds with the ledger (`oldBalance := selfBalance` where an
`\old(…)` reads `this.balance`) and read it under `SpecCtx.old`; or refuse `this.balance` under
`\old`, as memory contents are. -/

namespace Solidity.Examples.RedTeam.Calculus.SpecOldBalance

def K : Contract := contract!{
  ensures this.balance == \old(this.balance);
  function pay() public { msg.sender.transfer(1); }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- "`pay` keeps the contract's funds" is proved: both sides are the funds after the call. -/
theorem spec_pay : ⊢ spec!{ pay } := by sol_prove

/--
info: dl{ msg.value = 0 → { old := storage } [ pay(); ] selfBalance = selfBalance } : Fml K []
-/
#guard_msgs in #check spec!{ pay }

/-- `pay` debits the funds: `10` before, `9` after, for every sender but the contract. -/
theorem pay_debits : ⊢ dl!{ msg.sender != this ∧ address(this).balance == 10 →
    [ pay(); ] address(this).balance == 9 } := by sol_prove

end Solidity.Examples.RedTeam.Calculus.SpecOldBalance
