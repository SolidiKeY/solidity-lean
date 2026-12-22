import Solidity.Calculus.LoopFrames.Tactic
import Solidity.Calculus.LoopFrames.Witness
import Solidity.Calculus.Closers
import Solidity.Calculus.Surface
import Solidity.Tools.Inspect

/-!
# A loop that writes entries keeps the fields beside them

The root rule (`whileInvariantBox`) forgets the whole of `bank` where the body
writes `bank.balances[i]`, so its invariant has to say again what the loop
leaves alone.  `core_loop_frame` names the locations instead
(`bank.balances[*]`), and a fact outside them, `bank.total == t`, goes through
the loop by itself.  `Aliases.lean` has the frames that are refused.
-/

namespace Solidity.Examples.LoopFrames.Siblings

open Solidity Solidity.LoopFrames

/-- The contract the frames' loops are over, as Solidity writes it. -/
example : contract!{
    struct Bank { mapping(uint => uint) balances; uint total; }
    struct Acc { uint balance; uint nonce; }
    Bank bank; mapping(uint => Acc) accounts; } = Ledgers := by rfl

local instance : InContract := ⟨Ledgers⟩

open scoped Scoped

/-! ## `bank.balances[*]` leaves `bank.total` -/

/-- **One entry a turn, the sibling kept**: the invariant says nothing of
`bank.total`. -/
theorem clearKeepsTotal :
    ⊨ᶠ dl!{ ∀ uint n; ∀ uint i; ∀ uint t; (bank.total == t → [
              /// @custom:key invariant 0 <= i
              while (i < n) { bank.balances[i] = 0; i = i + 1; }; ] bank.total == t) } := by
  core_loop_frame balancesF totalFact
  sol_symex
  sol_close

/-- The same loop ends, and `bank.total` is kept. -/
theorem clearEndsKeepsTotal :
    ⊨ᶠ dl!{ ∀ uint n; ∀ uint i; ∀ uint t; (bank.total == t ∧ i <= n → ⟨
              /// @custom:key invariant 0 <= i && i <= n
              /// @custom:key decreases n - i
              while (i < n) { bank.balances[i] = 0; i = i + 1; }; ⟩
                (i == n ∧ bank.total == t)) } := by
  core_loop_frame balancesF totalFact
  sol_symex
  sol_close

/-- The program is the one `Solidity.Goals.fineLoopFrames` names. -/
example : cdlIn![uint n, uint i, uint t]{ [
      /// @custom:key invariant true
      while (i < n) { bank.balances[i] = 0; i = i + 1; }; ] true } =
    .modal .box (.cons (plainLoop clearCond clearBody) .nil) .nil .tt := by rfl

end Solidity.Examples.LoopFrames.Siblings
