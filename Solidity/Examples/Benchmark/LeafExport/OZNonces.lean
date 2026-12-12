import Solidity.Examples.Benchmark.SolkeyOz.OZNonces
import Solidity.Calculus.LeafExport.Tactic

/-!
# `OZNonces.useCheckedNonce` closed as a plain Lean goal

`Examples/Benchmark/SolkeyOz/OZNonces.lean` leaves `useCheckedNonce_obligation` unknown
(UNKNOWN: `ensures nonce == \old(_nonces[owner]) && _nonces[owner] == \old(_nonces[owner]) + 1` and the frame; the leaf keeps `se8 +% 1` under `_nonces[owner] < 2^256 - 1` (no closer for the wrapping add with the Boolean `!=` binding).)

`sol_export` (`Calculus/LeafExport/Tactic.lean`) reads its leaf as a goal over
`Int` and the storage reads as functions on `Int`; `sol_plain` closes it.
Back to the calculus through `sol_leaf_keep` (`Proves.closeValid`, that is
`Proves.closeHolds`).  The obligation is the benchmark's own, unchanged.
-/
namespace Solidity.Examples.Benchmark.LeafExport.OZNonces

open Solidity.Examples.Benchmark.SolkeyOz.OZNonces

local instance : InContract := ⟨OZNonces⟩
open scoped Scoped

/-- `useCheckedNonce`'s walk, its leaves handed back. -/
def useCheckedNonceLeaves : (L : Prop) ×' (L → ⊢ useCheckedNonce_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  all_goals (sol_leaf_keep; exact l)

/-- `useCheckedNonce`'s leaves, exported and closed by `sol_plain`. -/
theorem useCheckedNonce_leaf : useCheckedNonceLeaves.1 := by
  show Fml.Valid _
  sol_export
  sol_plain

/-- `OZNonces.useCheckedNonce`, every clause:
```solidity
requires _nonces[owner] < 115792089237316195423570985008687907853269984665640564039457584007913129639935;
ensures nonce == \old(_nonces[owner]) && _nonces[owner] == \old(_nonces[owner]) + 1;
ensures \forall address a; a != owner -> _nonces[a] == \old(_nonces[a]);
function useCheckedNonce(address owner, uint256 nonce) public { _useCheckedNonce(owner, nonce); }
```
-/
theorem useCheckedNonce_proved : ⊢ useCheckedNonce_obligation := useCheckedNonceLeaves.2 useCheckedNonce_leaf

end Solidity.Examples.Benchmark.LeafExport.OZNonces
