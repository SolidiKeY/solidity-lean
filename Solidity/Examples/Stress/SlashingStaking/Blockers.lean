import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers
/-!
# SlashingStaking: what stopped the import or a proof, in small

`Blockers.sol` has one function for each. The refusals are the values of the import's report;
the two proof failures of `sol_auto` are checked, each next to a variant that closes.
* `testedCall`, `requiredCall`, `storedCall`: the `bool` of an external call in an expression.
* `oldInLoop`: `\old` in a loop invariant. `pointerWithGhost` closes with a local instead.
* `pointer`: a loop that writes through a storage pointer. A pointer has no `SPath.root?`, so
  the loop rule forgets all storage (`{ havoc }`), not only `_queue`, and the leaf is false.
* `debit`: two clauses of `unstake` that `sol_auto` does not close there (observed, not checked).
* `framed`: `assignable paused` also asks that array elements inside a mapping are unchanged.
-/
namespace Solidity.Examples.Stress.SlashingStaking
solc_import "Blockers.ast.json" hash 0xaf7333ff05a3688c
  as Solidity.Examples.Stress.SlashingStaking.Blockers testing
#guard (Blockers.report.filter (·.status.toStr != "elaborated")).map (fun r => (r.name, r.reason)) = [
  ("testedCall", "Blockers.sol:24: token.transfer(…): the callee is not a function value"),
  ("requiredCall", "Blockers.sol:28: token.transfer(…): the callee is not a function value"),
  ("storedCall", "Blockers.sol:31: member access .transfer on a non-struct"),
  ("oldInLoop", "Blockers.sol:46: the loop clause `invariant total == \\old(total)`: the specification language")]
local instance : InContract := ⟨Blockers⟩
open scoped Scoped
/-- A loop that names the state variable it writes keeps the others. -/
theorem direct_total : ⊢ spec!{ direct } := by sol_auto
/-- A storage pointer has no root, so a loop writing through one has no frame. -/
theorem pointer_root {C : Contract} {Γ : Ctx} {R : RefTy} (i : Idx Γ (.alias R)) :
    (SPath.alias i : SPath C Γ (.ref R)).root? = none := rfl
/-- error: sol_auto: no tactic closes leaf2:
  dl{
    (0 <= who ∧ who <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
        (0 <= n ∧ n <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
          (0 <= find(storage, total) ∧
                find(storage, total) <=
                  115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
            msg.value = 0,
    { old := storage }, { se1 := who }, { se2 := n }, { sp3 := _queue[se1] }, { se4 := 0 }, { anon(se4) }, { havoc },
    true = true, { se5 := se4 < se2 }, se5 = false ⟹ find(storage, total) = find(old, total) } -/
#guard_msgs (whitespace := lax) in
example : ⊢ spec!{ pointer } := by sol_auto
/-- The same loop, the total held in a local that the invariant names. -/
theorem pointerWithGhost_total : ⊢ spec!{ pointerWithGhost } := by sol_auto
/-- `sol_auto` does not close `framed`: a write to `paused`, a read of `_queue[k1][k2].amount`. -/
example : True := by
  have _ : Prop := ⊢ spec!{ framed }
  fail_if_success (refine (fun (_ : ⊢ spec!{ framed }) => trivial) ?_; sol_auto)
  trivial
/-- What `framed` says without the clause on array elements. -/
theorem unframed_total : ⊢ spec!{ unframed } := by sol_auto
/-- The debit of `unstake` alone, without the guards and the push. -/
theorem debit_checked : ⊢ spec!{ debit } := by sol_auto
end Solidity.Examples.Stress.SlashingStaking
