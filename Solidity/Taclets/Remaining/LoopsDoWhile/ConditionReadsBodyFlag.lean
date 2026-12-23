import Solidity.Solkey.Taclets.Loops
import Solidity.Taclets.Remaining.LoopsDoWhile.Residual

/-! `invariantDoWhileConditionReadsBodyFlag` of `taclets/Loops.sol`: true, and not derived
(`Solidity/Taclets/Remaining/LoopsDoWhile.lean` says why). -/

open Solidity Solidity.Taclets.Remaining.LoopsDoWhile
open scoped Scoped

namespace Solidity.Taclets.Remaining.LoopsDoWhile

local instance : InContract := ⟨Solkey.Taclets.Loops⟩

/-- The function's program as lowered, its invariant also saying what holds at the first
head, `x == 0`: with it the invariant is preserved.  Not the obligation, whose annotation
is another and which also has premises (`this < 2^160`, `wt(storage)`). -/
def conditionReadsBodyFlag : Fml Solkey.Taclets.Loops [] := dl!{
  [ uint x = 0; int y = 0; bool first1 = true;
    /// @custom:key invariant x <= 3 && y == 0 && (!first1 || x == 0)
    while (first1 || (x < 3 || y == 1)) { first1 = false; if (x >= 3) { y = 1; }; ++x; };
    assert(x == 3 && y == 0); ] true }

theorem conditionReadsBodyFlag_proved : ⊢ conditionReadsBodyFlag := by
  sol_prove (steps := 512)
  all_goals sol_leaf
  all_goals sol_close

end Solidity.Taclets.Remaining.LoopsDoWhile

/-- "Body preserves invariant" fails at `x = 3`, `y = 0`, `first = true`: the flag enters the
body, which sets `y = 1`. -/
theorem Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.residual :
    ¬ (⊢ (walkLeaves Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.problem).getD 1 .tt) :=
  not_proves_of_fails (atUint 0)
    [(0, .bool true), (1, .int (PrimTy.ofIntD .int 0)), (2, .uint (PrimTy.ofIntD .uint 3))] (σ₀ _) (by decide +kernel)

/-- The obligation is true in the model: an annotation plays no part in a run. -/
theorem Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.valid :
    Fml.Valid Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.problem :=
  fun σ _ _ => conditionReadsBodyFlag_proved.fmlValid σ

/--
info: 'Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.residual

/--
info: 'Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.valid
