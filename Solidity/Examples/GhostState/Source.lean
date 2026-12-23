import Solidity.Calculus.GhostState.Source
import Solidity.Source.Hoare

/-!
# Runs of annotated Source bodies

```solidity
while (true) {
    // ghost history := history + [1];
    // ghost int n := 5;
    break;
}
```

In any contract, from any transaction state: what the evaluator's annotated
run leaves in the ghost state, and that it leaves the runtime state alone.
-/

namespace Solidity.Examples.GhostState.Source

open Solidity.GhostState Solidity.GhostState.Src
open Solidity.Source (Env RCtx SCtx STy RStmt RItems Glob Fr Ph St Locals)

/-- `ghost seq<int> history;` -/
abbrev Fields : GCtx := [.seq .int]

variable {E : Env} {R : List STy} {M : Bool}

private abbrev history {Δ : GCtx} : GVar Fields Δ (.seq .int) := .field .here

/-- `history := history + [n];` -/
private abbrev note {Γ : RCtx} {Δ : GCtx} (n : Int) : GhostStmt (SrcRead E Γ) Fields Δ Δ :=
  .set history (.snoc (.var history) (.num n))

/-- `ghost history := history + [1]; ghost int n := 5; break;` -/
def turn {Γ : RCtx} : GItems E Fields R M ⟨true, false⟩ Γ [] Γ [.int] :=
  .stmt (.cons (note 1) (.cons (.decl .int (.user "n") (some (.num 5))) .nil)) (.code .brk)
    (.nil .nil)

/-- `while (true) { … }`, then `history := history + [2];` -/
def body {Γ : RCtx} : GItems E Fields R M ⟨false, false⟩ Γ [] Γ [] :=
  .stmt .nil (.whileLoop (.bool true) (.block turn)) (.nil (.cons (note 2) .nil))

/-- The erasure is the loop with its `break`. -/
example {Γ : RCtx} : (body (E := E) (R := R) (M := M) (Γ := Γ)).erase =
    .stmt (.whileLoop (.bool true) (.block (.stmt .brk .nil))) .nil := rfl

/-- `break` keeps the field's update and drops the local `n`; the state `x`
(logs, balances, memory) is the one the body started in. -/
example (G : Glob E) (fr : Fr) (nps : Nat) (ph : Option (Ph E))
    (x : Solidity.Source.EMState E []) :
    ((body (R := R) (M := M)).exec G fr 9 nps ph .nil ⟨([], ()), ()⟩ none true).run x =
      (.ok (.normal .nil ⟨([1, 2], ()), ()⟩), x) := by
  rfl

end Solidity.Examples.GhostState.Source
