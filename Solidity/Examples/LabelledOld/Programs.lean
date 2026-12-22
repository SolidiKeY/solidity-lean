import Solidity.Calculus.LabelledOld.Rules
import Solidity.Calculus.FunContract

/-!
# Labelled programs over the standard example

The programs and claims `Solidity/Goals/LabelledOld.lean` speaks of.  The
source syntax of labels is a later step, so the marks are written as the
constructors of `Labelled` and the statements between them as Solidity.
-/

namespace Solidity.Examples.LabelledOld

open Solidity.LabelledOld

local instance : InContract := ⟨StandardExample⟩

/-- The program of `[ P ] φ`: statements read where `φ`'s locals are in scope. -/
def programOf {C : Contract} {Γ : Ctx} : Fml C Γ → Blk C Γ
  | .modal _ P _ _ => ⟨_, P⟩
  | _ => ⟨_, .nil⟩

namespace Grow

/-- The label of the loop's start. -/
def before : Label := .named "before"

/-- `total == \old@before(total) + i && i <= age` -/
def invariant : Claim StandardExample [.val .uint] :=
  TwoState.since (cdlIn![uint i, old, oldNet]{
    find(storage, total) = find(old, total) + i ∧ i <= age }) before

/-- `total == \old@before(total) + age` -/
def grown : Claim StandardExample [.val .uint] :=
  TwoState.since (cdlIn![uint i, old, oldNet]{
    find(storage, total) = find(old, total) + find(storage, age) }) before

/-- `total == \old(total) + 5 + \old(age)` -/
def ensures : Claim StandardExample [.val .uint] :=
  TwoState.since (cdlIn![uint i, old, oldNet]{
    find(storage, total) = find(old, total) + 5 + find(old, age) }) .entry

/-- `i < age` -/
def guard : Val StandardExample [.val .uint] .bool :=
  .binop .lt rfl rfl (.simple (.local .here)) (.read (.root "age" rfl))

/-- `total = total + 1; i = i + 1;` -/
def body : Prog StandardExample [.val .uint] [.val .uint] :=
  (programOf cdlIn![uint i]{ [ total = total + 1; i = i + 1; ] true }).2

/-- The loop relates its state to the state at `before`, not to the entry:
```solidity
total = total + 5;
label before;
uint i = 0;
while (i < age) invariant total == \old@before(total) + i && i <= age {
  total = total + 1; i = i + 1;
}
assert total == \old@before(total) + age;
``` -/
def program : Labelled StandardExample [] [.val .uint] :=
  .code (sol{ total = total + 5; }) <| .label "before" <| .code (sol{ uint i = 0; }) <|
    .loop invariant guard (.code body .nil) <| .assert grown .nil

end Grow

/-! ## Labels some path misses -/

/-- `total == \old@here(total)` -/
def sameSince : Claim StandardExample [] :=
  TwoState.since (cdlIn![old, oldNet]{ find(storage, total) = find(old, total) }) (.named "here")

/-- `flag`, some condition: `total < age`. -/
def someTest : Val StandardExample [] .bool :=
  .binop .lt rfl rfl (.read (.root "total" rfl)) (.read (.root "age" rfl))

/-- `if (total < age) { label here; } assert total == \old@here(total);` -/
def oneBranch : Labelled StandardExample [] [] :=
  .ite someTest (.label "here" .nil) .nil (.assert sameSince .nil)

/-- `while (total < age) { label here; total = total + 1; } assert total == \old@here(total);`,
the loop perhaps never entered. -/
def afterLoop : Labelled StandardExample [] [] :=
  .loop (.now .tt) someTest (.label "here" (.code (sol{ total = total + 1; }) .nil))
    (.assert sameSince .nil)

/-- `if (total < age) { label here; assert total == \old@here(total); }`: the
read is where the label is. -/
def insideBranch : Labelled StandardExample [] [] :=
  .ite someTest (.label "here" (.assert sameSince .nil)) .nil .nil

end Solidity.Examples.LabelledOld
