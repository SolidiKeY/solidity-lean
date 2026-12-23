import Solidity.Calculus.LoopFrames.Locations

/-!
# Loops a frame of locations tells apart

The contract, the locals and the frames of the loops that
`Solidity.Goals.fineLoopFrames` is about.

```solidity
struct Bank { mapping(uint => uint) balances; uint total; }
struct Acc { uint balance; uint nonce; }
Bank bank; mapping(uint => Acc) accounts;

while (i < n) { bank.balances[i] = 0; i = i + 1; }
while (go) { a.balance = 0; go = false; }
while (i < n) { xs[i] = 0; i = i + 1; }
```
-/

namespace Solidity.LoopFrames
open Solidity

variable {C : Contract} {Γ Γ₁ : Ctx}

/-- `Bank { mapping(uint => uint) balances; uint total; }` -/
abbrev bankTy : RefTy := .struct "Bank{balances:mapping(uint=>uint);total:uint}"

/-- `Acc { uint balance; uint nonce; }` -/
abbrev accTy : RefTy := .struct "Acc{balance:uint;nonce:uint}"

/-- `Bank bank; mapping(uint => Acc) accounts;` -/
def Ledgers : Contract where
  vars := [("bank", .ref bankTy), ("accounts", .ref (.mapping .uint (.ref accTy)))]
  structs := [("Bank", "Bank{balances:mapping(uint=>uint);total:uint}"),
    ("Acc", "Acc{balance:uint;nonce:uint}")]

/-! ## One mapping entry a turn

`while (i < n) { bank.balances[i] = 0; i = i + 1; }`, with `uint n, i, t`. -/

/-- `uint n; uint i; uint t;`, the last first. -/
abbrev ClearΓ : Ctx := [.val .uint, .val .uint, .val .uint]

/-- `bank.balances[*]`: every entry of the mapping, nothing beside it. -/
def balancesF : LoopFrame Ledgers ClearΓ where
  store := [⟨_, .index .map (.field (.root "bank" rfl) "balances" rfl) .any⟩]

/-! ## A write through an alias

`while (go) { a.balance = 0; go = false; }`, with `Acc storage a; bool go;`. -/

/-- `Acc storage a; bool go;`, the last first. -/
abbrev AliasΓ : Ctx := [.val .bool, .alias accTy]

/-- `accounts[0].balance`, which leaves out what `a` points to. -/
def entryF : LoopFrame Ledgers AliasΓ where
  store := [⟨_, .field (.index .map (.root "accounts" rfl) (.at (.lit 0 rfl))) "balance" rfl⟩]

/-- `a.balance`, through the alias. -/
def aliasF : LoopFrame Ledgers AliasΓ where
  store := [⟨_, .field (.alias (.there .here)) "balance" rfl⟩]

/-! ## Memory

`while (i < n) { xs[i] = 0; i = i + 1; }`, with
`uint n; uint i; uint[] memory xs; uint[] memory ys; Account memory p;`, where
`struct Account { uint balance; Token token; }` is the model's own. -/

/-- The locals, the last first. -/
abbrev MemΓ : Ctx := [.mem (.struct "Account"), .mem (.array (.prim .uint)), .mem (.array (.prim .uint)),
  .val .uint, .val .uint]

/-- `xs` -/
abbrev xsI : Idx MemΓ (.mem (.array (.prim .uint))) := .there (.there .here)

/-- `ys` -/
abbrev ysI : Idx MemΓ (.mem (.array (.prim .uint))) := .there .here

/-- `i` -/
abbrev memI : Idx MemΓ (.val .uint) := .there (.there (.there .here))

/-- `xs[*]` -/
def xsF : LoopFrame Ledgers MemΓ where
  mem := [⟨_, .at xsI, .index .dyn .any⟩]

/-- `ys[*]` -/
def ysF : LoopFrame Ledgers MemΓ where
  mem := [⟨_, .at ysI, .index .dyn .any⟩]

end Solidity.LoopFrames
