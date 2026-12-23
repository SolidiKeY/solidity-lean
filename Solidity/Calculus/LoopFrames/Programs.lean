import Solidity.Calculus.LoopFrames.Locations

/-!
# Loops a frame of locations tells apart

The contract, the bodies and the frames of the loops that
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

/-- A number. -/
abbrev num (n : Int) (h : PrimTy.uint.inRange n = true := by rfl) : Val C Γ .uint :=
  .simple (.lit n h)

/-- A value local. -/
abbrev loc {p : PrimTy} (i : Idx Γ (.val p)) : Val C Γ p := .simple (.local i)

/-- `a + b` on `uint`. -/
abbrev addU (a b : Val C Γ .uint) : Val C Γ .uint := .binop .add rfl rfl a b

/-! ## One mapping entry a turn

`while (i < n) { bank.balances[i] = 0; i = i + 1; }`, with `uint n, i, t`. -/

/-- `uint n; uint i; uint t;`, the last first. -/
abbrev ClearΓ : Ctx := [.val .uint, .val .uint, .val .uint]

/-- `bank` -/
abbrev bankP {Γ : Ctx} : SPath Ledgers Γ (.ref bankTy) := .loc (.root "bank" rfl)

/-- `bank.balances[i] = 0; i = i + 1;` -/
abbrev clearBody : Prog Ledgers ClearΓ ClearΓ :=
  .cons (.assign (.index .map (.loc (.field bankP "balances" rfl)) (loc (.there .here)))
    (.val (num 0)))
  (.cons (.assignLocal (.there .here) (addU (loc (.there .here)) (num 1))) .nil)

/-- `bank.balances[*]`: every entry of the mapping, nothing beside it. -/
def balancesF : LoopFrame Ledgers ClearΓ where
  store := [⟨_, .index .map (.field (.root "bank" rfl) "balances" rfl) .any⟩]

/-! ## A write through an alias

`while (go) { a.balance = 0; go = false; }`, with `Acc storage a; bool go;`. -/

/-- `Acc storage a; bool go;`, the last first. -/
abbrev AliasΓ : Ctx := [.val .bool, .alias accTy]

/-- `a.balance = 0; go = false;` -/
abbrev aliasBody : Prog Ledgers AliasΓ AliasΓ :=
  .cons (.assign (.field (.alias (.there .here)) "balance" rfl) (.val (num 0)))
  (.cons (.assignLocal .here (.simple (.bool false))) .nil)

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

/-- `xs[i] = 0; i = i + 1;` -/
abbrev memBody : Prog Ledgers MemΓ MemΓ :=
  .cons (.assignMem (.index .dyn (.var xsI rfl) (loc memI)) (.val (num 0)))
  (.cons (.assignLocal memI (addU (loc memI) (num 1))) .nil)

/-- `xs[*]` -/
def xsF : LoopFrame Ledgers MemΓ where
  mem := [⟨_, .at xsI, .index .dyn .any⟩]

/-- `ys[*]` -/
def ysF : LoopFrame Ledgers MemΓ where
  mem := [⟨_, .at ysI, .index .dyn .any⟩]

end Solidity.LoopFrames
