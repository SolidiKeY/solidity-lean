import Solidity.Calculus.LoopFrames.Footprint
import Solidity.Calculus.LoopFrames.Programs

/-!
# What a loop's body writes

The footprints `Calculus/LoopFrames/Footprint.lean` computes for the bodies of
`Calculus/LoopFrames/Programs.lean`, the frames they admit and the ones they
refuse, and bodies whose writes cannot be named.
-/

namespace Solidity.Examples.LoopFrames.Footprints

open Solidity Solidity.LoopFrames

/-! ## One entry a turn: `bank.balances[i] = 0; i = i + 1;` -/

-- `i` changes from turn to turn, so the write is one to `bank.balances[*]`.
#guard Prog.admits clearBody balancesF && !Prog.admits clearBody {}

-- The entry `bank.balances[i]` of the first turn is not all of it.
#guard !Prog.admits clearBody
  { store := [⟨_, .index .map (.field (.root "bank" rfl) "balances" rfl) (.at (.local (.there .here)))⟩] }

-- The only local it writes is `i`.
#guard (Prog.locals clearBody).map (fun ⟨_, i⟩ => i.toNat) == [1]

/-! ## Aliases -/

-- `a.balance = 0;`: the frame `accounts[0].balance` misses the write, whatever `a` is.
#guard Prog.admits aliasBody aliasF && !Prog.admits aliasBody entryF

/-- `accounts[key].balance` -/
def balanceAt (key : FKey Ledgers AliasΓ .uint) : LoopFrame Ledgers AliasΓ where
  store := [⟨_, .field (.index .map (.root "accounts" rfl) key) "balance" rfl⟩]

/-- `accounts[key]`, the path. -/
abbrev entryP {Γ : Ctx} (key : Val Ledgers Γ .uint) : SPath Ledgers Γ (.ref accTy) :=
  .loc (.index .map (.loc (.root "accounts" rfl)) key)

/-- `Acc storage b = accounts[0]; b.balance = 0;`: the write is followed to
`accounts[0].balance`. -/
abbrev declaredAlias : Prog Ledgers AliasΓ (.alias accTy :: AliasΓ) :=
  .cons (.declStorage accTy (.user "b") (some (.path (entryP (num 0)))))
  (.cons (.assign (.field (.alias .here) "balance" rfl) (.val (num 0))) .nil)

#guard declaredAlias.admits (balanceAt (.at (.lit 0 rfl)))
#guard !declaredAlias.admits (balanceAt (.at (.lit 1 rfl))) && !declaredAlias.admits aliasF

/-- `a.balance = 0; a = accounts[0];`: from the second turn on `a` is another
entry, so what the loop writes has no name. -/
abbrev movedAlias : Prog Ledgers AliasΓ AliasΓ :=
  .cons (.assign (.field (.alias (.there .here)) "balance" rfl) (.val (num 0)))
  (.cons (.rebind (.there .here) (.path (entryP (num 0)))) .nil)

#guard movedAlias.fineFrame.isNone && !movedAlias.admits aliasF

-- Run once, from locals all known, the same statements write `a.balance`.
#guard (Prog.foot movedAlias AEnv.start).any aliasF.covers

/-- `a = accounts[0]; a.balance = 0;`: bound anew in each turn before the write. -/
abbrev reboundAlias : Prog Ledgers AliasΓ AliasΓ :=
  .cons (.rebind (.there .here) (.path (entryP (num 0))))
  (.cons (.assign (.field (.alias (.there .here)) "balance" rfl) (.val (num 0))) .nil)

#guard reboundAlias.admits entryF && !reboundAlias.admits aliasF

/-- `if (go) { accounts[0].balance = 0; } else { accounts[1].balance = 0; }`:
both branches count. -/
abbrev branches : Prog Ledgers AliasΓ AliasΓ :=
  .cons (.ite (loc .here)
    (.cons (.assign (.field (entryP (num 0)) "balance" rfl) (.val (num 0))) .nil)
    (.cons (.assign (.field (entryP (num 1)) "balance" rfl) (.val (num 0))) .nil)) .nil

#guard branches.admits (balanceAt .any) && !branches.admits entryF

/-! ## Memory: `xs[i] = 0; i = i + 1;` -/

#guard Prog.admits memBody xsF && !Prog.admits memBody ysF && !Prog.admits memBody {}

/-- `uint[] memory zs;` allocates an array, which no footprint names. -/
abbrev allocates : Prog Ledgers MemΓ (.mem (.array (.prim .uint)) :: MemΓ) :=
  .cons (.declMem (.array (.prim .uint)) (.user "zs") none rfl rfl) .nil

#guard allocates.fineFrame.isNone

end Solidity.Examples.LoopFrames.Footprints
