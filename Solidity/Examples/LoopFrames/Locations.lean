import Solidity.Calculus.LoopFrames.Programs

/-!
# Comparing locations

What `Calculus/LoopFrames/Locations.lean` decides of two locations by their
syntax alone, on the contract of `Calculus/LoopFrames/Programs.lean`.
-/

namespace Solidity.Examples.LoopFrames.Locations

open Solidity Solidity.LoopFrames

/-! ## Storage -/

/-- `accounts[key].member`, with `Acc storage a; bool go;` in scope. -/
def entry (key : FKey Ledgers AliasΓ .uint) (member : Name)
    (h : Ledgers.fieldType "Acc{balance:uint;nonce:uint}" member = some (.prim .uint)) :
    FLoc Ledgers AliasΓ (.prim .uint) :=
  .field (.index .map (.root "accounts" rfl) key) member h

/-- `[0]` -/
abbrev zero : FKey Ledgers AliasΓ .uint := .at (.lit 0 rfl)

/-- `[1]` -/
abbrev one : FKey Ledgers AliasΓ .uint := .at (.lit 1 rfl)

/-- `a.balance` -/
def throughAlias : FLoc Ledgers AliasΓ (.prim .uint) :=
  .field (.alias (.there .here)) "balance" rfl

/-- `bank` -/
def bank : FLoc Ledgers AliasΓ (.ref bankTy) := .root "bank" rfl

-- `accounts[*].balance` covers `accounts[0].balance`, and not the other way round.
#guard (entry .any "balance" rfl).covers (entry zero "balance" rfl)
#guard !(entry zero "balance" rfl).covers (entry .any "balance" rfl)

-- It has nothing in common with any `nonce`; two entries part where their keys do.
#guard (entry .any "balance" rfl).apart (entry zero "nonce" rfl)
#guard (entry zero "balance" rfl).apart (entry one "balance" rfl)
#guard !(entry .any "balance" rfl).apart (entry one "balance" rfl)

-- **An alias may be any entry**: `a.balance` is neither covered by
-- `accounts[0].balance` nor apart from it.
#guard !(entry zero "balance" rfl).covers throughAlias
#guard !(entry zero "balance" rfl).apart throughAlias

-- A write to `bank.total` keeps the shape of `bank`; one to `bank` may not.
#guard (FLoc.field bank "total" rfl).strictlyBelow bank
#guard !bank.strictlyBelow bank

/-! ## Sets, and memory -/

-- The frame `accounts[0].balance` does not cover a write to `a.balance`, nor the other way.
#guard aliasF.covers aliasF && !entryF.covers aliasF && !aliasF.covers entryF

-- `bank.balances[*]` covers itself, and nothing covers it that names no location.
#guard balancesF.covers balancesF && !(LoopFrame.covers {} balancesF)

-- `xs[*]` covers `xs[i]`; it says nothing of `ys`, which may be the same array.
#guard xsF.covers { mem := [⟨_, .at xsI, .index .dyn (.at (.local memI))⟩] }
#guard !xsF.covers ysF && !ysF.covers xsF
#guard !(FMem.apart (C := Ledgers) ⟨_, .at xsI, .index .dyn .any⟩ ⟨_, .at ysI, .index .dyn .any⟩)

-- Two members of one object part, as do objects of two types.
#guard FMem.apart (C := Ledgers) (Γ := MemΓ) ⟨_, .at .here, .field "balance"⟩
  ⟨_, .at .here, .field "token"⟩
#guard FMem.apart (C := Ledgers) ⟨_, .at .here, .any⟩ ⟨_, .at xsI, .any⟩

end Solidity.Examples.LoopFrames.Locations
