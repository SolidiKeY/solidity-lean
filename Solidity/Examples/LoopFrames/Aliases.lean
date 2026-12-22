import Solidity.Calculus.LoopFrames.Tactic
import Solidity.Calculus.LoopFrames.Witness
import Solidity.Calculus.Closers
import Solidity.Calculus.Surface
import Solidity.Tools.Inspect

/-!
# Frames and aliases

`accounts[*].balance` covers a write through `Acc storage a = accounts[i];`
and leaves every `accounts[k].nonce`.  The frame `accounts[k].balance` misses
the aliased write and is refused: `a` may be another entry.
-/

namespace Solidity.Examples.LoopFrames.Aliases

open Solidity Solidity.LoopFrames

local instance : InContract := ⟨Ledgers⟩

open scoped Scoped

/-! ## `accounts[*].balance` leaves every `nonce`

One member of every entry: `accounts[k].nonce` is kept at any key `k`, though
the loop may write `accounts[k].balance`. -/

/-- `uint n; uint i; uint k; uint t;`, the last first. -/
abbrev PayΓ : Ctx := [.val .uint, .val .uint, .val .uint, .val .uint]

/-- `accounts[*].balance` -/
def everyBalance {Γ : Ctx} : LoopFrame Ledgers Γ where
  store := [⟨_, .field (.index .map (.root "accounts" rfl) .any) "balance" rfl⟩]

/-- `accounts[k].nonce == t` -/
abbrev nonceAt : Val Ledgers PayΓ .bool :=
  eqU (.read (.field (.loc (.index .map accountsP (loc (.there .here)))) "nonce" rfl)) (loc .here)

/-- `accounts[k].balance == t` -/
abbrev balanceAt : Val Ledgers PayΓ .bool :=
  eqU (.read (.field (.loc (.index .map accountsP (loc (.there .here)))) "balance" rfl)) (loc .here)

theorem payKeepsNonce :
    ⊨ᶠ dl!{ ∀ uint n; ∀ uint i; ∀ uint k; ∀ uint t; (accounts[k].nonce == t → [
              /// @custom:key invariant 0 <= i
              while (i < n) { accounts[i].balance = 7; i = i + 1; }; ]
                accounts[k].nonce == t) } := by
  core_loop_frame everyBalance nonceAt
  sol_symex
  sol_close

/-- **Through an alias**: `a` is `accounts[i]`, declared in the body, so the
write is one to `accounts[*].balance` all the same. -/
theorem payAliasKeepsNonce :
    ⊨ᶠ dl!{ ∀ uint n; ∀ uint i; ∀ uint k; ∀ uint t; (accounts[k].nonce == t → [
              /// @custom:key invariant 0 <= i
              while (i < n) { Acc storage a = accounts[i]; a.balance = 7; i = i + 1; }; ]
                accounts[k].nonce == t) } := by
  core_loop_frame everyBalance nonceAt
  sol_symex
  sol_close

/-! ## Controls: the frames that are refused -/

/-- `Acc storage a = accounts[i]; a.balance = 7; i = i + 1;` -/
abbrev payAliasBody : Prog Ledgers PayΓ (.alias accTy :: PayΓ) :=
  .cons (.declStorage accTy (.user "a") (some (.path (.loc (.index .map accountsP (loc (.there (.there .here))))))))
  (.cons (.assign (.field (.alias .here) "balance" rfl) (.val (num 7)))
  (.cons (.assignLocal (.there (.there (.there .here)))
    (addU (loc (.there (.there (.there .here)))) (num 1))) .nil))

/-- `accounts[k].balance` for the one key `k`. -/
def oneBalance : LoopFrame Ledgers PayΓ where
  store := [⟨_, .field (.index .map (.root "accounts" rfl) (.at (.local (.there .here)))) "balance"
    rfl⟩]

/-- The frame of every entry covers the aliased write … -/
example : payAliasBody.admits everyBalance = true := by decide

/-- … the frame of one entry does not: `a` may be another. -/
example : payAliasBody.admits oneBalance = false := by decide

/-- Nor does another state variable's: the write is not to `bank`. -/
example : payAliasBody.admits ⟨[⟨_, .root "bank" rfl⟩], []⟩ = false := by decide

/-- What the loop writes is not kept. -/
example : balanceAt.kept everyBalance payAliasBody.locals = false := by decide

/-- **The unsound frame is refused** where a proof asks for it: neither the
frame of one entry, though the fact asked for is true, nor a fact about what
the loop writes. -/
example : True := by
  fail_if_success
    have : ⊨ᶠ dl!{ ∀ uint n; ∀ uint i; ∀ uint k; ∀ uint t; (accounts[k].nonce == t → [
              /// @custom:key invariant 0 <= i
              while (i < n) { Acc storage a = accounts[i]; a.balance = 7; i = i + 1; }; ]
                accounts[k].nonce == t) } := by
      core_loop_frame oneBalance nonceAt
      sol_symex
      sol_close
  fail_if_success
    have : ⊨ᶠ dl!{ ∀ uint n; ∀ uint i; ∀ uint k; ∀ uint t; (accounts[k].balance == t → [
              /// @custom:key invariant 0 <= i
              while (i < n) { Acc storage a = accounts[i]; a.balance = 7; i = i + 1; }; ]
                accounts[k].balance == t) } := by
      core_loop_frame everyBalance balanceAt
      sol_symex
      sol_close
  trivial

/-- An alias that comes from outside the loop is a place of its own: `a.balance`
is taken, and leaves `a.nonce`; `accounts[0].balance` misses it. -/
example : aliasBody.admits aliasF = true ∧ nonceFact.kept aliasF aliasBody.locals = true ∧
    aliasBody.admits entryF = false := by decide

/-- `a.balance = 0; go = false; a = accounts[1];`: the write of the next turn
goes through an alias the loop has moved, which names no place where the loop
starts, so no frame is taken. -/
example : (Prog.cons (.assign (.field (.alias (.there .here)) "balance" rfl) (.val (num 0)))
    (.cons (.rebind (.there .here) (.path (.loc (.index .map accountsP (num 1))))) .nil) :
      Prog Ledgers AliasΓ AliasΓ).fineFrame.isNone = true := by decide

end Solidity.Examples.LoopFrames.Aliases
