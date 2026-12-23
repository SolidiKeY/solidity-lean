import Solidity.Calculus.LoopFrames.Meaning
import Solidity.Examples.LoopFrames.Locations

/-!
# The places two locations name

What the comparisons of `Calculus/LoopFrames/Locations.lean` promise of the
state a loop starts in (`Calculus/LoopFrames/Meaning.lean`), on the contract of
`Calculus/LoopFrames/Programs.lean`.
-/

namespace Solidity.Examples.LoopFrames.Places

open Solidity Solidity.LoopFrames
open Solidity.Examples.LoopFrames.Locations (entry)

/-- `accounts[k]` is one of the places `accounts[*]` names, whatever `k` is. -/
example (σ : State Ledgers AliasΓ) (r : SRef Ledgers (.ref (.mapping .uint (.ref accTy))))
    (k : PrimTy.uint.Denote)
    (hr : (FLoc.root "accounts" rfl : FLoc Ledgers AliasΓ _).At σ r.labels)
    (hb : Ledgers.fieldType "Acc{balance:uint;nonce:uint}" "balance" = some (.prim .uint)) :
    (entry .any "balance" hb).At σ ((r.index .map k).field hb).labels :=
  .field (.index (i := .any) hr fun _ h => nomatch h)

/-- **A write to `accounts[*].balance` meets no `accounts[0].nonce`**: the two
paths part, whatever key was written. -/
example (σ : State Ledgers AliasΓ) (p q : List Semantics.Selector)
    (hp : (entry .any "balance" rfl).At σ p) (hq : (entry (.at (.lit 0 rfl)) "nonce" rfl).At σ q) :
    Theory.diverges p q = true :=
  FLoc.apart_sound (by decide) hp hq

/-- What covers a location names each of its places, or one it is within. -/
example (σ : State Ledgers AliasΓ) (p : List Semantics.Selector)
    (hp : (entry (.at (.lit 0 rfl)) "balance" rfl).At σ p) :
    ∃ q x, (entry .any "balance" rfl).At σ q ∧ p = q ++ x :=
  FLoc.covers_sound (l' := entry (.at (.lit 0 rfl)) "balance" rfl) (by decide) hp

/-- A write to `bank.total` leaves the length of nothing at `bank` changed. -/
example (σ : State Ledgers AliasΓ) (p q : List Semantics.Selector)
    (hp : (FLoc.field (.root "bank" rfl) "total" rfl : FLoc Ledgers AliasΓ (.prim .uint)).At σ p)
    (hq : (FLoc.root "bank" rfl : FLoc Ledgers AliasΓ (.ref bankTy)).At σ q) :
    Theory.diverges p (q ++ [Theory.lengthSeg]) = true :=
  FLoc.strictlyBelow_sound (by decide) hp hq

end Solidity.Examples.LoopFrames.Places
