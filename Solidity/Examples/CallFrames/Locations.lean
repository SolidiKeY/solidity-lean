import Solidity.Calculus.CallFrames.LocSet
import Solidity.Calculus.WalkSyntax

/-!
# Location sets, compared

The locations of `assignable` and `reads` clauses over two parameters
`address to, uint v`, written as patterns: which cover, meet or part from
which, decided on the patterns, and what they denote in a state.
-/

namespace Solidity.Examples.CallFrames.Locations

open Solidity.CallFrames
open Semantics (Selector)

/-- A bank with an entry for each address. -/
def Bank : Contract := contract!{
  struct Account { uint funds; uint limit; }
  uint total;
  mapping(address => uint) balances;
  mapping(address => Account) accounts;
}

/-- `address to, uint v`, the innermost first; an address is a number. -/
abbrev Params : Ctx := [.val .uint, .val .uint]

/-- `total`. -/
def total : LocPat Bank Params (.prim .uint) := .root "total" rfl

/-- `balances`. -/
def balances : LocPat Bank Params (.ref (.mapping .uint (.prim .uint))) :=
  .root "balances" rfl

/-- `balances[to]`. -/
def balancesTo : LocPat Bank Params (.prim .uint) :=
  .index .map balances (.local (.there .here))

/-- `balances[*]`. -/
def balancesAll : LocPat Bank Params (.prim .uint) := .all .map balances

/-- `accounts[to]`. -/
def accountTo : LocPat Bank Params (.struct "Account{funds:uint;limit:uint}") :=
  .index .map (.root "accounts" rfl) (.local (.there .here))

/-! ## The comparison of patterns -/

/-- `balances` and `balances[*]` cover `balances[to]`, which covers neither. -/
example : balances.sym.covers balancesTo.sym = true := rfl
example : balancesAll.sym.covers balancesTo.sym = true := rfl
example : balancesTo.sym.covers balances.sym = false := rfl
example : balancesTo.sym.covers balancesAll.sym = false := rfl

/-- An entry meets the mapping it is in, and no other state variable. -/
example : balancesTo.sym.meets balances.sym = true := rfl
example : balancesTo.sym.meets total.sym = false := rfl

/-- Two state variables share no storage, nor do two members of one struct;
an entry and all of them do. -/
example : LocSet.disjoint [⟨_, balancesTo⟩] [⟨_, total⟩] = true := rfl
example : LocSet.disjoint [⟨_, .field accountTo "funds" rfl⟩]
    [⟨_, .field accountTo "limit" rfl⟩] = true := rfl
example : LocSet.disjoint [⟨_, balancesTo⟩] [⟨_, balancesAll⟩] = false := rfl

/-- A key is compared with its type: two keys of one code are one. -/
example (a b : Simple Bank Params .uint) (h : keyCode a = keyCode b) : a = b := by
  cases keyCode_inj a b h; rfl

/-! ## What a set denotes -/

/-- `assignable balances[to], total;` where `to` is `a`: the entry of `a` and
`total`. -/
theorem shapes_eq (σ : State Bank Params) :
    LocSet.shapes σ [⟨_, balancesTo⟩, ⟨_, total⟩] =
      [⟨"balances", [some (.key ⟨.uint, TEnv.get (.there .here) σ.env⟩)]⟩, ⟨"total", []⟩] := rfl

/-- A location `l` the entry of `a` covers parts from an entry the entry of `a`
does not cover, or is below it. -/
theorem covers_or_parts (a b : Selector) (s : List (Option Selector)) (l m : List Selector)
    (h : CoversL (some a :: s) l) (h' : ¬ CoversL (some a :: s) (b :: m)) :
    PartL l (b :: m) ∨ ∃ x t, l = (b :: m) ++ x :: t :=
  part_or_above _ _ _ h h'

/-- What is outside a set is covered by none of it, nor is anything below. -/
theorem below_not_covered {S : List CallFrames.Shape} {U W : Ty} {r : SRef Bank U} (h : Outside S r)
    (q : Path U W) : ∀ s ∈ S, ¬ s.Covers (r.append q) :=
  fun s hs => (h.append q s hs).not_covers

end Solidity.Examples.CallFrames.Locations
