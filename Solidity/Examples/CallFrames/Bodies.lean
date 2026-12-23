import Solidity.Calculus.CallFrames.Check
import Solidity.Calculus.FunContract

/-!
# Bodies checked against location sets

Function bodies over the parameters `address to, uint v`, each accepted or
refused by `assigns` or `reads`: keys and storage locals followed through
assignments, branches, loops and calls.
-/

namespace Solidity.Examples.CallFrames.Bodies

open Solidity.CallFrames

/-- A bank with entries, accounts and a log. -/
def Bank : Contract := contract!{
  struct Account { uint funds; uint limit; }
  uint total;
  uint[] log;
  mapping(address => uint) balances;
  mapping(address => Account) accounts;
  function credit(address a, uint w) { balances[a] = w; }
}

local instance : InContract := ⟨Bank⟩

/-- `address to, uint v`, the innermost first; an address is a number. -/
abbrev Params : Ctx := [.val .uint, .val .uint]

/-- The body in the box `[ body ] φ` writes the locations `A` only. -/
def boxAssigns (A : LocSet Bank Params) : Fml Bank Params → Bool
  | .modal _ P _ _ => assigns (rs := []) A P
  | _ => false

/-- The body in the box writes nothing and reads the locations `R` only. -/
def boxReads (R : LocSet Bank Params) : Fml Bank Params → Bool
  | .modal _ P _ _ => reads (rs := []) R P
  | _ => false

/-- `total`. -/
def total : (T : Ty) × LocPat Bank Params T := ⟨_, .root "total" rfl⟩

/-- `log`. -/
def log : (T : Ty) × LocPat Bank Params T := ⟨_, .root "log" rfl⟩

/-- `balances[to]`. -/
def balancesTo : (T : Ty) × LocPat Bank Params T :=
  ⟨_, .index .map (.root "balances" rfl) (.local (.there .here))⟩

/-- `balances[*]`. -/
def balancesAll : (T : Ty) × LocPat Bank Params T := ⟨_, .all .map (.root "balances" rfl)⟩

/-- `accounts[to].funds`. -/
def fundsTo : (T : Ty) × LocPat Bank Params T :=
  ⟨_, .field (.index .map (.root "accounts" rfl) (.local (.there .here))) "funds" rfl⟩

/-! ## Keys and storage locals -/

/-- A write of `balances[to]` is in `balances[to]` and not in `total`. -/
example : boxAssigns [balancesTo] (cdlIn![uint to, uint v]{ [ balances[to] = v; ] true }) = true :=
  rfl
example : boxAssigns [total] (cdlIn![uint to, uint v]{ [ balances[to] = v; ] true }) = false := rfl

/-- The key may be read through a local. -/
example : boxAssigns [balancesTo]
    (cdlIn![uint to, uint v]{ [ uint a = to; balances[a] = v; ] true }) = true := rfl

/-- A parameter assigned is no longer the key it was entered with. -/
example : boxAssigns [balancesTo]
    (cdlIn![uint to, uint v]{ [ to = v; balances[to] = v; ] true }) = false := rfl

/-- A key read from storage is any key: it needs `balances[*]`. -/
example : boxAssigns [balancesTo]
    (cdlIn![uint to, uint v]{ [ uint a = total; balances[a] = v; ] true }) = false := rfl
example : boxAssigns [balancesAll]
    (cdlIn![uint to, uint v]{ [ uint a = total; balances[a] = v; ] true }) = true := rfl

/-- A storage local stands for the location it names. -/
example : boxAssigns [fundsTo] (cdlIn![uint to, uint v]{
    [ Account storage p = accounts[to]; p.funds = v; ] true }) = true := rfl
example : boxAssigns [fundsTo] (cdlIn![uint to, uint v]{
    [ Account storage p = accounts[to]; p.limit = v; ] true }) = false := rfl

/-- A push and a pop write their array. -/
example : boxAssigns [log] (cdlIn![uint to, uint v]{ [ log.push(v); log.pop(); ] true }) = true :=
  rfl
example : boxAssigns [balancesTo] (cdlIn![uint to, uint v]{ [ log.push(v); ] true }) = false := rfl

/-! ## Branches, loops and calls -/

/-- Both branches are checked. -/
example : boxAssigns [balancesTo] (cdlIn![uint to, uint v]{
    [ if (v == 0) { balances[to] = 1; } else { balances[to] = v; }; ] true }) = true := rfl
example : boxAssigns [balancesTo] (cdlIn![uint to, uint v]{
    [ if (v == 0) { balances[to] = 1; } else { total = v; }; ] true }) = false := rfl

/-- Past a branch a local holds what both branches leave in it. -/
example : boxAssigns [balancesTo] (cdlIn![uint to, uint v]{
    [ uint a = to; if (v == 0) { a = v; }; balances[a] = v; ] true }) = false := rfl

/-- A loop starts from what its body does not overwrite. -/
example : boxAssigns [balancesTo] (cdlIn![uint to, uint v]{
    [ while (v > 0) { v -= 1; balances[to] = v; }; ] true }) = true := rfl
example : boxAssigns [balancesTo] (cdlIn![uint to, uint v]{
    [ while (v > 0) { v -= 1; balances[to] = v; to = v; }; ] true }) = false := rfl

/-- A call is checked by its body, the parameters at the arguments. -/
example : boxAssigns [balancesTo] (cdlIn![uint to, uint v]{ [ credit(to, v); ] true }) = true := rfl
example : boxAssigns [balancesTo] (cdlIn![uint to, uint v]{ [ credit(v, v); ] true }) = false := rfl

/-- A payment is refused, whatever the set. -/
example : boxAssigns [balancesAll, total, log]
    (cdlIn![uint to, uint v]{ [ payable(to).transfer(v); ] true }) = false := rfl

/-! ## Reads -/

/-- The entry and `total` are read, so both are needed. -/
example : boxReads [balancesTo, total]
    (cdlIn![uint to, uint v]{ [ uint r = balances[to] + total; ] true }) = true := rfl
example : boxReads [balancesTo]
    (cdlIn![uint to, uint v]{ [ uint r = balances[to] + total; ] true }) = false := rfl

/-- `log[v]` reads the length of `log` too: `log` covers both. -/
example : boxReads [log] (cdlIn![uint to, uint v]{ [ uint r = log[v]; ] true }) = true := rfl

/-- A write is refused, of a location the set names too. -/
example : boxReads [balancesTo] (cdlIn![uint to, uint v]{ [ balances[to] = v; ] true }) = false :=
  rfl

end Solidity.Examples.CallFrames.Bodies
