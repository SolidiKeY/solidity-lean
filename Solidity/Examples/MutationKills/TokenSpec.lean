import Solidity.Examples.TokenSpec.Coin
import Solidity.TokenSpec.OldKept

/-!
# Mutation kills: token specifications

Each theorem or check is about a definition of `Solidity/TokenSpec/` and fails after one small
change of that definition, where the modules of `TokenSpec/` and their examples still checked.
The docstring, comment or section heading names the change. A check that runs
`isUint` is a `#guard`: the specification compiler it calls does not reduce in the kernel.
-/

namespace Solidity.MutationKillsTokenSpec
open Solidity.TokenSpec Solidity.Examples.TokenSpec Semantics Scoped

/-- A function of an address and an amount. -/
def fn : FunDecl where
  params := [("to", .prim .uint), ("v", .prim .uint)]
  widths := [("to#address", 20)]
  body := []
/-- State variables that hide `this` and `msg`. -/
def Hiding : Contract := { vars := [("this", .prim .uint), ("msg", .prim .uint)] }

/-! ## Names and operands on entry -/

/-- A second clause is found by its token. Mutant: `op?` takes the first clause. -/
theorem op?_second (o p : Op) :
    (FnClauses.mk "f" none [⟨"A", o⟩, ⟨"B", p⟩]).op? "B" = some p := rfl
/-- Mutant: `undeclared` ignores state variables. -/
theorem undeclared_state : undeclared Hiding fn "this" = false := rfl
/-- Mutant: `undeclared` ignores parameters. -/
theorem undeclared_param :
    undeclared Coin { fn with params := [("this", .prim .uint)] } "this" = false := rfl
/-- Mutant: `undeclared` ignores returns. -/
theorem undeclared_ret :
    undeclared Coin { fn with rets := [("this", .prim .uint)] } "this" = false := rfl
/-- Mutant: `isThis` accepts a declared `this`. -/
theorem isThis_state : isThis Hiding fn spec!(this) = false := rfl
/-- Mutant: `atEntry` reads a state variable after the call. -/
theorem atEntry_state : atEntry Coin fn spec!(reserve) = spec!(\old(reserve)) := rfl
/-- Mutant: `atEntry` puts `this` under `\old`. -/
theorem atEntry_this : atEntry Coin fn spec!(this) = spec!(this) := rfl
/-- Mutant: `atEntry` reads a field of a declared `msg` after the call. -/
theorem atEntry_msg : atEntry Hiding fn spec!(msg.sender) = spec!(\old(msg.sender)) := rfl
/-- Mutant: `atEntry` reads a compound operand after the call. -/
theorem atEntry_sum : atEntry Coin fn spec!(reserve + 1) = spec!(\old(reserve + 1)) := rfl

/-! ## Clauses -/

/-- The binder avoids a mapping named `a`. Mutants: `othersKept` always binds `a`, or does
not avoid the mapping's name. -/
theorem othersKept_mapping :
    othersKept "a" [] = spec!(\forall uint aa; a[aa] == \old(a[aa])) := rfl
/-- The binder avoids a party `\old(a)`. Mutant: only bare names are avoided. -/
theorem othersKept_old : othersKept "bal" [spec!(\old(a))] =
    spec!(\forall uint abala; abala != \old(a) -> bal[abala] == \old(bal[abala])) := rfl
/-- `\old(bal[x])` already reads its key on entry, so the key gets no `\old` of its own.
Mutant: `was` applies `v` to its key. -/
theorem burns_state : (OwnToken.ensures ⟨"COIN", "bal", "total"⟩ (atEntry Coin fn)
    (some (.burns spec!(v) spec!(asset)))).head? = some spec!(v <= \old(bal[asset])) := rfl
/-- A move between two others owes no call. Mutant: only a move from `this` to `this` owes none. -/
theorem call?_between :
    (Token.ext usd).call? Coin fn (some (.moves spec!(v) spec!(msg.sender) spec!(to))) = none := rfl
/-- Mutant: without a move nothing is said of the held variable. -/
theorem held_kept :
    (Token.ext usd).ensures Coin fn none = [spec!(reserve == \old(reserve))] := rfl
/-- Mutant: the amount of an external move is read after the call. -/
theorem held_amount :
    (Token.ext usd).ensures Coin fn (some (.moves spec!(total) spec!(msg.sender) spec!(this))) =
      [spec!(msg.sender != this), spec!(reserve == \old(reserve) + \old(total))] := rfl
/-- A function that moves two tokens gets the clause of each, in order, and two calls; only the
number of calls is checked, not their tokens. Mutants: `specs` keeps the
first token's clauses, or the first call. -/
theorem specs_two : (TokenData.specs Coin
      ⟨[.ext usd, .ext { usd with name := "EUR", held := "total" }],
      [⟨"transfer", some .publicFn, [deposit, { deposit with token := "EUR" }]⟩]⟩).map
    (fun r => (r.spec.ensures, r.calls.length)) =
      [([spec!(msg.sender != this), spec!(reserve == \old(reserve) + v),
        spec!(msg.sender != this), spec!(total == \old(total) + v)], 2)] := rfl

/-! ## Obligations -/

/-- After installing `Coin`'s clauses, its functions, whose own specifications are empty, have these
numbers of clauses; the clauses themselves are not compared. Mutant: `install` keeps
each function's own. -/
theorem install_ensures : (install Coin (coin.specs Coin)).funs.map
      (fun f => (f.1, f.2.spec.ensures.length)) =
    [("transfer", 5), ("_mint", 0), ("mint", 3), ("burn", 4), ("approve", 2)] := rfl
/-- What has no obligation is not discharged. Mutant: `Discharged` asks only that an
obligation be valid if there is one. -/
theorem not_discharged : ¬ Discharged Coin "redeem" := fun ⟨_, h, _⟩ => nomatch h
/-- The committed calls are the successful runs of `f`'s own pieces from a state where the
premises hold, and no others. The compiled pieces do not reduce in the kernel, so no concrete
run is given. Mutants: `Committed` is empty; it does not ask that the premises hold. -/
theorem committed_iff {D : Contract} {f : Name} {s t : Storage D} : Committed D f s t ↔
    ∃ (pieces : SpecPiecesContextV1 D f) (Γ Δ : NCtx) (pre : Fml D Γ.ctx) (U : Upd D Γ.ctx Δ.ctx)
      (Γ' : Ctx) (P : Prog D Δ.ctx Γ') (σ : State D Γ.ctx) (g : GlobT D σ.H) (τ : State D Δ.ctx)
      (o : Out D τ.H Γ'),
      specPiecesWithContextV1 D f = .ok pieces ∧ specParams D f = .ok Γ ∧
      NRead.conj (pieces.legacy.1 ++ pieces.legacy.2.1) Γ = .ok pre ∧
      Upd.resolveN (fun _ => none) Γ Γ .nil pieces.legacy.2.2.1 = .ok ⟨Δ, U⟩ ∧
      SProg.chain Δ.names Δ.ctx pieces.legacy.2.2.2.1 = .ok ⟨Γ', P⟩ ∧
      holds σ pre ∧ U.Lands σ g τ ∧ P.run τ = .ok o ∧ σ.storage = s ∧ o.st.storage = t := by
  constructor
  · intro h
    cases h with
    | run compiled params premises entry call admitted entered ran =>
      exact ⟨_, _, _, _, _, _, _, _, _, _, _,
        compiled, params, premises, entry, call, admitted, entered, ran, rfl, rfl⟩
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _,
      compiled, params, premises, entry, call, admitted, entered, ran, rfl, rfl⟩
    exact .run compiled params premises entry call admitted entered ran
/-- Mutant: `oldInv` says nothing of a snapshot. -/
theorem oldInv_snapshot {C : Contract} (s₀ s : Storage C) (H : HTy) :
    (oldInv s₀).loc (H := H) .old s ↔ s = s₀ := Iff.rfl

/-! ## Operands refused -/

/-- `msg` is a state variable with a member `sender`. -/
def Member : Contract := contract!{ struct Msg { uint sender; } Msg msg; }
-- Mutant: `isUint` accepts `this.balance`, which has no entry snapshot.
#guard !isUint Coin fn spec!(this.balance)
-- Mutant: `isParty` does not check the sort.
#guard !isParty Coin fn spec!(paused)
-- Mutant: `isParty` accepts the member `sender` of a declared `msg`.
#guard isUint Member { fn with params := [] } spec!(msg.sender) &&
  !isParty Member { fn with params := [] } spec!(msg.sender)
-- Mutants: `isAmount` accepts an address parameter, an address state variable, `msg.sender`.
#guard isAmount Coin fn spec!(v) && !isAmount Coin fn spec!(to)
#guard isAmount Coin fn spec!(reserve) && !isAmount Coin fn spec!(asset)
#guard !isAmount Coin fn spec!(msg.sender)

/-! ## Token lines and clauses refused

Mutant, unless named: the rule with this message is dropped, or skips this operand. -/

-- Mutants, in these two: the rule accepts a variable of addresses, which the model reads as `uint`.
#guard verdict { Coin with widths := ("bal[]#address", 20) :: Coin.widths } coin ==
  "token COIN: bal is not a mapping to uint state variable"
#guard refusal [] (held := "asset") == "token USD: held asset is not a uint state variable"
#guard verdict Coin ⟨[token, .ext { usd with address := spec!(paused) }], coin.fns⟩ ==
  "token USD: the argument of IERC20(…) is not an address"
/-- The refusal of a party that is a compound expression. -/
def noParty (token : Name) : String := s!"transfer, token {token}: a party is not an address: " ++
  "write a variable, a literal, this or msg.sender"
#guard refusal [⟨"COIN", .moves spec!(v) spec!(msg.sender) spec!(to + 1)⟩] == noParty "COIN"
#guard refusal [⟨"COIN", .moves spec!(v) spec!(to + 1) spec!(to)⟩] == noParty "COIN"
#guard refusal [⟨"USD", .moves spec!(v) spec!(this) spec!(to + 1)⟩] == noParty "USD"
#guard refusal [⟨"USD", .moves spec!(paused) spec!(this) spec!(to)⟩] ==
  "transfer, token USD: the amount is not a uint read on entry"
#guard refusal [⟨"USD", .mints spec!(v) spec!(to)⟩] ==
  "transfer, token USD: another contract's token can only be moved"
#guard refusal [⟨"COIN", .mints spec!(v) spec!(to)⟩, ⟨"COIN", .burns spec!(v) spec!(to)⟩] ==
  "transfer: two clauses on one token"

/-! ## Function lists refused

Mutant, unless named: the rule with this message is dropped. -/

/-- `Coin` with one more public function `f`, listed without a clause. -/
def withFn (f : Name) (d : FunDecl) (tokens := coin.tokens) : String :=
  verdict { Coin with funs := (f, d) :: Coin.funs } ⟨tokens, ⟨f, some .publicFn, []⟩ :: coin.fns⟩
#guard withFn "constructor" fn == "constructor: the specification compiler reads it as the deployment"
-- Mutant: the rule skips returns.
#guard withFn "get" { fn with rets := [("total", .prim .uint)] } ==
  "get: a parameter or return hides the state variable total of a token"
-- Mutant: `Token.vars` omits the held variable.
#guard withFn "get" { fn with params := [("reserve", .prim .uint)] } (.ext usd :: coin.tokens) ==
  "get: a parameter or return hides the state variable reserve of a token"
#guard verdict Coin { coin with fns := ⟨"redeem", some .publicFn, []⟩ :: coin.fns } ==
  "redeem is not a function of the contract"
#guard verdict Coin { coin with tokens := [token, token] } == "two tokens of one name"
#guard verdict Coin { coin with fns := coin.fns ++ coin.fns } == "a function listed twice"
#guard verdict Coin { coin with fns := coin.fns.tail } == "function transfer is not listed"

end Solidity.MutationKillsTokenSpec
