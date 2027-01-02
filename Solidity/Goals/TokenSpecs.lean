import Solidity.Tools.Goal
import Solidity.TokenSpec.Conservation
import Solidity.TokenSpec.Obligation

namespace Solidity.Goals
open Solidity.TokenSpec Solidity.MappingSum
/-- Part 2 of `tokenSpecs`: if each listed entry has a generated and valid obligation, each
keeps an own token's `sum(M) == S`. -/
def ownTokenKept : Prop :=
  ∀ (C : Contract) (s : TokenData) (out : List FnSpec) (t : OwnToken),
   translate C s = .ok out → .own t ∈ s.tokens →
   let D := install C out
   ∀ (hM : D.rootType t.balances = some MapTy) (hS : D.rootType t.supply = some (.prim .uint)),
   (∀ r ∈ out, Discharged D r.fn) →
   ∀ r ∈ out, ∀ st st' : Storage D, Committed D r.fn st st' →
     equals ⟨t.balances, hM⟩ (.ofRoot t.supply hS) st →
     equals ⟨t.balances, hM⟩ (.ofRoot t.supply hS) st'
/-- Token clauses (`Solidity/TokenSpec/`), for every contract.
1. *Translation* succeeds exactly on accepted data (`TokenData.Ok`) and gives each function the
   data lists as public or external exactly its clauses (`TokenData.specs`, `Token.ensures`).
   Each function of the contract is listed, and one whose source declaration makes it an entry
   (`SourceFunction.entered`) is among them. A native `FunDecl` has no
   source declaration: there the listed visibility is trusted, and `none` leaves it out.
2. *Obligations.* For `token T M supply S`: if each function listed as public or external has
   an obligation that is generated and valid (`Discharged`), every committed call of one keeps
   `sum(M) == S`, from typed states that meet the contract's own invariants (`Committed`).
   One function whose obligation the specification compiler does not generate, say one that
   returns an array, leaves nothing said of the others. Not covered: internal functions, the
   constructor, and calls re-entered while they run.
3. *Conservation.* So does any list of storage changes that meet the own-token clauses as
   stated on the storage (`Effect.Holds`).
4. *External moves.* Each clause that moves another contract's token is recorded as a call
   on its function, with the clause's token, party and amount (`CallOb.op`). Each recorded
   call is of a declared token whose line names all that the call needs. Under exactly those
   assumptions of the token contract, none of them proved, a SafeERC20 call in the recorded
   direction, of any token address, party and amount, runs as SafeERC20's, which may revert;
   and between any two ledgers assumed to account for its movement, what this contract holds
   grows by the amount, or falls by it, to no less than zero (`CallOb.Sound`). The ledgers are
   not read from the run. That accounting assumes the two sides differ, which the function
   owes too (`Token.ensures`). That the body makes the call, and with the recorded operands,
   is not claimed. -/
@[goal Solidity.TokenSpec.tokenSpecs_proof "tk1a-token-spec-core"]
def tokenSpecs : Prop :=
  (∀ (C : Contract) (s : TokenData) (out : List FnSpec),
    translate C s = .ok out ↔ s.Ok C ∧ out = s.specs C) ∧
  (∀ (C : Contract) (s : TokenData) (out : List FnSpec), translate C s = .ok out →
    ∀ n d v, Semantics.lookupBy n C.funs = some d → d.sourceDecl = some v → v.entered →
      ∃ r ∈ out, r.fn = n) ∧
  ownTokenKept ∧
  (∀ (C : Contract) (m : MapSlot C) (p : SRef C (.prim .uint)) (es : List Effect)
    (st st' : Storage C), Changes m p st es st' → equals m p st → equals m p st') ∧
  (∀ (C : Contract) (s : TokenData) (out : List FnSpec), translate C s = .ok out →
    ∀ f ∈ s.fns, ∀ c ∈ f.clauses, ∀ t, s.find c.token = some (.ext t) →
      ∃ r ∈ out, r.fn = f.fn ∧ ∃ o ∈ r.calls, o.token = t ∧ o.op = c.op) ∧
  (∀ (C : Contract) (s : TokenData) (out : List FnSpec), translate C s = .ok out →
    ∀ r ∈ out, ∀ o ∈ r.calls, .ext o.token ∈ s.tokens ∧
      (∀ p ∈ needs o.inbound, p ∈ o.token.assumes) ∧ o.Sound C)
end Solidity.Goals
