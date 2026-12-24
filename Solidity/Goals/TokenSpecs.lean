import Solidity.Tools.Goal
import Solidity.TokenSpec.Conservation
import Solidity.TokenSpec.Obligation

namespace Solidity.Goals
open Solidity.TokenSpec Solidity.MappingSum
/-- Part 2 of `tokenSpecs`: valid obligations keep an own token's `sum(M) == S`. -/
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
1. *Translation* succeeds exactly on accepted data (`TokenData.Ok`) and gives each public
   or external function exactly its clauses (`TokenData.specs`, `Token.ensures`).
2. *Obligations.* For `token T M supply S`: if every generated obligation is valid, every
   committed call (`Committed`) of a function listed as public or external keeps
   `sum(M) == S`, from states that meet the contract's own invariants. Not covered: internal
   functions, the constructor, and calls re-entered while they run.
3. *Conservation.* So does any list of storage changes that meet the own-token clauses.
4. *External moves* record the call they owe, of a declared token whose line names all that
   the call needs. Under exactly those assumptions of the token contract, none of them
   proved, that call runs as SafeERC20's and changes what this contract holds by the amount
   (`CallOb.Sound`), if its two sides differ, which the function owes too (`Token.ensures`).
   That the body makes the call is not claimed. -/
@[goal Solidity.TokenSpec.tokenSpecs_proof "tk1a-token-spec-core"]
def tokenSpecs : Prop :=
  (∀ (C : Contract) (s : TokenData) (out : List FnSpec),
    translate C s = .ok out ↔ s.Ok C ∧ out = s.specs C) ∧
  ownTokenKept ∧
  (∀ (C : Contract) (m : MapSlot C) (p : SRef C (.prim .uint)) (es : List Effect)
    (st st' : Storage C), Changes m p st es st' → equals m p st → equals m p st') ∧
  (∀ (C : Contract) (s : TokenData) (out : List FnSpec), translate C s = .ok out →
    ∀ r ∈ out, ∀ o ∈ r.calls, .ext o.token ∈ s.tokens ∧
      (∀ p ∈ needs o.inbound, p ∈ o.token.assumes) ∧ o.Sound C)
end Solidity.Goals
