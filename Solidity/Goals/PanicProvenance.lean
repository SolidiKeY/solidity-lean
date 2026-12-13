import Solidity.Tools.Goal
import Solidity.Semantics.Panic.Run.Contracts

/-!
# Code provenance of the panic-carrying runner (plan w3y-panic-provenance)

For finish-line goal 5 (`runCarriesPanicCodes`), every intrinsic halt's
retained origin binds its code to the failed site's code. This holds directly
on `Run.program` and `Run.stmt` for every contract, context, program and state,
without an auxiliary predicate or program premise.

An origin (`Raised`) contains a producer and proof of failure at its site;
external revert bytes encoding `Panic(uint256)` cannot forge an intrinsic
origin. The pin module checks all nine site codes.
-/

namespace Solidity.Goals

open Solidity.Semantics.Panic

@[goal Solidity.Correctness.Panic.code_provenance "w3y-panic-provenance"]
def panicCodeProvenance : Prop :=
  (∀ {C : Contract} {Γ Δ : Ctx} (P : Prog C Γ Δ) (σ : State C Γ) (code : Code)
      (origin : Raised), Run.program P σ = .error (.intrinsic code origin) →
    code = siteCode origin.site) ∧
  (∀ {C : Contract} {Γ Δ : Ctx} (s : Stmt C Γ Δ) (σ : State C Γ) (code : Code)
      (origin : Raised), Run.stmt s σ = .error (.intrinsic code origin) →
    code = siteCode origin.site)

end Solidity.Goals
