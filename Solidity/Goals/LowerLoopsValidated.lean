import Solidity.Tools.Goal
import Solidity.Correctness.Lowering.Validate.Basic
import Solidity.Correctness.Lowering.Validate.Samples

/-! The plan goal `lowerLoopsValidated` (`ab12-validated-lower-loops`): translation
validation for loop lowering in the shape of `Optimizer.Validator`
(`Solidity/Optimizer/Pass.lean`). A checker on (input, output) whose acceptance
implies that the output refines the input in the existing lowering relation
(`Loops.Endpoint`, through `Validate.Refines`), and a wrapper that refuses,
never miscompiles, on rejection.

Limits, stated: the input is the resolved Source statement with its context
map (no raw-to-resolved function exists, so the raw syntax `lowerLoops` reads
is not the input); the producer is any function, so the opaque `partial`
`lowerLoops` and `elabStmtsP` stay outside the trust boundary; only normal
outcomes are related (`Loops.Endpoint`); non-triviality is acceptance of the
seven actual producer samples of the normal family, not completeness on it. -/

namespace Solidity.Goals

open Solidity.Goal
open Solidity.Correctness.Lowering.Validate

/-- Some validator is sound for the lowering relation, its wrapper emits only
refining outputs and refuses rejected proposals, and it accepts the actual
producer output of every normal-family sample. -/
@[goal Solidity.Correctness.Lowering.Validate.lowerLoopsValidated_proof "ab12-validated-lower-loops"]
def lowerLoopsValidated : Prop :=
  ∃ V : Validator,
    -- acceptance implies refinement in the existing lowering relation
    (∀ {E : Source.Env} {returns : List Source.STy} {M l u : Bool} {srcΓ : Source.RCtx}
      {C : Contract} {Γ : Ctx} (input : Input E returns M l u srcΓ C Γ) (output : Blk C Γ),
      V.validate input output = true → Refines input output) ∧
    -- the wrapper never emits an output that does not refine its input …
    (∀ {E : Source.Env} {returns : List Source.STy} {M l u : Bool} {srcΓ : Source.RCtx}
      {C : Contract} {Γ : Ctx} (producer : Input E returns M l u srcΓ C Γ → Option (Blk C Γ))
      (input : Input E returns M l u srcΓ C Γ) (output : Blk C Γ),
      validated V producer input = some output → Refines input output) ∧
    -- … and refuses a rejected proposal
    (∀ {E : Source.Env} {returns : List Source.STy} {M l u : Bool} {srcΓ : Source.RCtx}
      {C : Contract} {Γ : Ctx} (producer : Input E returns M l u srcΓ C Γ → Option (Blk C Γ))
      (input : Input E returns M l u srcΓ C Γ) (output : Blk C Γ),
      producer input = some output → V.validate input output = false →
        validated V producer input = none) ∧
    -- not the trivial refuser: the actual producer samples are accepted
    (∀ E : Source.Env, Samples.Accepted V E)

end Solidity.Goals
