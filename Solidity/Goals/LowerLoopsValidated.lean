import Solidity.Tools.Goal
import Solidity.Correctness.Lowering.Loops.Correct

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

/-!
## The interface

`Validator` is `Optimizer.Validator` (`validate` with `sound`) made
heterogeneous: input and output have different types, so `validated` falls
back to refusal (`none`), not to the input. The definitions live here, not in
a module of their own, because nothing else uses them yet: a checker proving
this goal was built and measured, then not kept (see the pin).
-/
namespace Solidity.Correctness.Lowering.Validate

open Solidity.Lowering.V07

/-- What the validator reads: a resolved Source statement and its context map. -/
structure Input (E : Source.Env) (returns : List Source.STy) (M l u : Bool)
    (srcΓ : Source.RCtx) (C : Contract) (Γ : Ctx) where
  map : ContextMap srcΓ Γ
  stmt : Source.RStmt E returns M ⟨l, u⟩ srcΓ srcΓ

/-- The output refines the input in the existing lowering relation. -/
def Refines {E : Source.Env} {returns : List Source.STy} {M l u : Bool} {srcΓ : Source.RCtx}
    {C : Contract} {Γ : Ctx} (input : Input E returns M l u srcΓ C Γ) (output : Blk C Γ) : Prop :=
  ∃ (offset : Nat) (embedding : Thin Γ output.1),
    Loops.Endpoint input.stmt offset input.map output.2 embedding

/-- A checker on (input, output) with its soundness: an explicit record of
functions, no typeclass. -/
structure Validator where
  validate : {E : Source.Env} → {returns : List Source.STy} → {M l u : Bool} →
    {srcΓ : Source.RCtx} → {C : Contract} → {Γ : Ctx} →
    Input E returns M l u srcΓ C Γ → Blk C Γ → Bool
  sound : ∀ {E : Source.Env} {returns : List Source.STy} {M l u : Bool} {srcΓ : Source.RCtx}
    {C : Contract} {Γ : Ctx} (input : Input E returns M l u srcΓ C Γ) (output : Blk C Γ),
    validate input output = true → Refines input output

/-- Run a producer and keep its output only when the validator accepts it. -/
def validated (V : Validator) {E : Source.Env} {returns : List Source.STy} {M l u : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (producer : Input E returns M l u srcΓ C Γ → Option (Blk C Γ))
    (input : Input E returns M l u srcΓ C Γ) : Option (Blk C Γ) :=
  match producer input with
  | some output => if V.validate input output then some output else none
  | none => none

end Solidity.Correctness.Lowering.Validate

/-!
# The actual producer samples of the loop family

The seven normal-family samples of `Loops.Correct`: the resolved Source
statement from the actual Source typing, and the quoted output of the actual
`lowerLoops` and intrinsic elaboration (`Checker.IntrinsicProbe`,
`Loops.Capture`). `Samples.Accepted V E` says a validator accepts all seven.
-/
namespace Solidity.Correctness.Lowering.Validate.Samples

open Solidity.Lowering.V07 Loops Loops.Coverage Checker

/-- A sample: input and actual producer output over the probe contexts. -/
abbrev Sample (E : Source.Env) :=
  Input E [] false false false [.bool, .bool] IntrinsicProbe.C IntrinsicProbe.Γ ×
    Blk IntrinsicProbe.C IntrinsicProbe.Γ

def sample (E : Source.Env) (s : Source.RStmt E [] false .body [.bool, .bool] [.bool, .bool])
    (o : Blk IntrinsicProbe.C IntrinsicProbe.Γ) : Sample E :=
  (⟨WhileBreak.mapping, s⟩, o)

/-- `while (i = a) break;`, `for (i = a; ; ) break;`, `for (i = a; ; a = false) break;`,
`while (i = a) { a = false; continue; }`, `do { i = a; break; } while (a);`,
`while (i = a) a = false;`, `do { i = a; continue; } while (false);`. -/
def all (E : Source.Env) : List (Sample E) :=
  [sample E (SourceAssociation.resolved E) IntrinsicProbe.actual.program,
   sample E (forBreakTyping E).toR Capture.forBreak,
   sample E (forBreakUpdateTyping E).toR Capture.forBreakUpdate,
   sample E (whileContinueTyping E).toR Capture.whileContinue,
   sample E (doBreakTyping E).toR Capture.doBreak,
   sample E (whileResetTyping E).toR Capture.whileReset,
   sample E (doContinueTyping E).toR Capture.doContinue]

/-- The validator accepts every sample. -/
def Accepted (V : Validator) (E : Source.Env) : Prop :=
  ∀ s ∈ all E, V.validate s.1 s.2 = true

end Solidity.Correctness.Lowering.Validate.Samples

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
