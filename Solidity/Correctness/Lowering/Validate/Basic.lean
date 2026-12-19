import Solidity.Correctness.Lowering.Loops.Family

/-!
# Translation validation for loop lowering: the interface

The shape of `Optimizer.Validator` (`Solidity/Optimizer/Pass.lean`: `validate`
with `sound`, and `validated` falling back), made heterogeneous: the input is a
resolved Source statement with its context map, the output an intrinsic block.
The relation is the existing loop-lowering endpoint (`Loops.Endpoint`): the
output refines the input when, from every aligned Source/target pair, Source
reaches a normal outcome at some horizon offset and the output runs to a state
whose caller locals are related and whose globals are unchanged.

Since input and output have different types, the fallback of `validated` is
refusal (`none`), not the input: a rejected proposal is never emitted.

The producer is any function; the actual one (`lowerLoops` then `elabStmtsP`)
is an opaque `partial` recursion over raw syntax and stays outside the trust
boundary. No raw-to-resolved function exists, so the input is the resolved
statement, not the raw syntax.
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

/-- Whatever the producer, an emitted output refines its input. -/
theorem validated_sound (V : Validator) {E : Source.Env} {returns : List Source.STy}
    {M l u : Bool} {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (producer : Input E returns M l u srcΓ C Γ → Option (Blk C Γ))
    (input : Input E returns M l u srcΓ C Γ) (output : Blk C Γ)
    (emitted : validated V producer input = some output) : Refines input output := by
  unfold validated at emitted
  split at emitted
  · split at emitted
    · cases emitted; exact V.sound _ _ ‹_›
    · cases emitted
  · cases emitted

/-- A rejected proposal is refused, never emitted. -/
theorem validated_of_rejected (V : Validator) {E : Source.Env} {returns : List Source.STy}
    {M l u : Bool} {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx}
    (producer : Input E returns M l u srcΓ C Γ → Option (Blk C Γ))
    (input : Input E returns M l u srcΓ C Γ) (output : Blk C Γ)
    (proposed : producer input = some output) (rejected : V.validate input output = false) :
    validated V producer input = none := by
  simp [validated, proposed, rejected]

end Solidity.Correctness.Lowering.Validate
