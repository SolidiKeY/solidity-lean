import Solidity.Calculus.CallFunctionSearch

/-! # Size-checked emission of complete shared call leaves
Selection alone is not emission: the actual complete candidate must shrink
the old assignment leaf and respect the retained output cap. This module
does not yet alter the default closer or its ordinary fallback path.
-/
namespace Solidity.CallFunctionEmit
open CallFunctionPlan CallFunctionSearch
variable {C : Contract} {Γ : Ctx}

/-- Internal complete emitted-leaf cap, not a user option or semantic premise. -/
def outputCap : Nat := 512

def tableName : Var := .fresh "callTable" 0
def inputName : Var := .fresh "callInput" 0
def resultName : Var := .fresh "callResult" 0

/-- The actual original leaf being replaced, with its original post untouched. -/
def original (m : Modality) (target : Idx Γ (.val .uint))
    (out : Tm C Γ (.val .uint)) (φ : Fml C Γ) : Fml C Γ :=
  .upd m (Upd.nil.snoc (.local target (.val out))) φ

structure Emission (m : Modality) (target : Idx Γ (.val .uint))
    (out : Tm C Γ (.val .uint)) (φ : Fml C Γ) where
  plan : Plan out
  smaller : (plan.leaf m tableName inputName resultName target φ).tmSize <
    (original m target out φ).tmSize
  capped : (plan.leaf m tableName inputName resultName target φ).tmSize ≤ outputCap

/-- Produce only an actual smaller complete leaf, never a size-only placeholder. -/
def emit? (m : Modality) (target : Idx Γ (.val .uint))
    (out : Tm C Γ (.val .uint)) (φ : Fml C Γ) : Option (Emission m target out φ) := do
  let plan ← search? out
  let candidate := plan.leaf m tableName inputName resultName target φ
  if hs : candidate.tmSize < (original m target out φ).tmSize then
    if hc : candidate.tmSize ≤ outputCap then some ⟨plan, hs, hc⟩ else none
  else none

/-- The complete emitted intrinsic formula, including all fresh logical locals. -/
def Emission.formula {m : Modality} {target : Idx Γ (.val .uint)}
    {out : Tm C Γ (.val .uint)} {φ : Fml C Γ} (e : Emission m target out φ) : Fml C Γ :=
  e.plan.leaf m tableName inputName resultName target φ

/-- Actual emission preserves every old-context observation, including program
modalities, ordinary failure and both original box/diamond verdicts. -/
theorem Emission.holds {m : Modality} {target : Idx Γ (.val .uint)}
    {out : Tm C Γ (.val .uint)} {φ : Fml C Γ} (e : Emission m target out φ) (σ : State C Γ) :
    holds σ e.formula ↔ holds σ (original m target out φ) :=
  e.plan.holds m tableName inputName resultName target φ σ

def replace (m : Modality) (target : Idx Γ (.val .uint))
    (out : Tm C Γ (.val .uint)) (φ : Fml C Γ) : Fml C Γ :=
  match emit? m target out φ with
  | some e => e.formula
  | none => original m target out φ

theorem holds_replace (m : Modality) (target : Idx Γ (.val .uint))
    (out : Tm C Γ (.val .uint)) (φ : Fml C Γ) (σ : State C Γ) :
    holds σ (replace m target out φ) ↔ holds σ (original m target out φ) := by
  unfold replace
  split
  · rename_i e he
    exact e.holds σ
  · rfl


end Solidity.CallFunctionEmit
