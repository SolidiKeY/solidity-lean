import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Operations
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference

/-! Unfrozen typed receipt data. Constructors and accessors prove no reachability,
write/check execution, receipt agreement, frame ownership or Source association. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy}

def nativeTy (t : Source.IntTy) : Source.IntTy := native256 t.signed

structure OrdinaryInput (D : Source.Layout) (declared : Source.IntTy) where
  operands : StageOperation D (.int declared)
  lexicalChecked : Bool
  installed : Option OFMode
  panicData : Bool

inductive Placement where
  | afterCapture
  | afterWrite
  deriving DecidableEq

structure NarrowInput (D : Source.Layout) (declared : Source.IntTy)
    (placement : Placement) where
  value : Source.Val D (.int (nativeTy declared))
  ambient : Option OFMode
  panicData : Bool

structure PreparedValue (E : Source.Env) (Γ : Source.RCtx) (τ : Source.STy) where
  origin : LoopExhaustionReference.Origin
  invocation : Nat
  frame : Source.Fr
  original : Source.RExpr E Γ τ
  value : SVal E.layout τ
  arithmetic : Option (Σ t : Source.IntTy, OrdinaryInput E.layout t)

inductive PendingSite (E : Source.Env) (Γ : Source.RCtx) (τ : Source.STy) where
  | write (destination : Source.Loc E.layout Γ τ)
      (operandOld : Option (SVal E.layout τ))
  | capture (syntheticCtx : Source.RCtx) (stored : Source.STy)
      (slot : Source.Idx syntheticCtx stored)

def PendingSite.placement : PendingSite E Γ τ → Placement
  | .write _ _ => .afterWrite
  | .capture _ _ _ => .afterCapture

structure ReachedStage (E : Source.Env) (Γ : Source.RCtx) (τ : Source.STy) where
  prepared : PreparedValue E Γ τ
  site : PendingSite E Γ τ
  checkType : Source.IntTy
  narrow : NarrowInput E.layout checkType site.placement

inductive WriteResult (E : Source.Env) (Γ : Source.RCtx) (τ : Source.STy) where
  | ordinary (value : SVal E.layout τ)
  | numericSelected (value : SVal E.layout τ) (stage : ReachedStage E Γ τ)
  | referenceCopy (value : SVal E.layout τ) (isReference : τ.byRef = true)

/-- Extract only the stored result; run no guard, normalization or conversion. -/
def WriteResult.storedValue : WriteResult E Γ τ → SVal E.layout τ
  | .ordinary value | .numericSelected value _ | .referenceCopy value _ => value

/-- Only the selected numeric constructor retains narrow-stage metadata. -/
def WriteResult.selectedStage : WriteResult E Γ τ → Option (ReachedStage E Γ τ)
  | .ordinary _ | .referenceCopy _ _ => none
  | .numericSelected _ stage => some stage

/-- Ordinary writes require no arithmetic receipt, including Boolean/reference writes. -/
theorem WriteResult.ordinary_fields (value : SVal E.layout τ) :
    (ordinary (Γ := Γ) value).storedValue = value ∧
    (ordinary (Γ := Γ) value).selectedStage = none := ⟨rfl, rfl⟩

/-- This is a type witness and stored value, not proof that copying happened. -/
theorem WriteResult.referenceCopy_fields (value : SVal E.layout τ) (h : τ.byRef = true) :
    (referenceCopy (Γ := Γ) value h).storedValue = value ∧
    (referenceCopy (Γ := Γ) value h).selectedStage = none := ⟨rfl, rfl⟩

/-- The receipt remains distinct from the result; no agreement is assumed or proved. -/
theorem WriteResult.numericSelected_fields (value : SVal E.layout τ)
    (stage : ReachedStage E Γ τ) :
    (numericSelected value stage).storedValue = value ∧
    (numericSelected value stage).selectedStage = some stage := ⟨rfl, rfl⟩

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
