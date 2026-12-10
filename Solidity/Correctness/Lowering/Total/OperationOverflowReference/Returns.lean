import Solidity.Source.Eval
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Values

/-! Experimental raw return packaging and tuple extraction, without component conversion or projection. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
/- Return packaging preserves raw forms without projection or conversion. -/

def mkRet : (rs : List Source.STy) → SRVals D rs → SRVal D (Source.STy.ret rs)
  | [_], .cons v .nil => v
  | [], vs => .tuple vs
  | _ :: _ :: _, vs => .tuple vs

def unRet : (rs : List Source.STy) → SRVal D (Source.STy.ret rs) → Source.R (SRVals D rs)
  | [_], v => .ok (.cons v .nil)
  | [], _ => .ok .nil
  | _ :: _ :: _, .tuple vs => .ok vs
  | _ :: _ :: _, _ => Source.stuck "return tuple"

theorem mkRet_embedRs (rs : List Source.STy) (vs : Source.RVals D rs) :
    mkRet rs (embedRs vs) = embedR (Source.mkRet rs vs) := by
  cases rs with
  | nil => cases vs; rfl
  | cons τ rs => cases rs with
    | nil => cases vs with | cons v vs => cases vs; rfl
    | cons σ rs => rfl

theorem unRet_embedR (rs : List Source.STy) (v : Source.RVal D (Source.STy.ret rs)) :
    unRet rs (embedR v) = (Source.unRet rs v).map embedRs := by
  cases rs with
  | nil => rfl
  | cons τ rs => cases rs with
    | nil => rfl
    | cons σ rs => cases v <;> rfl

theorem unRet_mkRet (rs : List Source.STy) (vs : SRVals D rs) :
    unRet rs (mkRet rs vs) = .ok vs := by
  cases rs with
  | nil => cases vs; rfl
  | cons τ rs => cases rs with
    | nil => cases vs with | cons v vs => cases vs; rfl
    | cons σ rs => rfl

/-- Extract a raw tuple without inspecting or converting its components. -/
def SRVal.untuple : SRVal D (.tuple τs) → Source.R (SRVals D τs)
  | .tuple vs => .ok vs
  | _ => Source.stuck "not a tuple"

theorem untuple_embedR (v : Source.RVal D (.tuple τs)) :
    SRVal.untuple (embedR v) = (Source.RVal.untuple v).map embedRs := by
  cases v <;> rfl


end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
