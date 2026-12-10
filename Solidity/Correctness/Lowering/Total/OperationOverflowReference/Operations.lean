import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Values
import Solidity.Source.Hoare

/-! Evaluated-operand data and original Source compatibility only. No staged
arithmetic evaluator, annotation association or production observation law. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {D : Source.Layout} {t : Source.STy} {E : Source.Env} {Γ : Source.RCtx}

inductive Operation (D : Source.Layout) : Source.STy → Type where
  | binary {t} : Source.BinOp → Source.Val D t → Source.Val D t → Operation D t
  | unary {t} : Source.PrefixOp → Source.Val D t → Operation D t
  | bump {t} : Bool → Source.Val D t → Operation D t
  | shift {t} : Source.BinOp → Nat → Source.Val D t → Operation D t

/-- Run the unchanged original-value helper on retained operands. -/
def Operation.source (checked : Bool) : Operation D t → Source.R (Source.Val D t)
  | .binary op a b => Source.binVal checked op a b
  | .unary op a => Source.unaryVal checked op a
  | .bump inc a => Source.incDecVal checked inc a
  | .shift op k a => Source.shiftVal checked op k a

inductive StageOperation (D : Source.Layout) : Source.STy → Type where
  | binary {t} : Source.BinOp → SVal D t → SVal D t → StageOperation D t
  | unary {t} : Source.PrefixOp → SVal D t → StageOperation D t
  | bump {t} : Bool → SVal D t → StageOperation D t
  | shift {t} : Source.BinOp → Nat → SVal D t → StageOperation D t

def Operation.embed : Operation D t → StageOperation D t
  | .binary op a b => .binary op (Candidate.embed a) (Candidate.embed b)
  | .unary op a => .unary op (Candidate.embed a)
  | .bump inc a => .bump inc (Candidate.embed a)
  | .shift op k a => .shift op k (Candidate.embed a)

/-- Diagnostic projection only; pending operands must not execute through it. -/
def StageOperation.project : StageOperation D t → Option (Operation D t)
  | .binary op a b => do
      let a ← Candidate.project a
      let b ← Candidate.project b
      pure (.binary op a b)
  | .unary op a => (Candidate.project a).map (.unary op)
  | .bump inc a => (Candidate.project a).map (.bump inc)
  | .shift op k a => (Candidate.project a).map (.shift op k)

/-- Embedding retains operand order, operator spelling and shift amount exactly. -/
theorem Operation.project_embed (op : Operation D t) :
    op.embed.project = some op := by
  cases op <;> simp only [Operation.embed, StageOperation.project, Candidate.project_embed,
    Option.map_some, bind, Option.bind, pure, Pure.pure]

/-- Lifting this pure compatibility leaf preserves complete state, on success
and failure alike. This is not a recursive expression execution law. -/
theorem Operation.source_lift (checked : Bool) (op : Operation E.layout t)
    (s : Source.EMState E Γ) :
    (Source.EM.lift (op.source checked)).run s = (op.source checked, s) := by
  cases h : op.source checked <;> rfl

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
