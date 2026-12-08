import Solidity.Source.Machine
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Values

/-! Experimental typed local and parameter spines with exact original-Source compatibility laws. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
inductive SLocals (D : Source.Layout) : Source.RCtx → Type where
  | nil : SLocals D []
  | cons {τ Γ} : SVal D τ → SLocals D Γ → SLocals D (τ :: Γ)

inductive SVals (D : Source.Layout) : List Source.STy → Type where
  | nil : SVals D []
  | cons {τ τs} : SVal D τ → SVals D τs → SVals D (τ :: τs)

def embedLocals : Source.Locals D Γ → SLocals D Γ
  | .nil => .nil
  | .cons v l => .cons (embed v) (embedLocals l)

def projectLocals : SLocals D Γ → Option (Source.Locals D Γ)
  | .nil => some .nil
  | .cons v l => do
      let v ← project v
      let l ← projectLocals l
      pure (.cons v l)

def embedVals : Source.Vals D τs → SVals D τs
  | .nil => .nil
  | .cons v vs => .cons (embed v) (embedVals vs)

def projectVals : SVals D τs → Option (Source.Vals D τs)
  | .nil => some .nil
  | .cons v vs => do
      let v ← project v
      let vs ← projectVals vs
      pure (.cons v vs)

namespace SLocals
def get : {Γ : Source.RCtx} → {τ : Source.STy} →
    SLocals D Γ → Source.Idx Γ τ → SVal D τ
  | _, _, .cons v _, .here => v
  | _, _, .cons _ l, .there i => get l i

def set : {Γ : Source.RCtx} → {τ : Source.STy} →
    SLocals D Γ → Source.Idx Γ τ → SVal D τ → SLocals D Γ
  | _, _, .cons _ l, .here, v => .cons v l
  | _, _, .cons x l, .there i, v => .cons x (set l i v)

def drop : (k : Nat) → {Γ : Source.RCtx} → SLocals D Γ → SLocals D (Γ.drop k)
  | 0, _, l => l
  | _ + 1, _, .nil => .nil
  | k + 1, _, .cons _ l => drop k l

def restore {Γ' : Source.RCtx} (l : SLocals D Γ') (Γ : Source.RCtx) :
    Source.R (SLocals D Γ) :=
  if h : Γ'.drop (Γ'.length - Γ.length) = Γ then
    .ok (h ▸ drop (Γ'.length - Γ.length) l)
  else Source.stuck "scope"
end SLocals

def SVals.onto : {τs : List Source.STy} → SVals D τs → {Γ : Source.RCtx} →
    SLocals D Γ → SLocals D (τs.reverseAux Γ)
  | _, .nil, _, l => l
  | _, .cons v vs, _, l => vs.onto (.cons v l)

theorem projectLocals_embedLocals (l : Source.Locals D Γ) :
    projectLocals (embedLocals l) = some l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp only [embedLocals, projectLocals, project_embed, ih,
      bind, Option.bind, pure, Pure.pure]

theorem projectVals_embedVals (vs : Source.Vals D τs) :
    projectVals (embedVals vs) = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [embedVals, projectVals, project_embed, ih,
      bind, Option.bind, pure, Pure.pure]

theorem get_embedLocals (l : Source.Locals D Γ) (i : Source.Idx Γ τ) :
    SLocals.get (embedLocals l) i = embed (l.get i) := by
  induction i with
  | here => cases l; rfl
  | there i ih => cases l with | cons v l => exact ih l

theorem set_embedLocals (l : Source.Locals D Γ) (i : Source.Idx Γ τ)
    (v : Source.Val D τ) :
    SLocals.set (embedLocals l) i (embed v) = embedLocals (l.set i v) := by
  induction i with
  | here => cases l; rfl
  | there i ih => cases l with
    | cons x l => exact congrArg (SLocals.cons (embed x)) (ih l v)

theorem drop_embedLocals (k : Nat) (l : Source.Locals D Γ) :
    SLocals.drop k (embedLocals l) = embedLocals (l.drop k) := by
  induction k generalizing Γ with
  | zero => rfl
  | succ k ih => cases l with
    | nil => rfl
    | cons v l => exact ih l

theorem embedLocals_cast {Γ Δ : Source.RCtx} (h : Γ = Δ) (l : Source.Locals D Γ) :
    embedLocals (h ▸ l) = h ▸ embedLocals l := by
  cases h
  rfl

theorem restore_embedLocals (l : Source.Locals D Γ') (Γ : Source.RCtx) :
    SLocals.restore (embedLocals l) Γ = (l.restore Γ).map embedLocals := by
  unfold SLocals.restore Source.Locals.restore
  split
  · rename_i h
    rw [drop_embedLocals]
    exact congrArg Except.ok (embedLocals_cast h (l.drop _)).symm
  · rfl

theorem onto_embedVals (vs : Source.Vals D τs) (l : Source.Locals D Γ) :
    (embedVals vs).onto (embedLocals l) = embedLocals (vs.onto l) := by
  induction vs generalizing Γ with
  | nil => rfl
  | cons v vs ih => exact ih (.cons v l)

theorem get_set (l : SLocals D Γ) (i : Source.Idx Γ τ) (v : SVal D τ) :
    SLocals.get (SLocals.set l i v) i = v := by
  induction i with
  | here => cases l; rfl
  | there i ih => cases l with | cons x l => exact ih l v


end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
