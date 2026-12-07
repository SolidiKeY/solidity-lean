import Solidity.Source.ModelWidthV2
import Solidity.Source.Machine

/-!
Review prototype, not a frozen consumer interface.

Indices retain the new type, including width metadata. Erased Source indices
alone would allow a uint7 local to be relabelled uint8. Legacy expressions
are embedded only in wholly legacy contexts: arbitrary effectful Source
expressions over erased model contexts would bypass the new typing boundary.
No evaluator, producer coverage, or mode-compatibility result is claimed here.
-/
namespace Solidity.Source.ModelWidthV2

abbrev Ctx := List Ty

def eraseCtx (Γ : Ctx) : Source.RCtx := Γ.map Ty.erase

/-- The selected slot retains its exact model type, before erasure. -/
inductive Idx : Ctx → Ty → Type where
  | here {Γ : Ctx} {τ : Ty} : Idx (τ :: Γ) τ
  | there {Γ : Ctx} {σ τ : Ty} : Idx Γ τ → Idx (σ :: Γ) τ

/-- Erasure is one-way; no inverse from an erased index is supplied. -/
def Idx.erase {Γ : Ctx} {τ : Ty} : Idx Γ τ → Source.Idx (eraseCtx Γ) τ.erase
  | .here => .here
  | .there i => .there i.erase

/-- Intrinsic review prototype with explicit legacy integer embedding.
The context index prevents legacy effects from accessing model-width slots
through a width-forgetting cast. Model assignments use the exact new index. -/
inductive Expr (E : Source.Env) : Ctx → Ty → Type where
  | legacy {Γ : Source.RCtx} {τ : Source.STy} (e : Source.RExpr E Γ τ) :
      Expr E (Γ.map Ty.source) (.source τ)
  | local {Γ : Ctx} {τ : Ty} (i : Idx Γ τ) : Expr E Γ τ
  | integer {Γ : Ctx} {t : Integer} (v : Value E.layout (.integer t)) :
      Expr E Γ (.integer t)
  | fromSourceInteger {Γ : Ctx} {t : Source.IntTy}
      (e : Expr E Γ (.source (.int t))) :
      Expr E Γ (.integer (Integer.ofSource t))
  | binary {Γ : Ctx} {t : Integer} (op : Source.BinOp)
      (a b : Expr E Γ (.integer t)) : Expr E Γ (.integer t)
  | assign {Γ : Ctx} {τ : Ty} (i : Idx Γ τ) (e : Expr E Γ τ) : Expr E Γ τ

/-- Actual intrinsic Source typing enters through its existing resolver.
Evaluation and state transport for this embedding remain separate obligations. -/
def liftTyped {C : Source.Ctx} {e : Source.Syn .expr} {τ : Source.STy}
    (d : Source.Typed C e τ) : Expr C.env (C.tys.map Ty.source) (.source τ) :=
  .legacy d.toR

end Solidity.Source.ModelWidthV2
