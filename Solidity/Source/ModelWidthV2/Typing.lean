import Solidity.Source.ModelWidthV2
import Solidity.Source.Machine

/-!
Review prototype, not a frozen consumer interface.

Indices retain the new type, including width metadata. Erased Source indices
alone would allow a uint7 local to be relabelled uint8. Legacy expressions
are embedded only in wholly legacy contexts: arbitrary effectful Source
expressions over erased model contexts would bypass the new typing boundary.
Carrier evaluation lives in Evaluation; producer coverage and model-mode
compatibility remain separate obligations.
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

/-- Integer-result operations, separate from comparisons and amount operations. -/
inductive IntegerOp where
  | add | sub | mul | div | mod | bitAnd | bitOr | bitXor

def IntegerOp.toSource : IntegerOp → Source.BinOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod
  | .bitAnd => .bitAnd | .bitOr => .bitOr | .bitXor => .bitXor

inductive Comparison where
  | lt | gt | le | ge | eq | ne

def Comparison.toSource : Comparison → Source.BinOp
  | .lt => .lt | .gt => .gt | .le => .le | .ge => .ge | .eq => .eq | .ne => .ne

inductive Shift where
  | shl | sar | shr

def Shift.toSource : Shift → Source.BinOp
  | .shl => .shl | .sar => .sar | .shr => .shr

inductive Logical where
  | and | or
  deriving DecidableEq

/-- Resolved native operations; this is not a new Source front-end typing rule. -/
inductive IntegerUnary where
  | neg | bitNot

def IntegerUnary.toSource : IntegerUnary → Source.PrefixOp
  | .neg => .neg | .bitNot => .bitNot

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
  | binary {Γ : Ctx} {t : Integer} (op : IntegerOp)
      (a b : Expr E Γ (.integer t)) : Expr E Γ (.integer t)
  | boolean {Γ : Ctx} (b : Bool) : Expr E Γ (.source .bool)
  | compare {Γ : Ctx} {t : Integer} (op : Comparison)
      (a b : Expr E Γ (.integer t)) : Expr E Γ (.source .bool)
  | logical {Γ : Ctx} (op : Logical)
      (a b : Expr E Γ (.source .bool)) : Expr E Γ (.source .bool)
  | shift {Γ : Ctx} {t : Integer} {σ : Ty} (op : Shift)
      (a : Expr E Γ (.integer t)) (b : Expr E Γ σ)
      (amount : σ.erase.isAmount = true) : Expr E Γ (.integer t)
  | power {Γ : Ctx} {t : Integer} {σ : Ty}
      (a : Expr E Γ (.integer t)) (b : Expr E Γ σ)
      (amount : σ.erase.isAmount = true) : Expr E Γ (.integer t)
  | unary {Γ : Ctx} {t : Integer} (op : IntegerUnary)
      (a : Expr E Γ (.integer t)) : Expr E Γ (.integer t)
  /-- Full-carrier sign conversion; metadata width is retained, not narrowed. -/
  | carrierSign {Γ : Ctx} {t : Integer} (signed : Bool)
      (a : Expr E Γ (.integer t)) : Expr E Γ (.integer ⟨signed, t.bits⟩)
  | assign {Γ : Ctx} {τ : Ty} (i : Idx Γ τ) (e : Expr E Γ τ) : Expr E Γ τ

/-- Actual intrinsic Source typing enters through its existing resolver.
Evaluation and state transport for this embedding remain separate obligations. -/
def liftTyped {C : Source.Ctx} {e : Source.Syn .expr} {τ : Source.STy}
    (d : Source.Typed C e τ) : Expr C.env (C.tys.map Ty.source) (.source τ) :=
  .legacy d.toR

end Solidity.Source.ModelWidthV2
