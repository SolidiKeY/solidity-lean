import Solidity.Source.Machine

/-! Recursive, intrinsically typed Source assumption placement. This module
only defines syntax and erasure; it does not assert an execution correspondence.
The typed guard contract follows reference checkpoint
89ed524c3bf02a95d10e4cc21e094e0ae885a883, LoopExhaustionReference.
Its EXREF-PLACEMENT disposition (H4051) assigns recursive placement here while
retaining reference integration and later freeze/binding review with its owner. -/
namespace Solidity.Source.AssumptionV2

/-- A typed Source guard. Its evaluation may mutate state, enter callees or fail;
execution must distinguish these cases from successfully evaluating to false.
The label is diagnostic, not evidence that the site was reached. -/
structure Guard (E : Env) (Γ : RCtx) where
  label : String
  expression : RExpr E Γ .bool

mutual

/-- Legacy syntax remains available without any admission restriction. Recursive
constructors expose the actual child contexts, including loop-local contexts. -/
inductive Stmt (E : Env) (R : List STy) (M : Bool) : SCtx → RCtx → RCtx → Type where
  | legacy {k Γ Δ} (s : RStmt E R M k Γ Δ) : Stmt E R M k Γ Δ
  | assume {k Γ Δ} (guard : Guard E Γ) (next : Stmt E R M k Γ Δ) : Stmt E R M k Γ Δ
  | block {k Γ Δ} (items : Items E R M k Γ Δ) : Stmt E R M k Γ Γ
  | ifThen {k Γ Δ} (cond : RExpr E Γ .bool) (yes : Stmt E R M k Γ Δ) : Stmt E R M k Γ Γ
  | ifElse {k Γ Δ Θ} (cond : RExpr E Γ .bool) (yes : Stmt E R M k Γ Δ)
      (no : Stmt E R M k Γ Θ) : Stmt E R M k Γ Γ
  | whileLoop {l u Γ Δ} (cond : RExpr E Γ .bool) (body : Stmt E R M ⟨true, u⟩ Γ Δ) :
      Stmt E R M ⟨l, u⟩ Γ Γ
  | doWhile {l u Γ Δ} (body : Stmt E R M ⟨true, u⟩ Γ Δ) (cond : RExpr E Γ .bool) :
      Stmt E R M ⟨l, u⟩ Γ Γ
  | forLoop {l u Γ Δ Θ} (init : Stmt E R M ⟨true, u⟩ Γ Δ) (cond : ROptBool E Δ)
      (post : ROptExpr E Δ) (body : Stmt E R M ⟨true, u⟩ Δ Θ) : Stmt E R M ⟨l, u⟩ Γ Γ
  | tryCall {k Γ Δ Θ dn ps rs} (target : RExpr E Γ (.contract dn))
      (decl : Decl) (sig : decl.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps)
      (ok : Items E R M k (rs.reverseAux Γ) Δ) (bind : Bool)
      (catchBody : Items E R M k (catchCtx bind Γ) Θ) : Stmt E R M k Γ Γ
  | tryLibrary {k Γ Δ Θ ps rs} (decl : Decl) (sig : decl.fnSig E = some (ps, rs))
      (boundary : libraryBoundary ps rs = true) (args : RConvArgs E Γ ps)
      (ok : Items E R M k (rs.reverseAux Γ) Δ)
      (catchBody : Items E R M k (.string .memory :: Γ) Θ) : Stmt E R M k Γ Γ

inductive Items (E : Env) (R : List STy) (M : Bool) : SCtx → RCtx → RCtx → Type where
  | legacy {k Γ Δ} (items : RItems E R M k Γ Δ) : Items E R M k Γ Δ
  | assume {k Γ Δ} (guard : Guard E Γ) (next : Items E R M k Γ Δ) : Items E R M k Γ Δ
  | nil {k Γ} : Items E R M k Γ Γ
  | stmt {k Γ Δ Θ} (first : Stmt E R M k Γ Δ) (rest : Items E R M k Δ Θ) : Items E R M k Γ Θ
  | unchecked {l Γ Δ Θ} (body : Items E R M ⟨l, true⟩ Γ Δ)
      (rest : Items E R M ⟨l, false⟩ Γ Θ) : Items E R M ⟨l, false⟩ Γ Θ

end

mutual

/-- Syntactic erasure only: new guards can mutate state or refuse execution.
The legacy embedding lemmas below do not claim preservation for annotated runs. -/
def Stmt.erase {E R M k Γ Δ} : Stmt E R M k Γ Δ → RStmt E R M k Γ Δ
  | .legacy s => s
  | .assume _ next => next.erase
  | .block items => .block items.erase
  | .ifThen cond yes => .ifThen cond yes.erase
  | .ifElse cond yes no => .ifElse cond yes.erase no.erase
  | .whileLoop cond body => .whileLoop cond body.erase
  | .doWhile body cond => .doWhile body.erase cond
  | .forLoop init cond post body => .forLoop init.erase cond post body.erase
  | .tryCall target decl sig args ok bind catchBody =>
      .tryCall target decl sig args ok.erase bind catchBody.erase
  | .tryLibrary decl sig boundary args ok catchBody =>
      .tryLibrary decl sig boundary args ok.erase catchBody.erase

def Items.erase {E R M k Γ Δ} : Items E R M k Γ Δ → RItems E R M k Γ Δ
  | .legacy items => items
  | .assume _ next => next.erase
  | .nil => .nil
  | .stmt first rest => .stmt first.erase rest.erase
  | .unchecked body rest => .unchecked body.erase rest.erase

end

/-- Exact structural embedding of every legacy statement, including failure paths. -/
theorem Stmt.erase_legacy {E R M k Γ Δ} (s : RStmt E R M k Γ Δ) :
    (Stmt.legacy s).erase = s := rfl

theorem Items.erase_legacy {E R M k Γ Δ} (items : RItems E R M k Γ Δ) :
    (Items.legacy items).erase = items := rfl

/-- A decorated body retains all legacy signature, local and modifier metadata. -/
structure Body {E : Env} (original : RBody E) where
  items : Items E original.rs original.inModifier .body original.locals original.out
  erases : items.erase = original.items

def Body.legacy {E} (body : RBody E) : Body body := ⟨.legacy body.items, rfl⟩

/-- Decorations follow actual declaration/constructor lookup. They do not replace
Source dispatch, modifiers, signatures, initializers or constructor metadata. -/
structure Program {E : Env} (original : Solidity.Source.Program E) where
  body : (decl : Decl) → (b : RBody E) → original.body decl = some b → Body b
  ctor : (name : String) → (b : RBody E) → original.ctor name = some b → Body b

def Program.legacy {E} (original : Solidity.Source.Program E) : Program original where
  body _ b _ := Body.legacy b
  ctor _ b _ := Body.legacy b

/-- Every original program has a decoration, with no execution or admission premise. -/
theorem Program.legacy_exists {E} (original : Solidity.Source.Program E) :
    Nonempty (Program original) := ⟨Program.legacy original⟩

end Solidity.Source.AssumptionV2
