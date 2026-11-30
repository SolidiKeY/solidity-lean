import Solidity.Correctness.Lowering.Total.Decode.Calls
/-!
Raw provenance for the annotation prerequisite of `Solidity.Goals.lowerLoopsCorrect`.
Registered spellings can consume arguments as data, so provenance does not require
Source typing for every raw child. This module does not assert semantic faithfulness.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.RegisteredAnnotation
open Source (Syn STy Typed Ctx)
open CallSpellExt
/-- Immediate raw children, in original order, including arguments hidden by `ExprX.claimed`. -/
abbrev children := RawExpr.parts
/-- Complete structural provenance. Every child has its own mode; data arguments
remain present even when the registered Source spelling never evaluates them. -/
inductive Tree : RawExpr → Type where
  | node (e : RawExpr) (checked : Bool)
      (descendants : (i : Fin (children e).length) → Tree ((children e)[i])) : Tree e
/-- Annotate every raw expression, without decoding or typing its children.
The policy is indexed by the original child path, so siblings may have different modes. -/
def Tree.decorate (mode : List Nat → Bool) (path : List Nat) (e : RawExpr) : Tree e :=
  .node e (mode path) fun i => decorate mode (path ++ [i.val]) ((children e)[i])
termination_by sizeOf e
decreasing_by exact RawExpr.measure_sizeOf.part e _ (List.getElem_mem i.isLt)
/-- The root mode does not determine a child's mode. -/
def Tree.checked {e : RawExpr} : Tree e → Bool
  | .node _ checked _ => checked
/-- Select one original child without traversing its descendants. -/
def Tree.child {e : RawExpr} (t : Tree e) (i : Fin (children e).length) : Tree ((children e)[i]) :=
  match t with
  | .node _ _ descendants => descendants i
/-- The total construction records exactly the requested root mode. -/
theorem Tree.checked_decorate (mode : List Nat → Bool) (path : List Nat) (e : RawExpr) :
    (Tree.decorate mode path e).checked = mode path := by
  rw [Tree.decorate]; rfl
/-- Selecting a child retains its original path and the entire child subtree. -/
theorem Tree.child_decorate (mode : List Nat → Bool) (path : List Nat) (e : RawExpr)
    (i : Fin (children e).length) :
    (Tree.decorate mode path e).child i = Tree.decorate mode (path ++ [i.val]) ((children e)[i]) := by
  rw [Tree.decorate]; rfl
/-- A typed registered root with the exact selected entry and original arguments.
This is provenance, not an evaluation certificate or a global registry premise. -/
structure Registered (T : Tables) (R : Registry) (Γ : Source.Ctx)
    (f : String) (args : List RawExpr) (τ : STy) where
  entry : CallSpelling
  selected : R.lookup f = some entry
  source : Syn .expr
  spelled : entry.spell args = some source
  typed : Typed Γ source τ
  provenance : Tree (.call f args)
/-- Registered decomposition exposes every original argument without asking it to
have a Source type. Consumers separately identify the arguments evaluated by the entry. -/
def Registered.child {T R Γ f args τ} (a : Registered T R Γ f args τ)
    (i : Fin args.length) : Tree args[i] :=
  a.provenance.child i
/-- Retain the actual unchanged registered decoder equation. -/
theorem Registered.decode {T R Γ f args τ} (a : Registered T R Γ f args τ) :
    Calls.expr T R (.call f args) = some a.source := by
  simp only [Calls.expr, a.selected, a.spelled]
/-- The unchanged spelling relation includes the selected registered entry. -/
theorem Registered.spelling {T R Γ f args τ} (a : Registered T R Γ f args τ) :
    ExprX T R (.call f args) a.source := .claimed a.selected a.spelled
end Solidity.Correctness.Lowering.Total.Decode.RegisteredAnnotation
