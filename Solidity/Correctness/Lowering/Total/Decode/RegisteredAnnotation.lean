import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
/-! Raw provenance retains registered data arguments without child typing or semantic faithfulness. -/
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
  match t with | .node _ _ descendants => descendants i
/-- The total construction records exactly the requested root mode. -/
theorem Tree.checked_decorate (mode : List Nat → Bool) (path : List Nat) (e : RawExpr) :
    (Tree.decorate mode path e).checked = mode path := by rw [Tree.decorate]; rfl
/-- Selecting a child retains its original path and the entire child subtree. -/
theorem Tree.child_decorate (mode : List Nat → Bool) (path : List Nat) (e : RawExpr)
    (i : Fin (children e).length) :
    (Tree.decorate mode path e).child i = Tree.decorate mode (path ++ [i.val]) ((children e)[i]) := by rw [Tree.decorate]; rfl
/-- Preserve both complete trees and the exact result equation of an unchanged producer. -/
def Tree.produce {e} (t : Tree e) (producer : RawExpr → Except String RawExpr) (m : List Nat → Bool) : Except String (Σ out, { ts : Tree e × Tree out // producer e = .ok out }) :=
  match h : producer e with | .error msg => .error msg | .ok out => .ok ⟨out, ⟨(t, Tree.decorate m [] out), rfl⟩⟩
theorem Tree.produce_result {e} (t : Tree e) (producer : RawExpr → Except String RawExpr) (m : List Nat → Bool) :
    (t.produce producer m).map Sigma.fst = producer e := by unfold Tree.produce; generalize h : producer e = result; cases result <;> rfl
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
    (i : Fin args.length) : Tree args[i] := a.provenance.child i
/-- Retain the actual unchanged registered decoder equation. -/
theorem Registered.decode {T R Γ f args τ} (a : Registered T R Γ f args τ) :
    Calls.expr T R (.call f args) = some a.source := by
  simp only [Calls.expr, a.selected, a.spelled]
/-- The unchanged spelling relation includes the selected registered entry. -/
theorem Registered.spelling {T R Γ f args τ} (a : Registered T R Γ f args τ) :
    ExprX T R (.call f args) a.source := .claimed a.selected a.spelled
/-- Exact index bridge; mode placement is supplied separately, never a replacement derivation. -/
def Registered.annotate {T R Γ f args τ} (r : Registered T R Γ f args τ) (m : AnnotatedExpr.Mode) : AnnotatedExpr.Expr Γ.env Γ.tys τ := ⟨r.typed.toR, m⟩
theorem Registered.erase_annotate {T R Γ f args τ} (r : Registered T R Γ f args τ) (m : AnnotatedExpr.Mode) : (r.annotate m).erase = r.typed.toR := rfl
/-- Execute the actual selected spelling and inference, retaining the chosen derivation's equation. -/
def Registered.infer (T : Tables) (R : Registry) (Γ : Source.Ctx) (f : String) (args : List RawExpr) (n : Nat) (mode : List Nat → Bool) : Option (Σ τ, { r : Registered T R Γ f args τ // Typed.inferN n Γ r.source = some ⟨τ, r.typed⟩ }) :=
  match hl : R.lookup f with
  | none => none
  | some entry => match hs : entry.spell args with
    | none => none
    | some source => match hi : Typed.inferN n Γ source with
      | none => none
      | some ⟨τ, d⟩ => some ⟨τ, ⟨⟨entry, hl, source, hs, d, Tree.decorate mode [] (.call f args)⟩, hi⟩⟩
/-- The constructor adds no refusal to selected spelling followed by actual inference. -/
theorem Registered.infer_isSome (T : Tables) (R : Registry) (Γ : Source.Ctx) (f : String) (args : List RawExpr) (n : Nat) (m : List Nat → Bool) :
    (Registered.infer T R Γ f args n m).isSome = (R.lookup f).any (fun c => (c.spell args).any (fun s => (Typed.inferN n Γ s).isSome)) := by
  unfold Registered.infer; repeat' (split <;> simp_all only [Option.any, Option.isSome_none, Option.isSome_some])
end Solidity.Correctness.Lowering.Total.Decode.RegisteredAnnotation
