import Solidity.Correctness.Lowering.Total.OperationOverflowReference.DataRepresentation
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes
import Solidity.Source.Hoare

/-! The field-list constructor layer for `Source.loadFields`. Child correspondence
is a local helper premise, not a restriction on `Request.Succeeds`. Concrete
`loadElem`/`loadMem`, arbitrary pending-state correspondence, and adoption into
`Solidity.Goals.lowerLoopsCorrect` remain with the parent. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.FieldCopy

variable {E : Source.Env} {Γ : Source.RCtx}

/-- The callback returns the complete staged value, including nonprojectable
values. Traversal neither projects nor re-evaluates it. -/
abbrev Child (E : Source.Env) (Γ : Source.RCtx) :=
  Nat → (τ : Source.STy) → Source.SPath → SM E Γ (SVal E.layout τ)

/-- Exactly the constructor's fuel schedule; zero precedes the empty case. -/
def loadFields (child : Child E Γ) : Nat → (τs : List Source.STy) →
    Source.SPath → Nat → SM E Γ (SDataList E.layout τs)
  | 0, _, _, _ => SM.halt (.source .timeout)
  | _ + 1, [], _, _ => pure .nil
  | n + 1, τ :: τs, p, i => do
    let x ← child n τ (p.go (.field i))
    let xs ← loadFields child n τs p (i + 1)
    pure (.cons (.val x) xs)

/-- Full result relation: errors retain their constructor and payload; staged
refusals/assertions cannot be mistaken for ordinary Source halts. -/
def ResultRel (values : α → β → Prop) :
    Except (StageHalt E) α → Source.R β → Prop
  | .ok x, .ok y => values x y
  | .error h, .error e => h = .source e
  | _, _ => False

/-- The caller chooses the state invariant, including any justified frame,
heap and history facts. It must hold on failure as well as success. -/
def Corresponds (states : StageState E Γ → Source.EMState E Γ → Prop)
    (values : α → β → Prop) (staged : SM E Γ α) (source : Source.EM E Γ β) : Prop :=
  ∀ s t, states s t →
    ResultRel values (staged.run s).1 (source.run t).1 ∧
      states (staged.run s).2 (source.run t).2

/-- Compose at the actual reached states using the existing run/bind laws. -/
theorem corresponds_bind
    {states : StageState E Γ → Source.EMState E Γ → Prop}
    {values : α → β → Prop} {results : γ → δ → Prop}
    {m : SM E Γ α} {n : Source.EM E Γ β}
    {k : α → SM E Γ γ} {l : β → Source.EM E Γ δ}
    (first : Corresponds states values m n)
    (next : ∀ x y, values x y → Corresponds states results (k x) (l y)) :
    Corresponds states results (m >>= k) (n >>= l) := by
  intro s t related
  have h := first s t related
  simp only [sm_bind_run, Source.Hoare.run_bind]
  rcases hs : m.run s with ⟨r, s'⟩
  rcases ht : n.run t with ⟨q, t'⟩
  rw [hs, ht] at h
  cases r <;> cases q
  · exact h
  · exact False.elim h.1
  · exact False.elim h.1
  · exact next _ _ h.1 s' t' h.2

/-- Only predecessor-fuel child laws are needed, at every reached related
state. This is the interface for the parent's mutual fuel induction. -/
theorem loadFields_corresponds_below (F : Source.Fr) (child : Child E Γ)
    (states : StageState E Γ → Source.EMState E Γ → Prop) (fuel : Nat)
    (childLaw : ∀ n, n < fuel → ∀ τ p,
      Corresponds states (fun v w => project v = some w)
        (child n τ p) (Source.loadElem F n τ p))
    (τs : List Source.STy) (p : Source.SPath) (i : Nat) :
    Corresponds states (DataListRep E.layout) (loadFields child fuel τs p i)
      (Source.loadFields F fuel τs p i) := by
  induction fuel generalizing τs i with
  | zero =>
    intro s t related
    cases τs <;> exact ⟨rfl, related⟩
  | succ n ih =>
    cases τs with
    | nil =>
      intro s t related
      exact ⟨DataListRep.nil, related⟩
    | cons τ τs =>
      simp only [loadFields, Source.loadFields]
      apply corresponds_bind (childLaw n (Nat.lt_succ_self n) τ (p.go (.field i)))
      intro v w value
      apply corresponds_bind (ih
        (fun k hk => childLaw k (Nat.lt_trans hk (Nat.lt_succ_self n))) τs (i + 1))
      intro xs ys fields s t related
      exact ⟨DataListRep.cons _ _ _ _ (DataRep.value v w value) fields, related⟩

/-- The all-fuel interface is derived from the fuel-local combinator. No horizon
conversion is assumed implicitly; each supplied law targets actual loadElem. -/
theorem loadFields_corresponds (F : Source.Fr) (child : Child E Γ)
    (states : StageState E Γ → Source.EMState E Γ → Prop)
    (childLaw : ∀ n τ p, Corresponds states (fun v w => project v = some w)
      (child n τ p) (Source.loadElem F n τ p))
    (fuel : Nat) (τs : List Source.STy) (p : Source.SPath) (i : Nat) :
    Corresponds states (DataListRep E.layout) (loadFields child fuel τs p i)
      (Source.loadFields F fuel τs p i) :=
  loadFields_corresponds_below F child states fuel (fun n _ => childLaw n) τs p i

/-- An arbitrary callback failure preserves the reached state and payload,
without executing the tail, even for a refusal or assertion. -/
theorem loadFields_child_failure (child : Child E Γ) (n : Nat)
    (τ : Source.STy) (τs : List Source.STy) (p : Source.SPath) (i : Nat)
    (s reached : StageState E Γ) (failure : StageHalt E)
    (h : (child n τ (p.go (.field i))).run s = (.error failure, reached)) :
    (loadFields child (n + 1) (τ :: τs) p i).run s = (.error failure, reached) := by
  exact sm_bind_error _ _ s reached failure h

#print axioms loadFields_corresponds_below
#print axioms loadFields_corresponds
end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.FieldCopy
