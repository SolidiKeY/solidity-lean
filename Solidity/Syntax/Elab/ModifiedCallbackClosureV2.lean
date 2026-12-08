import Solidity.Syntax.Elab.MeasureV2

/-!
Closing infrastructure for callbacks whose recursive sites carry descent proofs.
The body receives only calls below its current entry and reader. No synthetic
failure is inserted at an inaccessible call. A concrete functional must still
supply this body and prove its whole-action correspondence; this module does
not establish that correspondence for the modified public elaborator.
-/
namespace Solidity.ModifiedCallbackClosureV2

variable {ι : Type} {β : ι → Type} {α : Type}
  [WellFoundedRelation α]

/-- The complete action after supplying the reader, before either state layer. -/
abbrev Action (i : ι) :=
  StateT (ECtx × Nat) (StateT CallMemo (Except String)) (β i)

/-- A recursive body with an explicit descent witness at every callback site.
Readers may change at a site; contexts, counters and memo states stay in the
returned action, rather than being abstracted by a success-only relation. -/
abbrev Body (μ : ι → ElabScope → α) :=
  (i : ι) → (sc : ElabScope) →
    ((j : ι) → (sc' : ElabScope) →
      WellFoundedRelation.rel (μ j sc') (μ i sc) → Action (β := β) j) →
    Action (β := β) i

/-- Run a certified body recursively, with no cutoff or fallback action. -/
def closeAt (μ : ι → ElabScope → α) (body : Body (β := β) μ)
    (i : ι) (sc : ElabScope) : Action (β := β) i :=
  body i sc (fun j sc' _h => closeAt μ body j sc')
termination_by μ i sc

/-- The recursive callback family exposed as full elaborator actions. -/
def close (μ : ι → ElabScope → α) (body : Body (β := β) μ) :
    ElabV2.Knot ι β := fun i sc => closeAt μ body i sc

/-- Apply the same body to a supplied callback family. The proof argument
controls which sites the body can request, and does not change their actions. -/
def applyBody (μ : ι → ElabScope → α) (body : Body (β := β) μ)
    (k : ElabV2.Knot ι β) : ElabV2.Knot ι β :=
  fun i sc => body i sc (fun j sc' _ => (k j).run sc')

/-- The certified body closes unconditionally at the level of entire actions. -/
theorem close_eq (μ : ι → ElabScope → α) (body : Body (β := β) μ) :
    close μ body = applyBody μ body (close μ body) := by
  funext i sc
  change closeAt μ body i sc = _
  rw [closeAt]
  rfl

/-- Transport the recursive equation to an independently defined functional.
Its whole-action representation is a separate, concrete proof obligation. -/
theorem close_eq_of_representation (μ : ι → ElabScope → α)
    (body : Body (β := β) μ) (F : ElabV2.Knot ι β → ElabV2.Knot ι β)
    (represents : ∀ k, applyBody μ body k = F k) :
    close μ body = F (close μ body) :=
  (close_eq μ body).trans (represents (close μ body))

end Solidity.ModifiedCallbackClosureV2
