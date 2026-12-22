import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.UpdRuleScoped

/-!
# A walk whose leaves are closed past `sol_prove`'s work bound, or at a cut

An empty push recycles the slot past the live end as it is, so
`delete a; a.push(); assert(a[0] == 0);` holds only where the `delete` cleared
that slot: where `a` was long enough before it.  The pushes that make it so are
in the leaf's update history, which `sol_prove`'s closer refuses to read past
`LFml.boundsOk`, a bound on its work and no premise of its soundness
(`LFml.decideMem_valid`).

`Proves.of_walkCut` runs the same walk (`Seq.run`), both branches of every split
walked, and closes each leaf by `LFml.decideMem` alone, without that bound.
Where reading the whole history costs too much, a leaf is cut (KeY's `cut`)
behind its first `n` premises and updates at a formula `χ`: the first part
proves `χ`, such as `3 <= a.length` before the `delete`, and the rest is proved
from `χ` alone.
-/

namespace Solidity

open Solidity (Modality RuleSet)
open Decide

variable {C : Contract}

/-- The leaf `φ` closed by `LFml.decideMem`, without `LFml.boundsOk`. -/
def Fml.closes (φ : Fml C []) : Bool :=
  match φ.toLS true SymS.init with
  | some l => l.decideMem
  | none => false

theorem Fml.closes_valid {φ : Fml C []} (h : φ.closes = true) : Fml.Valid φ := by
  unfold Fml.closes at h
  split at h
  · exact Fml.Valid.of_toLS ‹_› (LFml.decideMem_valid h)
  · cases h

/-- `φ` cut at `χ` behind its first `n` premises and updates, none of which
leaves a local in scope: the front with `χ` after it, and what is behind it. -/
def Fml.cutAt (χ : Fml C []) : Nat → Fml C [] → Option (Fml C [] × Fml C [])
  | 0, φ => some (χ, φ)
  | n + 1, .imp a φ => (Fml.cutAt χ n φ).map fun p => (.imp a p.1, p.2)
  | n + 1, @Fml.upd _ _ [] m U φ => (Fml.cutAt χ n φ).map fun p => (.upd m U p.1, p.2)
  | _ + 1, _ => none

/-- **The cut**: `φ` holds where the front gives `χ` and `χ` gives the rest. -/
theorem Fml.cutAt_holds {χ : Fml C []} : (n : Nat) → {φ : Fml C []} → {p : Fml C [] × Fml C []} →
    Fml.cutAt χ n φ = some p → (∀ τ, holds τ χ → holds τ p.2) →
    ∀ σ : State C [], holds σ p.1 → holds σ φ
  | 0, _, _, h, hr, σ, hσ => by cases h; exact hr σ hσ
  | n + 1, φ, p, h, hr, σ, hσ => by
    unfold Fml.cutAt at h
    split at h
    · cases ‹_ + 1 = 0›
    · cases ‹n + 1 = _›
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      exact fun ha => Fml.cutAt_holds n hq hr σ (hσ ha)
    · cases ‹n + 1 = _›
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      exact holds_upd_mono (fun τ => Fml.cutAt_holds n hq hr τ) σ hσ
    · cases h

/-- The leaf `φ` closed at the cut `c`, or whole where there is none. -/
def Fml.closesCut (c : Option (Nat × Fml C [])) (φ : Fml C []) : Bool :=
  match c with
  | none => φ.closes
  | some (n, χ) => match Fml.cutAt χ n φ with
    | some p => p.1.closes && (Fml.imp χ p.2).closes
    | none => false

theorem Fml.closesCut_valid {c : Option (Nat × Fml C [])} {φ : Fml C []}
    (h : φ.closesCut c = true) : Fml.Valid φ := by
  unfold Fml.closesCut at h
  split at h
  · exact Fml.closes_valid h
  · split at h
    · obtain ⟨h₁, h₂⟩ := Bool.and_eq_true _ _ ▸ h
      exact fun σ => Fml.cutAt_holds _ ‹_› (Fml.closes_valid h₂) σ (Fml.closes_valid h₁ σ)
    · cases h

namespace Seq

/-- A leaf of the walk, closed at the cut `c` or not taken. -/
def leafCut (c : Option (Nat × Fml C [])) {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) :
    Option (List Empty) :=
  if (H.wrap φ).modalFree && (H.wrap φ).closesCut c then some [] else none

/-- The strategy closes `⊢ φ` within `steps` steps, its leaves by `leafCut c`. -/
def walkCut (steps : Nat) (c : Option (Nat × Fml C [])) (φ : Fml C []) : Bool :=
  (run .all (leafCut c) (fun _ _ => false) steps .nil φ steps).isSome

end Seq

/-- **A walk whose leaves the unbounded closer closes is a derivation.** -/
theorem Proves.of_walkCut (steps : Nat) (c : Option (Nat × Fml C [])) {φ : Fml C []}
    (h : Seq.walkCut steps c φ = true) : Proves C .all [] .nil φ := by
  obtain ⟨⟨ls, b⟩, hr⟩ := Option.isSome_iff_exists.1 h
  refine Seq.run_sound (P := fun _ : Empty => True) ?_ ?_ _ .nil φ _ ls b hr fun _ _ => trivial
  · intro Γ H φ ls h _
    unfold Seq.leafCut at h
    split at h
    · rename_i hc
      obtain ⟨hm, hc⟩ := Bool.and_eq_true _ _ ▸ hc
      exact .closeValid (Fml.closesCut_valid hc) hm
    · cases h
  · intro _ _ _ h
    cases h

end Solidity
