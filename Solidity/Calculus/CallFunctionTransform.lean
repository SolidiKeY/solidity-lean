import Solidity.Calculus.CallFunctionEmit

/-! # Intrinsic context-preserving shared-leaf transformation
The recognition witness is indexed by the actual update. Its constructor
refines the target context, so the old post never passes through an untyped
representation or a guessed cast. Existing updates and calculus stay intact.
-/
namespace Solidity.CallFunctionTransform
variable {C : Contract} {Γ : Ctx}

/-- Evidence for precisely the existing single UInt result assignment. -/
inductive Single (C : Contract) (Γ : Ctx) : {Δ : Ctx} → Upd C Γ Δ → Type where
  | local (target : Idx Γ (.val .uint)) (out : Tm C Γ (.val .uint)) :
      Single C Γ (Upd.nil.snoc (.local target (.val out)))

/-- Indexed recognition by constructor recursors. No context comparison or
untyped intermediate term is used; all other update shapes refuse. -/
def classify? : {Δ : Ctx} → (U : Upd C Γ Δ) → Option (Single C Γ U) := by
  intro Δ U
  cases U with
  | nil => exact none
  | decl U x r => exact none
  | pop U h => exact none
  | drop U h => exact none
  | snoc V e =>
    cases V with
    | snoc U e' => exact none
    | decl U x r => exact none
    | pop U h => exact none
    | drop U h => exact none
    | nil =>
      cases e with
      | storage s => exact none
      | memory m => exact none
      | selfBalance op a => exact none
      | net r op a => exact none
      | pay r a => exact none
      | netMt r a => exact none
      | setBalance a => exact none
      | «local» target r =>
        cases r with
        | path p => exact none
        | unset => exact none
        | mref i => exact none
        | store s => exact none
        | saveNet => exact none
        | saveNetMt => exact none
        | zint t => exact none
        | @val p out =>
          cases p with
          | bool => exact none
          | int => exact none
          | uint => exact (some (.local target out))

/-- The recognized context is refined by the witness, not guessed. -/
def update (m : Modality) {Δ : Ctx} (U : Upd C Γ Δ) (φ : Fml C Δ) : Fml C Γ :=
  match classify? U with
  | none => .upd m U φ
  | some w =>
    Single.casesOn (motive := fun {Δ} _ _ => Fml C Δ → Fml C Γ) w
      (fun target out φ => CallFunctionEmit.replace m target out φ) φ

/-- Replacement is exact at all typed states for both modalities, including
refused shapes and arbitrary continuations in their actual output context. -/
theorem holds_update (m : Modality) {Δ : Ctx} (U : Upd C Γ Δ)
    (φ : Fml C Δ) (σ : State C Γ) :
    holds σ (update m U φ) ↔ holds σ (.upd m U φ) := by
  unfold update
  split
  · rfl
  · rename_i w hw
    cases w
    exact CallFunctionEmit.holds_replace m _ _ φ σ

def transformM : {Γ : Ctx} → Fml C Γ → Fml C Γ
  | _, φ => Fml.casesOn (motive := fun Γ _ => Fml C Γ) φ
    .tt
    (fun a b => .eq a b)
    (fun s => .wellFormed s)
    (fun φ => .not (transformM φ))
    (fun φ ψ => .and (transformM φ) (transformM ψ))
    (fun φ ψ => .imp (transformM φ) (transformM ψ))
    (fun m U φ => update m U (transformM φ))
    (fun m P κ φ => .modal m P κ (transformM φ))
    (fun φ => .havoc (transformM φ))
    (fun x p φ => .all x p (transformM φ))
    (fun m x t φ => .bind m x t (transformM φ))
    (fun xs φ => .anon xs (transformM φ))
    (fun x R φ => .allocAll x R (transformM φ))
    (fun φ => .grow (transformM φ))
  termination_by structural _ φ => φ

/-- Complete symbolic-leaf pass by the intrinsic formula recursor. -/
@[implemented_by transformM]
def transform {Γ : Ctx} (φ : Fml C Γ) : Fml C Γ :=
  Fml.rec (motive := fun Γ _ => Fml C Γ)
    .tt
    (fun a b => .eq a b)
    (fun s => .wellFormed s)
    (fun _ ih => .not ih)
    (fun _ _ ihφ ihψ => .and ihφ ihψ)
    (fun _ _ ihφ ihψ => .imp ihφ ihψ)
    (fun m U _ ih => update m U ih)
    (fun m P κ _ ih => .modal m P κ ih)
    (fun _ ih => .havoc ih)
    (fun x p _ ih => .all x p ih)
    (fun m x t _ ih => .bind m x t ih)
    (fun xs _ ih => .anon xs ih)
    (fun x R _ ih => .allocAll x R ih)
    (fun _ ih => .grow ih) φ

theorem holds_transform {Γ : Ctx} (φ : Fml C Γ) :
    ∀ σ : State C Γ, holds σ (transform φ) ↔ holds σ φ := by
  induction φ with
  | tt => intro σ; rfl
  | eq a b => intro σ; rfl
  | wellFormed s => intro σ; rfl
  | not φ ih => intro σ; exact not_congr (ih σ)
  | and φ ψ ihφ ihψ => intro σ; exact and_congr (ihφ σ) (ihψ σ)
  | imp φ ψ ihφ ihψ => intro σ; exact imp_congr (ihφ σ) (ihψ σ)
  | upd m U φ ih =>
    intro σ
    change holds σ (update m U (transform φ)) ↔ holds σ (.upd m U φ)
    apply (holds_update m U (transform φ) σ).trans
    exact ⟨fun hp => Upd.afterT_imp hp (fun τ hτ => (ih τ).mp hτ),
      fun hq => Upd.afterT_imp hq (fun τ hτ => (ih τ).mpr hτ)⟩
  | modal m P κ φ ih =>
    intro σ
    exact Modality.afterRunTR_congr_iff m _ _ _ ih
  | havoc φ ih =>
    intro σ
    exact forall_congr' (fun _ => forall_congr' (fun _ => forall_congr' (fun _ => ih _)))
  | all x p φ ih => intro σ; exact forall_congr' (fun _ => ih _)
  | bind m x t φ ih => intro σ; exact forall_congr' (fun _ => ih _)
  | anon xs φ ih => intro σ; exact forall_congr' (fun _ => ih _)
  | allocAll x R φ ih => intro σ; exact forall_congr' (fun _ => ih _)
  | grow φ ih => intro σ; exact forall_congr' (fun _ => imp_congr Iff.rfl (ih _))

theorem valid_iff (φ : Fml C []) : (transform φ).Valid ↔ φ.Valid :=
  forall_congr' (fun σ => holds_transform φ σ)

end Solidity.CallFunctionTransform
