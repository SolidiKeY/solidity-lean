import Solidity.Calculus.SpecPredicates.Capture
import Solidity.Calculus.TermEq

/-!
# Folding, unfolding and rewriting closed predicate calls

* `SpecTaclet`: the rewrites `predUnfold`, `predFold` and `lemmaRewrite`, at
  any position of a specification (`Ctxt`), quantifiers included.
  `FCtxt.fill_congr` carries them to any position of a core formula, so also
  under updates and programs.
* `Form.unfoldAt?`, `Form.foldAt?`: the rewrites as functions, which check
  their input and refuse any other.
-/

namespace Solidity.SpecPred

open Solidity

variable {C : Contract} {Γ Δ Θ : Ctx}

/-! ## Positions -/

/-- A position in a specification: `fill` puts a `Form C Δ` there. -/
inductive Ctxt (C : Contract) (Δ : Ctx) : Ctx → Type where
  | here : Ctxt C Δ Δ
  | not {Γ : Ctx} (K : Ctxt C Δ Γ) : Ctxt C Δ Γ
  | andL {Γ : Ctx} (K : Ctxt C Δ Γ) (ψ : Form C Γ) : Ctxt C Δ Γ
  | andR {Γ : Ctx} (φ : Form C Γ) (K : Ctxt C Δ Γ) : Ctxt C Δ Γ
  | impL {Γ : Ctx} (K : Ctxt C Δ Γ) (ψ : Form C Γ) : Ctxt C Δ Γ
  | impR {Γ : Ctx} (φ : Form C Γ) (K : Ctxt C Δ Γ) : Ctxt C Δ Γ
  | all {Γ : Ctx} (x : Var) (p : PrimTy) (K : Ctxt C Δ (.val p :: Γ)) : Ctxt C Δ Γ

def Ctxt.fill (φ : Form C Δ) : {Γ : Ctx} → Ctxt C Δ Γ → Form C Γ
  | _, .here => φ
  | _, .not K => .not (K.fill φ)
  | _, .andL K ψ => .and (K.fill φ) ψ
  | _, .andR ψ K => .and ψ (K.fill φ)
  | _, .impL K ψ => .imp (K.fill φ) ψ
  | _, .impR ψ K => .imp ψ (K.fill φ)
  | _, .all x p K => .all x p (K.fill φ)

/-- A position in a core formula, under programs and updates too. -/
inductive FCtxt (C : Contract) (Δ : Ctx) : Ctx → Type where
  | here : FCtxt C Δ Δ
  | not {Γ : Ctx} (K : FCtxt C Δ Γ) : FCtxt C Δ Γ
  | andL {Γ : Ctx} (K : FCtxt C Δ Γ) (ψ : Fml C Γ) : FCtxt C Δ Γ
  | andR {Γ : Ctx} (φ : Fml C Γ) (K : FCtxt C Δ Γ) : FCtxt C Δ Γ
  | impL {Γ : Ctx} (K : FCtxt C Δ Γ) (ψ : Fml C Γ) : FCtxt C Δ Γ
  | impR {Γ : Ctx} (φ : Fml C Γ) (K : FCtxt C Δ Γ) : FCtxt C Δ Γ
  | upd {Γ Γ' : Ctx} (m : Modality) (U : Upd C Γ Γ') (K : FCtxt C Δ Γ') : FCtxt C Δ Γ
  | modal {Γ Γ₁ Γ₀ : Ctx} (m : Modality) (P : Prog C Γ Γ₁) (κ : Frames C Γ₁ Γ₀)
      (K : FCtxt C Δ Γ₀) : FCtxt C Δ Γ
  | havoc {Γ : Ctx} (K : FCtxt C Δ Γ) : FCtxt C Δ Γ
  | all {Γ : Ctx} (x : Var) (p : PrimTy) (K : FCtxt C Δ (.val p :: Γ)) : FCtxt C Δ Γ
  | bind {Γ : Ctx} (m : Modality) (x : Var) (t : LTy) (K : FCtxt C Δ (t :: Γ)) : FCtxt C Δ Γ
  | anon {Γ : Ctx} (xs : List ((t : LTy) × Idx Γ t)) (K : FCtxt C Δ Γ) : FCtxt C Δ Γ
  | allocAll {Γ : Ctx} (x : Var) (R : RefTy) (K : FCtxt C Δ (.mem R :: Γ)) : FCtxt C Δ Γ
  | grow {Γ : Ctx} (K : FCtxt C Δ Γ) : FCtxt C Δ Γ

def FCtxt.fill (φ : Fml C Δ) : {Γ : Ctx} → FCtxt C Δ Γ → Fml C Γ
  | _, .here => φ
  | _, .not K => .not (K.fill φ)
  | _, .andL K ψ => .and (K.fill φ) ψ
  | _, .andR ψ K => .and ψ (K.fill φ)
  | _, .impL K ψ => .imp (K.fill φ) ψ
  | _, .impR ψ K => .imp ψ (K.fill φ)
  | _, .upd m U K => .upd m U (K.fill φ)
  | _, .modal m P κ K => .modal m P κ (K.fill φ)
  | _, .havoc K => .havoc (K.fill φ)
  | _, .all x p K => .all x p (K.fill φ)
  | _, .bind m x t K => .bind m x t (K.fill φ)
  | _, .anon xs K => .anon xs (K.fill φ)
  | _, .allocAll x R K => .allocAll x R (K.fill φ)
  | _, .grow K => .grow (K.fill φ)

/-! ## Rewriting at a position -/

/-- Equivalent specifications are so at any position. -/
theorem Ctxt.fill_congr {φ ψ : Form C Δ}
    (h : ∀ σ : State C Δ, holds σ φ.toFml ↔ holds σ ψ.toFml) : {Γ : Ctx} → (K : Ctxt C Δ Γ) →
    (σ : State C Γ) → (holds σ (K.fill φ).toFml ↔ holds σ (K.fill ψ).toFml)
  | _, .here, σ => h σ
  | _, .not K, σ => not_congr (K.fill_congr h σ)
  | _, .andL K _, σ => and_congr (K.fill_congr h σ) Iff.rfl
  | _, .andR _ K, σ => and_congr Iff.rfl (K.fill_congr h σ)
  | _, .impL K _, σ => imp_congr (K.fill_congr h σ) Iff.rfl
  | _, .impR _ K, σ => imp_congr Iff.rfl (K.fill_congr h σ)
  | _, .all _ p K, σ => forall_congr' fun v => K.fill_congr h (σ.push (t := .val p) v)

theorem afterT_congr {m : Modality} {σ : State C Γ} {U : Upd C Γ Δ} {p q : State C Δ → Prop}
    (h : ∀ τ, p τ ↔ q τ) : U.afterT m σ p ↔ U.afterT m σ q :=
  ⟨fun hp => Upd.afterT_imp hp fun τ => (h τ).1, fun hq => Upd.afterT_imp hq fun τ => (h τ).2⟩

theorem afterRunTR_congr {α : Type} {m : Modality} {p q : α → Prop} {r : TRes α}
    (h : ∀ a, p a ↔ q a) : m.afterRunTR p r ↔ m.afterRunTR q r := by
  cases r with
  | error _ => exact Iff.rfl
  | ok a => exact and_congr (h a) Iff.rfl

/-- Equivalent formulas are so at any position of a core formula, under
updates and programs too. -/
theorem FCtxt.fill_congr {φ ψ : Fml C Δ} (h : ∀ σ : State C Δ, holds σ φ ↔ holds σ ψ) :
    {Γ : Ctx} → (K : FCtxt C Δ Γ) → (σ : State C Γ) →
    (holds σ (K.fill φ) ↔ holds σ (K.fill ψ))
  | _, .here, σ => h σ
  | _, .not K, σ => not_congr (K.fill_congr h σ)
  | _, .andL K _, σ => and_congr (K.fill_congr h σ) Iff.rfl
  | _, .andR _ K, σ => and_congr Iff.rfl (K.fill_congr h σ)
  | _, .impL K _, σ => imp_congr (K.fill_congr h σ) Iff.rfl
  | _, .impR _ K, σ => imp_congr Iff.rfl (K.fill_congr h σ)
  | _, .upd _ _ K, _ => afterT_congr (K.fill_congr h)
  | _, .modal _ _ _ K, _ => afterRunTR_congr (K.fill_congr h)
  | _, .havoc K, σ =>
    forall_congr' fun st => forall_congr' fun nt => forall_congr' fun sb =>
      K.fill_congr h (σ.havoc st nt sb)
  | _, .all _ p K, σ => forall_congr' fun v => K.fill_congr h (σ.push (t := .val p) v)
  | _, .bind _ _ _ K, σ => forall_congr' fun v => K.fill_congr h (σ.push v)
  | _, .anon xs K, σ => forall_congr' fun b => K.fill_congr h (σ.anon xs b)
  | _, .allocAll _ R K, σ => forall_congr' fun o =>
      K.fill_congr h ((σ.alloc o).1.push (t := .mem R) (some (σ.alloc o).2))
  | _, .grow K, σ => forall_congr' fun g => imp_congr Iff.rfl (K.fill_congr h (σ.adopt g).1)

/-! ## The rewrites -/

/-- **The rewrites on predicate calls**, `find ⇝ replacewith` at a position
`K` (Lean only; the shape is KeY's rewrite taclet for an observer's
definition).  Each is an equivalence (`SpecTaclet.sound`), so it applies on
either side of a sequent. -/
inductive SpecTaclet (C : Contract) : {Γ : Ctx} → Form C Γ → Form C Γ → Prop where
  /-- `P(args) ⇝ body[args]`, Dafny's `reveal P()`: one step. -/
  | predUnfold {Γ Δ ps : Ctx} (K : Ctxt C Δ Γ) (P : Pred C ps) (θ : Binding C Δ ps) :
      SpecTaclet C (K.fill (P.call θ)) (K.fill (P.unfold θ))
  /-- `body[args] ⇝ P(args)`. -/
  | predFold {Γ Δ ps : Ctx} (K : Ctxt C Δ Γ) (P : Pred C ps) (θ : Binding C Δ ps) :
      SpecTaclet C (K.fill (P.unfold θ)) (K.fill (P.call θ))
  /-- `l[args] ⇝ r[args]` for a proved equivalence `l ↔ r`, which is
  proved for values: `returns` owes that the arguments have one in every
  state. -/
  | lemmaRewrite {Γ Δ ps : Ctx} (K : Ctxt C Δ Γ) (l r : Form C ps) (θ : Binding C Δ ps)
      (proved : ∀ σ : State C ps, holds σ l.toFml ↔ holds σ r.toFml)
      (returns : ∀ σ : State C Δ, ∃ st n e, θ.Binds σ st n e) :
      SpecTaclet C (K.fill (l.inst θ)) (K.fill (r.inst θ))

theorem SpecTaclet.sound {φ ψ : Form C Γ} (r : SpecTaclet C φ ψ) (σ : State C Γ) :
    holds σ φ.toFml ↔ holds σ ψ.toFml := by
  cases r with
  | predUnfold K P θ => exact K.fill_congr (P.holds_unfold θ) σ
  | predFold K P θ => exact K.fill_congr (fun τ => (P.holds_unfold θ τ).symm) σ
  | lemmaRewrite K l r θ h hθ =>
    refine K.fill_congr (fun τ => ?_) σ
    obtain ⟨st, n, e, hb⟩ := hθ τ
    exact (Form.holds_inst hb l).trans ((h _).trans (Form.holds_inst hb r).symm)

/-! ## The rewrites, computed and checked -/

section DecEq

instance {s : Srt} : DecidableEq (Tm C Γ s) := fun t u =>
  decidable_of_iff (t.beqR u = true) ⟨Tm.eq_of_beqR, fun h => h ▸ t.beqR_self⟩

deriving instance DecidableEq for Arg
deriving instance DecidableEq for ArgList
deriving instance DecidableEq for Binding
deriving instance DecidableEq for Form

end DecEq

/-- A position as a path: `0` the first part of a connective or the only
one, `1` the second. -/
def Ctxt.pos : {Γ : Ctx} → Ctxt C Δ Γ → List Nat
  | _, .here => []
  | _, .not K | _, .andL K _ | _, .impL K _ | _, .all _ _ K => 0 :: K.pos
  | _, .andR _ K | _, .impR _ K => 1 :: K.pos

/-- What stands at a path, and the position it stands at. -/
def Form.at? : List Nat → {Γ : Ctx} → Form C Γ → Option ((Δ : Ctx) × Ctxt C Δ Γ × Form C Δ)
  | [], Γ, φ => some ⟨Γ, .here, φ⟩
  | 0 :: p, _, .not φ => (φ.at? p).map fun x => ⟨x.1, .not x.2.1, x.2.2⟩
  | 0 :: p, _, .and φ ψ => (φ.at? p).map fun x => ⟨x.1, .andL x.2.1 ψ, x.2.2⟩
  | 1 :: p, _, .and φ ψ => (ψ.at? p).map fun x => ⟨x.1, .andR φ x.2.1, x.2.2⟩
  | 0 :: p, _, .imp φ ψ => (φ.at? p).map fun x => ⟨x.1, .impL x.2.1 ψ, x.2.2⟩
  | 1 :: p, _, .imp φ ψ => (ψ.at? p).map fun x => ⟨x.1, .impR φ x.2.1, x.2.2⟩
  | 0 :: p, _, .all x q φ => (φ.at? p).map fun y => ⟨y.1, .all x q y.2.1, y.2.2⟩
  | _, _, _ => none

theorem Form.at?_fill : {p : List Nat} → {Γ : Ctx} → {φ : Form C Γ} →
    {x : (Δ : Ctx) × Ctxt C Δ Γ × Form C Δ} → φ.at? p = some x →
    x.2.1.fill x.2.2 = φ ∧ x.2.1.pos = p := by
  intro p
  induction p with
  | nil => intro Γ φ x h; simp only [Form.at?, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | cons d p ih =>
    intro Γ φ x h
    rcases d with _ | _ | d <;> cases φ <;>
      simp only [Form.at?, Option.map_eq_some_iff, reduceCtorEq] at h <;>
      · obtain ⟨y, hy, rfl⟩ := h
        obtain ⟨h₁, h₂⟩ := ih hy
        exact ⟨by simp only [Ctxt.fill, h₁], by simp only [Ctxt.pos, h₂]⟩

theorem Ctxt.at?_pos (φ : Form C Δ) : {Γ : Ctx} → (K : Ctxt C Δ Γ) →
    (K.fill φ).at? K.pos = some ⟨Δ, K, φ⟩
  | _, .here => rfl
  | _, .not K | _, .andL K _ | _, .andR _ K | _, .impL K _ | _, .impR _ K | _, .all _ _ K => by
    simp only [Ctxt.fill, Ctxt.pos, Form.at?, K.at?_pos φ, Option.map_some]

/-- Unfold the call at a path; refused where no call stands there. -/
def Form.unfoldAt? (p : List Nat) (φ : Form C Γ) : Option (Form C Γ) :=
  match φ.at? p with
  | some ⟨_, K, .call n body θ⟩ => some (K.fill (Pred.unfold ⟨n, body⟩ θ))
  | _ => none

/-- Fold what stands at a path to `P(θ)`; refused where it is not `P`'s body
at `θ`, compared as syntax. -/
def Form.foldAt? {ps : Ctx} (p : List Nat) (P : Pred C ps) (θ : Binding C Δ ps) (φ : Form C Γ) :
    Option (Form C Γ) :=
  match φ.at? p with
  | some ⟨Δ', K, χ⟩ =>
    if h : Δ' = Δ then
      if h ▸ χ = P.unfold θ then some (K.fill (h ▸ P.call θ)) else none
    else none
  | none => none

theorem Form.unfoldAt?_iff {p : List Nat} {φ ψ : Form C Γ} :
    φ.unfoldAt? p = some ψ ↔ ∃ (Δ ps : Ctx) (K : Ctxt C Δ Γ) (P : Pred C ps) (θ : Binding C Δ ps),
      K.pos = p ∧ φ = K.fill (P.call θ) ∧ ψ = K.fill (P.unfold θ) := by
  constructor
  · intro h
    unfold Form.unfoldAt? at h
    split at h
    · rename_i Δ K ps n body θ hx
      obtain ⟨h₁, h₂⟩ := Form.at?_fill hx
      exact ⟨Δ, ps, K, ⟨n, body⟩, θ, h₂, h₁.symm, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨Δ, ps, K, P, θ, rfl, rfl, rfl⟩
    simp only [Form.unfoldAt?, K.at?_pos, Pred.call]

theorem Form.foldAt?_iff {ps : Ctx} {p : List Nat} {P : Pred C ps} {θ : Binding C Δ ps}
    {φ ψ : Form C Γ} :
    φ.foldAt? p P θ = some ψ ↔ ∃ K : Ctxt C Δ Γ,
      K.pos = p ∧ φ = K.fill (P.unfold θ) ∧ ψ = K.fill (P.call θ) := by
  constructor
  · intro h
    unfold Form.foldAt? at h
    split at h
    · rename_i Δ' K χ hx
      obtain ⟨h₁, h₂⟩ := Form.at?_fill hx
      split at h
      · rename_i e; subst e
        split at h
        · rename_i e
          have e : χ = P.unfold θ := e
          subst e
          exact ⟨K, h₂, h₁.symm, (Option.some.inj h).symm⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨K, rfl, rfl, rfl⟩
    simp only [Form.foldAt?, K.at?_pos, dif_pos, if_true]

end Solidity.SpecPred
