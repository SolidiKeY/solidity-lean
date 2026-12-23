import Solidity.PredicateSpec.Translate
import Solidity.Calculus.SpecPredicates.Capture

/-!
# What a translation means

* `call_ok`: a call means the unfolded body under the translated arguments.
* `expr_ok`: a clause without calls means what it does today.
* `readAt_ok`, `since_ok`: what a read at a label gives the rest of a clause.
-/

namespace Solidity.PredicateSpec

open Solidity.SpecPred
open Solidity.LabelledOld (Label)

variable {C : Contract}

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => exact ⟨nofun, nofun⟩
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩

theorem lift_ok {α : Type} {r : Except String α} {a : α} : lift r = .ok a ↔ r = .ok a := by
  cases r with
  | error => exact ⟨nofun, nofun⟩
  | ok => exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-- A core formula and its reading as a specification mean the same. -/
theorem ofFml_sem : {Γ : Ctx} → (φ : Fml C Γ) → {ψ : Form C Γ} → ofFml φ = .ok ψ →
    ∀ σ, ψ.sem (base σ) (.of σ) ↔ holds σ φ
  | _, .tt, _, h, _ => by cases h; exact Iff.rfl
  | _, .eq a b, _, h, σ => by
    cases h; simp only [Form.sem, rd_of]; exact Iff.rfl
  | _, .wellFormed s, _, h, σ => by
    cases h; simp only [Form.sem, rd_of]; exact Iff.rfl
  | _, .not φ, _, h, σ => by
    obtain ⟨_, h₁, h⟩ := bind_ok.1 h
    cases h; exact not_congr (ofFml_sem φ h₁ σ)
  | _, .and φ ψ, _, h, σ => by
    obtain ⟨_, h₁, h⟩ := bind_ok.1 h
    obtain ⟨_, h₂, h⟩ := bind_ok.1 h
    cases h; exact and_congr (ofFml_sem φ h₁ σ) (ofFml_sem ψ h₂ σ)
  | _, .imp φ ψ, _, h, σ => by
    obtain ⟨_, h₁, h⟩ := bind_ok.1 h
    obtain ⟨_, h₂, h⟩ := bind_ok.1 h
    cases h; exact imp_congr (ofFml_sem φ h₁ σ) (ofFml_sem ψ h₂ σ)
  | _, .all x p φ, _, h, σ => by
    obtain ⟨_, h₁, h⟩ := bind_ok.1 h
    cases h; exact forall_congr' fun v => ofFml_sem φ h₁ (σ.push (t := .val p) v)

/-- **A clause of `SpecExpr` means what it does today.** -/
theorem expr_ok {E : Env C} {sc : SpecCtx C} {Γ : NCtx} {e : SpecExpr} {ψ : Form C Γ.ctx}
    (h : (Clause.expr e).form E sc Γ = .ok ψ) :
    ∃ r φ, e.fml C sc = .ok r ∧ r Γ = .ok φ ∧ ∀ σ, holds σ ψ.toFml ↔ holds σ φ := by
  unfold Clause.form at h
  obtain ⟨r, hr, h⟩ := bind_ok.1 h
  obtain ⟨φ, hφ, h⟩ := bind_ok.1 h
  refine ⟨r, φ, lift_ok.1 hr, lift_ok.1 hφ, fun σ => (ψ.holds_toFml σ).trans (ofFml_sem φ h σ)⟩

/-! ## Calls -/

/-- **A translated call means its unfolded body under the translated
arguments**: in every state, and where these return, the body in the state
they give. -/
theorem call_ok {E : Env C} {sc : SpecCtx C} {Γ : NCtx} {P : String} {es : List SpecExpr}
    {φ : Form C Γ.ctx} (h : (Clause.call P es).form E sc Γ = .ok φ) :
    ∃ a θ, E.find P = some a ∧ bindCall sc Γ a.decl es = .ok θ ∧ φ = a.pred.call θ ∧
      (∀ σ, holds σ φ.toFml ↔ holds σ (a.pred.unfold θ).toFml) ∧
      ∀ σ st n e, θ.Binds σ st n e →
        (holds σ φ.toFml ↔ holds (frame σ st n e) a.pred.body.toFml) := by
  unfold Clause.form at h
  split at h
  · cases h
  · next a ha =>
    obtain ⟨θ, hθ, h⟩ := bind_ok.1 h
    cases h
    exact ⟨a, θ, ha, hθ, rfl, a.pred.holds_unfold θ, fun _ _ _ _ hb => a.pred.holds_call hb⟩

/-! ## Reads at a label -/

/-- With `t` for the newest local, a specification reads the value `t` returns. -/
theorem holds_let {Γ : Ctx} {p : PrimTy} (φ : Form C (.val p :: Γ)) {t : Tm C Γ (.val p)}
    {σ : State C Γ} {v : p.Denote} (h : t.eval σ = some v) :
    holds σ (φ.inst (bindLet (.val t))).toFml ↔ holds (σ.push (t := .val p) v) φ.toFml := by
  have e : (bindLet (.val t)).rd (base σ) (.of σ) = Reading.of (σ.push (t := .val p) v) := by
    unfold Binding.rd bindLet
    simp only [rdArgs, rdArgs_vars, rd_of, rdArg_of_is σ (.val t) h]
    rfl
  rw [Form.holds_toFml, Form.sem_inst, e]
  exact (φ.holds_toFml (σ.push (t := .val p) v)).symm

/-- With the snapshots at `s` and `n` for `\old`'s, it reads what they hold. -/
theorem holds_since {Γ : Ctx} (φ : Form C (Olds ++ Γ)) (s : Idx Γ .old) (n : Idx Γ .oldNet)
    (σ : State C Γ) : holds σ (φ.inst (bindOlds s n)).toFml ↔
      holds (σ.withEnv (TEnv.olds (TEnv.get n σ.env) (TEnv.get s σ.env) σ.env)) φ.toFml := by
  have e : (bindOlds s n).rd (base σ) (.of σ) =
      Reading.of (σ.withEnv (TEnv.olds (TEnv.get n σ.env) (TEnv.get s σ.env) σ.env)) := by
    unfold Binding.rd bindOlds
    simp only [rdArgs, rdArgs_vars, rd_of, rdArg_of_is σ (.oldNet n) rfl,
      rdArg_of_is σ (.store (.pvS s)) rfl]
    rfl
  rw [Form.holds_toFml, Form.sem_inst, e]
  exact (φ.holds_toFml
    (σ.withEnv (TEnv.olds (TEnv.get n σ.env) (TEnv.get s σ.env) σ.env))).symm

/-- **`φ` where `x` is `\old@L(e)`**: `x` has the value of the term `e`
compiles to with the snapshots of `L`, where that term returns one. -/
theorem readAt_ok {E : Env C} {sc : SpecCtx C} {Γ : NCtx} {x : String} {L : Label} {e : SpecExpr}
    {φ : Clause} {ψ : Form C Γ.ctx} (h : (Clause.readAt x L e φ).form E sc Γ = .ok ψ) :
    ∃ p r t χ, e.term C (sc.at L) = .ok (.prim p, r) ∧ r.check (.val p) Γ = .ok t ∧
      φ.form E { sc with locals := (x, p) :: sc.locals } ((.ofName x, .val p) :: Γ) = .ok χ ∧
      ∀ σ v, t.eval σ = some v → (holds σ ψ.toFml ↔ holds (σ.push (t := .val p) v) χ.toFml) := by
  unfold Clause.form at h
  split at h <;> try cases h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨⟨p | _, r⟩, hr, h⟩ := bind_ok.1 h <;> try cases h
  obtain ⟨t, ht, h⟩ := bind_ok.1 h
  obtain ⟨χ, hχ, h⟩ := bind_ok.1 h
  cases h
  exact ⟨p, r, t, χ, lift_ok.1 hr, lift_ok.1 ht, hχ, fun _ _ => holds_let χ⟩

/-- **`φ` since `L`** is `φ` with what `L` captured as its `\old`. -/
theorem since_ok {E : Env C} {sc : SpecCtx C} {Γ : NCtx} {L : Label} {φ : Clause}
    {ψ : Form C Γ.ctx} (h : (Clause.since L φ).form E sc Γ = .ok ψ) :
    ∃ s n χ, snap sc Γ L = .ok (s, n) ∧ φ.form E sc (snapScope .entry Γ) = .ok χ ∧
      ∀ σ, holds σ ψ.toFml ↔
        holds (σ.withEnv (TEnv.olds (TEnv.get n σ.env) (TEnv.get s σ.env) σ.env)) χ.toFml := by
  obtain ⟨⟨s, n⟩, hs, h⟩ := bind_ok.1 h
  obtain ⟨χ, hχ, h⟩ := bind_ok.1 h
  cases h
  exact ⟨s, n, χ, hs, hχ, holds_since χ s n⟩

end Solidity.PredicateSpec
