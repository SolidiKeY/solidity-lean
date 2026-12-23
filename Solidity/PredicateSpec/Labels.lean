import Solidity.PredicateSpec.Meaning
import Solidity.Calculus.LabelledOld.Entry
import Solidity.Calculus.LabelledOld.Paths

/-!
# Clauses that read labels, as claims

`Clause.claim` gives a clause of a labelled program its `Claim`, and
`obligation` the program its formula, by `Labelled.obligation`: whether a
label is on every path to its use is that function's check, and only the error
says which of the two ways a label can miss.  A read at `entry` is today's
`\old` (`old_entry_value`, `old_entry`, `claim_entry`).
-/

namespace Solidity.PredicateSpec

open Solidity.SpecPred
open Solidity.LabelledOld hiding At

variable {C : Contract}

/-- The scope with the snapshots of `Ls` on top. -/
def snapScopes : List Label → NCtx → NCtx
  | [], Γ => Γ
  | L :: Ls, Γ => snapScope L (snapScopes Ls Γ)

theorem snapScopes_ctx (Γ : NCtx) : (Ls : List Label) → (snapScopes Ls Γ).ctx = Snaps Ls Γ.ctx
  | [] => rfl
  | _ :: Ls => congrArg (Olds ++ ·) (snapScopes_ctx Γ Ls)

/-- **A clause as a claim**: read in the current state and at its labels. -/
def Clause.claim (E : Env C) (sc : SpecCtx C) (Γ : NCtx) (φ : Clause) :
    Except SpecError (Claim C Γ.ctx) := do
  let ψ ← φ.form E sc (snapScopes φ.labels.eraseDups Γ)
  .ok ⟨φ.labels.eraseDups, snapScopes_ctx Γ φ.labels.eraseDups ▸ ψ.toFml⟩

/-- The labels a program declares. -/
def declared : {Γ Γ' : Ctx} → Labelled C Γ Γ' → List Name
  | _, _, .nil => []
  | _, _, .code _ Q | _, _, .assert _ Q => declared Q
  | _, _, .label L Q => L :: declared Q
  | _, _, .ite _ P P' Q => declared P ++ declared P' ++ declared Q
  | _, _, .loop _ _ P Q => declared P ++ declared Q

/-- What a refusal of `P` says: a label not in scope is unknown, or not on
every path. -/
def refusal {Γ Γ' : Ctx} (P : Labelled C Γ Γ') : Refusal → SpecError
  | .outOfScope (.named L) => if L ∈ declared P then .notOnEveryPath L else .unknownLabel (.named L)
  | r => .refused r

/-- **The obligation of a labelled program**, `Labelled.obligation`'s. -/
def obligation {Γ Γ' : Ctx} (req : Fml C Γ) (P : Labelled C Γ Γ') (ens : Claim C Γ') :
    Except SpecError (Fml C Γ) := (P.obligation req ens).mapError (refusal P)

/-- An obligation is `Labelled.obligation`'s, so what is proved of that one holds of it. -/
theorem obligation_ok {Γ Γ' : Ctx} {req : Fml C Γ} {P : Labelled C Γ Γ'} {ens : Claim C Γ'}
    {φ : Fml C Γ} : obligation req P ens = .ok φ ↔ P.obligation req ens = .ok φ := by
  unfold obligation
  cases P.obligation req ens <;> simp [Except.mapError]

/-- **A label some path misses is refused.** -/
theorem obligation_misses {Γ Γ' : Ctx} {P : Labelled C Γ Γ'} {ens : Claim C Γ'}
    (h : MissesLabel P ens) (req : Fml C Γ) : ∃ e, obligation req P ens = .error e := by
  obtain ⟨r, hr⟩ := P.obligation_refused h req
  exact ⟨refusal P r, by unfold obligation; rw [hr]; rfl⟩

/-! ## The entry label is today's `\old` -/

theorem at_entry (sc : SpecCtx C) : sc.at .entry = sc.old := rfl

/-- **`\old@entry(e)` is `\old(e)`**, a value: the term `readAt` binds. -/
theorem old_entry_value {sc : SpecCtx C} (h : sc.ensures = true) (e : SpecExpr) :
    e.term C (sc.at .entry) = (SpecExpr.old e).term C sc := by
  rw [at_entry, SpecExpr.term.eq_def C sc (.old e)]
  simp only [h]
  rfl

/-- **`\old@entry(e)` is `\old(e)`**, a condition: one translation. -/
theorem old_entry {E : Env C} {sc : SpecCtx C} {Γ : NCtx} (h : (snap sc Γ .entry).isOk)
    (e : SpecExpr) :
    (Clause.old .entry (.expr e)).form E sc Γ = (Clause.expr (.old e)).form E sc Γ := by
  have hs : sc.ensures = true := by
    unfold snap at h
    split at h
    · assumption
    · cases h
  have he : (SpecExpr.old e).fml C sc = e.fml C (sc.at .entry) := by
    rw [at_entry, SpecExpr.fml.eq_def C sc (.old e)]
    simp only [hs]
    rfl
  simp only [Clause.form, he]
  cases hsn : snap sc Γ .entry with
  | error => rw [hsn] at h; cases h
  | ok => rfl

/-- A claim that reads no other label is a two-state predicate since the entry. -/
theorem claim_entry {E : Env C} {sc : SpecCtx C} {Γ : NCtx} {φ : Clause} {A : Claim C Γ.ctx}
    (hφ : φ.labels.eraseDups = [.entry]) (h : φ.claim E sc Γ = .ok A) :
    ∃ ens : TwoState C Γ.ctx, A = ens.since .entry := by
  obtain ⟨ψ, _, h⟩ := bind_ok.1 h
  cases h
  generalize snapScopes_ctx Γ φ.labels.eraseDups ▸ ψ.toFml = χ
  revert χ
  rw [hφ]
  exact fun χ => ⟨χ, rfl⟩

/-- **A function's contract reads such a clause as today's `\old`**: it holds
exactly where the clause, a claim at the entry, holds after the body. -/
theorem claim_entry_contract {E : Env C} {sc : SpecCtx C} {Γ : NCtx} {φ : Clause}
    {rs ps Γ₀ Γ₁ Γf : Ctx} {A : Claim C (rs ++ ps)} (hΓ : rs ++ ps = Γ.ctx)
    (hφ : φ.labels.eraseDups = [.entry]) (h : φ.claim E sc Γ = .ok (hΓ ▸ A)) :
    ∃ ens' : TwoState C (rs ++ ps), A = ens'.since .entry ∧
      ∀ {ret : CallRet Γ₀ rs Γ₁} {P : Labelled C (rs ++ ps) Γf} {req : Fml C ps}
        {ens : Fml C (rs ++ (Olds ++ ps))} (m : Modality), ens.ren? (Ren.olds rs ps) = some ens' →
        (FunContract ret P.erase req ens m ↔ ∀ σ : State C ps, holds σ req →
          m.afterRunTR A.Holds
            ((P.run ((ret.enterT σ).st, History.entry σ)).map (Labelled.dropC P.ext))) := by
  obtain ⟨ens', rfl⟩ : ∃ ens' : TwoState C (rs ++ ps), A = ens'.since .entry := by
    revert A
    generalize rs ++ ps = Δ at hΓ
    subst hΓ
    exact fun h => claim_entry hφ h
  exact ⟨ens', rfl, fun m he => funContract_iff_entry he m⟩

end Solidity.PredicateSpec
