import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SeqRewrite
import Solidity.Calculus.UpdRuleScoped

/-!
# A leaf cut before a storage copy

A leaf of a derivation whose program builds an array, copies it over another and reads the
target is past the closer's bounds (`LFml.boundsOk`): each read after the copy goes through
every write before it.  The reads need only a few facts of that history (the two lengths, the
source's elements), so the leaf is cut before the copy (`Fml.Valid.of_cut`): its head gives the
facts, and its rest is read from them in any state (`Fml.Valid.of_copy`).
-/

namespace Solidity

variable {C : Contract}

/-- A cut's facts read at the scope `Δ`: equations that read no local, under `¬`, `∧` and `→`.
Anything else becomes `tt`.  Both sides of a cut read the facts this way, so `Fml.holds_of_cut`
holds for any `A`.  The recursion is at a general `Γ`: at `[]` it is well-founded, which the
kernel does not reduce. -/
def Fml.rescope {Δ : Ctx} : {Γ : Ctx} → Fml C Γ → Fml C Δ
  | _, .eq a b =>
    match a.toNil?, b.toNil? with
    | some a, some b => .eq a.ofNil b.ofNil
    | _, _ => .tt
  | _, .not φ => .not φ.rescope
  | _, .and φ ψ => .and φ.rescope ψ.rescope
  | _, .imp φ ψ => .imp φ.rescope ψ.rescope
  | _, _ => .tt

/-- Every local of the scope bound in front of the formula. -/
def Fml.bindAll : {Γ : Ctx} → Fml C Γ → Fml C []
  | [], φ => φ
  | t :: _, φ => Fml.bindAll (.bind .box (.user "") t φ)

theorem Fml.bindAll_holds : {Γ : Ctx} → {φ : Fml C Γ} → Fml.Valid φ.bindAll → ∀ σ, holds σ φ
  | [], _, h, σ => h σ
  | _ :: _, φ, h, ⟨st, H, hp, (v, e), nt, sb, tx⟩ =>
    Fml.bindAll_holds (φ := .bind .box (.user "") _ φ) h ⟨st, H, hp, e, nt, sb, tx⟩ v

/-- The first `n` premises and updates of `φ` (its binders not counted), then `A`; `ff` where `φ`
has fewer. -/
def Fml.cutHead (A : Fml C []) : {Γ : Ctx} → Fml C Γ → Nat → Fml C Γ
  | _, .bind m x t φ, n => .bind m x t (Fml.cutHead A φ n)
  | _, .imp a φ, n + 1 => .imp a (Fml.cutHead A φ n)
  | _, .upd m U φ, n + 1 => .upd m U (Fml.cutHead A φ n)
  | _, _, 0 => A.rescope
  | _, _, _ => .ff

/-- What follows the first `n` premises and updates of `φ`, under `A` alone; `tt` where `φ` has
fewer (`Fml.cutHead` is then `ff`). -/
def Fml.cutTail (A : Fml C []) : {Γ : Ctx} → Fml C Γ → Nat → Fml C []
  | _, .bind _ _ _ φ, n => Fml.cutTail A φ n
  | _, .imp _ φ, n + 1 => Fml.cutTail A φ n
  | _, .upd _ _ φ, n + 1 => Fml.cutTail A φ n
  | _, φ, 0 => Fml.bindAll (.imp A.rescope φ)
  | _, _, _ => .tt

theorem Fml.holds_of_cut {A : Fml C []} {Γ : Ctx} (φ : Fml C Γ) : ∀ (n : Nat) (σ : State C Γ),
    holds σ (Fml.cutHead A φ n) → Fml.Valid (Fml.cutTail A φ n) → holds σ φ := by
  induction φ with
  | bind m x t φ ih =>
    intro n σ h ht v
    cases n with
    | zero => exact ih 0 _ (h v) ht
    | succ n => exact ih (n + 1) _ (h v) ht
  | imp a φ _ ih =>
    intro n σ h ht
    cases n with
    | zero => exact Fml.bindAll_holds ht σ h
    | succ n => exact fun ha => ih n σ (h ha) ht
  | upd m U φ ih =>
    intro n σ h ht
    cases n with
    | zero => exact Fml.bindAll_holds ht σ h
    | succ n => exact holds_upd_mono (fun τ hτ => ih n τ hτ ht) σ h
  | _ =>
    intro n σ h ht
    cases n with
    | zero => exact Fml.bindAll_holds ht σ h
    | succ n => exact (h trivial).elim

/-- **A leaf cut** at its `n`-th premise or update. -/
theorem Fml.Valid.of_cut {φ : Fml C []} (n : Nat) (A : Fml C [])
    (head : Fml.Valid (Fml.cutHead A φ n)) (tail : Fml.Valid (Fml.cutTail A φ n)) : Fml.Valid φ :=
  fun σ => Fml.holds_of_cut φ n σ (head σ) tail

namespace Decide

/-- The single obligations of a reduction, each under its own premises and binders. -/
def LFml.parts : LFml C → List (LFml C)
  | .and φ ψ => φ.parts ++ ψ.parts
  | .imp φ ψ => ψ.parts.map (.imp φ)
  | .all k p φ => φ.parts.map (.all k p)
  | φ => [φ]

theorem LFml.parts_holds {g : State C []} : ∀ {φ : LFml C} {ν : AEnv},
    (∀ ψ ∈ φ.parts, ψ.holds g ν) → φ.holds g ν := by
  intro φ
  induction φ with
  | and φ ψ ihφ ihψ =>
    exact fun h => ⟨ihφ fun χ hχ => h χ (List.mem_append_left _ hχ),
      ihψ fun χ hχ => h χ (List.mem_append_right _ hχ)⟩
  | imp φ ψ _ ih =>
    exact fun h hφ => ih fun χ hχ => h _ (List.mem_map_of_mem hχ) hφ
  | all k p φ ih =>
    exact fun h v => ih fun χ hχ => h _ (List.mem_map_of_mem hχ) v
  | _ => exact fun h => h _ (List.mem_singleton_self _)

/-- An obligation without its first premise. -/
def LFml.dropFirst : LFml C → LFml C
  | .imp _ ψ => ψ
  | .all k p φ => .all k p φ.dropFirst
  | φ => φ

theorem LFml.dropFirst_holds {g : State C []} : ∀ {φ : LFml C} {ν : AEnv},
    φ.dropFirst.holds g ν → φ.holds g ν := by
  intro φ
  induction φ with
  | imp φ ψ _ _ => exact fun h _ => h
  | all k p φ ih => exact fun h v => ih (h v)
  | _ => exact fun h => h

/-- An obligation that starts with a premise, without its second one. -/
def LFml.dropSecond : LFml C → LFml C
  | .imp φ ψ => .imp φ ψ.dropFirst
  | φ => φ

theorem LFml.dropSecond_valid {φ : LFml C} (h : φ.dropSecond.Valid) : φ.Valid := by
  cases φ with
  | imp φ ψ => exact fun g ν hφ => LFml.dropFirst_holds (h g ν hφ)
  | _ => exact h

end Decide

namespace Seq

open Decide

/-- The closer on each obligation of the leaf apart, within its bounds, with the second premise
or without it: after the facts of a cut that is the program's own assertion on the length, an
equation that rewrites away the range from which the closer reads that the array has the slot. -/
def checkParts (φ : Fml C []) : Bool :=
  match φ.toLS true SymS.init with
  | some l => l.boundsOk &&
    (LFml.parts l).all fun ψ => ψ.decideMem || (LFml.dropSecond ψ).decideMem
  | none => false

theorem checkParts_valid {φ : Fml C []} (h : checkParts φ = true) : Fml.Valid φ := by
  unfold checkParts at h
  split at h
  · rename_i l hl
    refine Fml.Valid.of_toLS hl fun g ν => LFml.parts_holds fun ψ hψ => ?_
    have hc := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 ψ hψ
    rcases Bool.or_eq_true_iff.1 hc with hc | hc
    · exact LFml.decideMem_valid hc g ν
    · exact LFml.dropSecond_valid (LFml.decideMem_valid hc) g ν
  · cases h

end Seq

/-- **The reads after a storage copy.**  A leaf is valid when its first `n` premises and updates
(the history up to the copy) give the facts `A` on the storage, and its rest (the copy and the
reads after it: a copied index, a cleared tail, a length) follows from `A` in any state. -/
theorem Fml.Valid.of_copy {φ : Fml C []} (n : Nat) (A : Fml C [])
    (head : Seq.checkCore (Fml.cutHead A φ n) = some true)
    (tail : Seq.checkParts (Fml.cutTail A φ n) = true) : Fml.Valid φ :=
  .of_cut n A (Seq.checkCore_valid head) (Seq.checkParts_valid tail)

end Solidity
