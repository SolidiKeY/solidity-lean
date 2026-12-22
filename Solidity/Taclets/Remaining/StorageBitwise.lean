import Solidity.Solkey.Taclets.Storage
import Solidity.Calculus.Closers
import Solidity.Calculus.Recursion

/-! `storageIndexBitwiseAssign` of `taclets/Storage.sol` derived by `⊢`.

Its three plain and nine compound assignments write storage twelve times, past the bounds of the closer
(`Seq.fitsCore`).  The walk is `sol_prove`'s; each of its leaves is cut after each block
of four assignments (`Cut`): a formula `mid` on what the block wrote is proved of the writes
before the cut and assumed, on any state, by the writes after it. -/

namespace Solidity.Taclets.Remaining
open Solidity

variable {C : Contract}

/-- How many storage and memory writes an update holds. -/
def updWrites {Γ : Ctx} : {Δ : Ctx} → Upd C Γ Δ → Nat
  | _, .nil => 0
  | _, .snoc U (.storage _) | _, .snoc U (.memory _) => updWrites U + 1
  | _, .snoc U _ | _, .decl U _ _ | _, .pop U _ | _, .drop U _ => updWrites U

/-- A cut: the formula `mid` over the locals `ctx`, at the first point past
`writes` writes whose locals are `ctx`. -/
structure Cut (C : Contract) where
  writes : Nat
  ctx : Ctx := []
  mid : Fml C ctx

/-- `φ` cut at `c`, `n` writes to go: what leads to the cut with `c.mid` in
place of the rest, and the rest. -/
def Cut.split (c : Cut C) : {Γ : Ctx} → Nat → Fml C Γ → Option (Fml C Γ × Fml C c.ctx)
  | _, n, .imp a φ => (c.split n φ).map fun r => (.imp a r.1, r.2)
  | _, n, .all x p φ => (c.split n φ).map fun r => (.all x p r.1, r.2)
  | _, n, .bind m x t φ => (c.split n φ).map fun r => (.bind m x t r.1, r.2)
  | _, n, .upd (Γ' := Δ) m U φ =>
    if n - updWrites U = 0 then
      if h : Δ = c.ctx then some (.upd m U (h ▸ c.mid), h ▸ φ)
      else (c.split 0 φ).map fun r => (.upd m U r.1, r.2)
    else (c.split (n - updWrites U) φ).map fun r => (.upd m U r.1, r.2)
  | _, _, _ => none

/-- What leads to the cut, and the rest where `mid` holds, give `φ`. -/
theorem Cut.split_sound (c : Cut C) : {Γ : Ctx} → (n : Nat) → (φ : Fml C Γ) →
    {a : Fml C Γ} → {b : Fml C c.ctx} → c.split n φ = some (a, b) →
    (∀ τ : State C c.ctx, holds τ c.mid → holds τ b) → ∀ σ : State C Γ, holds σ a → holds σ φ
  | _, n, .imp x φ, a, b, h, hb, σ, ha => by
    simp only [split, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r, hr, rfl, rfl⟩ := h
    exact fun hx => split_sound c n φ hr hb σ (ha hx)
  | _, n, .all x p φ, a, b, h, hb, σ, ha => by
    simp only [split, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r, hr, rfl, rfl⟩ := h
    exact fun v => split_sound c n φ hr hb _ (ha v)
  | _, n, .bind m x t φ, a, b, h, hb, σ, ha => by
    simp only [split, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r, hr, rfl, rfl⟩ := h
    cases m <;> exact fun v => split_sound c n φ hr hb _ (ha v)
  | _, n, .upd (Γ' := Δ) m U φ, a, b, h, hb, σ, ha => by
    rw [split] at h
    split at h
    · split at h
      · rename_i hΔ
        subst hΔ
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Upd.afterT_imp ha hb
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨r, hr, rfl, rfl⟩ := h
        exact Upd.afterT_imp ha (split_sound c _ φ hr hb)
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r, hr, rfl, rfl⟩ := h
      exact Upd.afterT_imp ha (split_sound c _ φ hr hb)
  | _, _, .tt, _, _, h, _, _, _ | _, _, .eq .., _, _, h, _, _, _
  | _, _, .wellFormed _, _, _, h, _, _, _ | _, _, .not _, _, _, h, _, _, _
  | _, _, .and .., _, _, h, _, _, _ | _, _, .modal .., _, _, h, _, _, _
  | _, _, .havoc _, _, _, h, _, _, _ | _, _, .anon .., _, _, h, _, _, _
  | _, _, .allocAll .., _, _, h, _, _, _ | _, _, .grow _, _, _, h, _, _, _ => by
    simp only [split, reduceCtorEq] at h

/-- The scoped closer on a leaf cut at each of `cs` in turn. -/
def checkCuts : List (Cut C) → Fml C [] → Bool
  | [], ψ => Seq.checkCore ψ == some true
  | c :: cs, ψ => match c.split c.writes ψ with
    | some (a, b) => Seq.checkCore a == some true &&
        checkCuts cs (Fml.allCtx c.ctx [] (.imp c.mid b))
    | none => false

/-- A leaf closed at its cuts is valid. -/
theorem checkCuts_valid : (cs : List (Cut C)) → {ψ : Fml C []} → checkCuts cs ψ = true → Fml.Valid ψ
  | [], _, h => Seq.checkCore_valid (eq_of_beq h)
  | c :: cs, ψ, h => by
    unfold checkCuts at h
    split at h
    · rename_i a b hs
      rw [Bool.and_eq_true] at h
      exact fun σ => c.split_sound _ ψ hs
        (holds_allCtx c.ctx [] (checkCuts_valid cs h.2)) σ (Seq.checkCore_valid (eq_of_beq h.1) σ)
    · cases h

/-- A leaf of the walk, closed by `check` or left. -/
def leafBy (check : Fml C [] → Bool) {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) :
    Option (List (Seq.SLeaf C)) :=
  if (H.wrap φ).modalFree && check (H.wrap φ) then some [] else some [⟨_, H, φ⟩]

/-- `sol_prove`'s walk with its leaves closed by `check`. -/
def walkBy (check : Fml C [] → Bool) (steps : Nat) (φ : Fml C []) : Option (List (Seq.SLeaf C)) :=
  (Seq.run .all (leafBy check) (fun _ _ => false) steps .nil φ steps).map (·.1)

/-- **A problem whose walk closes every leaf by a sound `check` is derivable.** -/
theorem of_walkBy {check : Fml C [] → Bool} (hc : ∀ {ψ}, check ψ = true → Fml.Valid ψ)
    (steps : Nat) {φ : Fml C []} (h : (walkBy check steps φ).any List.isEmpty = true) :
    Proves C .all [] .nil φ := by
  unfold walkBy at h
  cases hr : Seq.run .all (leafBy check) (fun _ _ => false) steps .nil φ steps with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    refine Seq.run_sound (P := fun _ => False) (rf := fun _ _ => false) (leaf := leafBy check)
      ?_ ?_ steps .nil φ steps r.1 r.2 hr ?_
    · intro Γ H φ ls hl hls
      simp only [leafBy] at hl
      split at hl
      · rename_i hφ
        rw [Bool.and_eq_true] at hφ
        exact .closeHolds (hc hφ.2) hφ.1
      · cases hl; exact (hls _ (List.mem_singleton_self _)).elim
    · intros; contradiction
    · intro l hl
      have : r.1 = [] := by simpa using h
      rw [this] at hl; cases hl

end Solidity.Taclets.Remaining

open Solidity
open scoped Scoped
open Solidity.Taclets.Remaining

local instance : InContract := ⟨Solkey.Taclets.Storage⟩

/-- The two cuts: after the block on `balances[1]`, and after the one on `ledger.balances[2]`. -/
theorem Solkey.Taclets.Storage.storageIndexBitwiseAssign.proved :
    ⊢ Solkey.Taclets.Storage.storageIndexBitwiseAssign.problem :=
  of_walkBy (checkCuts_valid [
    { writes := 4, mid := dl!{ balances[1] = 10 } },
    { writes := 4, mid := dl!{ balances[1] = 10 ∧ ledger.balances[2] = 10 } }]) 256
    (by decide +kernel)

/--
info: 'Solkey.Taclets.Storage.storageIndexBitwiseAssign.proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.Storage.storageIndexBitwiseAssign.proved
