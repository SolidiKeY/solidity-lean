import Solidity.Solkey.Taclets.Storage
import Solidity.Calculus.Closers

/-! `storageIndexBitwiseAssign` of `taclets/Storage.sol` derived by `⊢`.

Its three plain and nine compound assignments write storage twelve times, past the bounds of the
closer (`Seq.fitsCore`).  The walk is `sol_prove`'s; each of its leaves is cut after each block
of four assignments (`cutAt`): a formula `mid` on what the block wrote is proved of the writes
before the cut and assumed, on any state, by the writes after it. -/

namespace Solidity.Taclets.Remaining
open Solidity

variable {C : Contract}

/-- `φ` cut at `mid`, past `n` more of the updates that leave no locals: what leads to the cut
with `mid` in place of the rest, and the rest. -/
def cutAt (mid : Fml C []) : {Γ : Ctx} → Nat → Fml C Γ → Option (Fml C Γ × Fml C [])
  | _, n, .imp a φ => (cutAt mid n φ).map fun r => (.imp a r.1, r.2)
  | _, n, .all x p φ => (cutAt mid n φ).map fun r => (.all x p r.1, r.2)
  | _, n, .bind m x t φ => (cutAt mid n φ).map fun r => (.bind m x t r.1, r.2)
  | _, 0, .upd (Γ' := []) m U φ => some (.upd m U mid, φ)
  | _, n + 1, .upd (Γ' := []) m U φ => (cutAt mid n φ).map fun r => (.upd m U r.1, r.2)
  | _, n, .upd m U φ => (cutAt mid n φ).map fun r => (.upd m U r.1, r.2)
  | _, _, _ => none

/-- What leads to the cut, and the rest where `mid` holds, give `φ`. -/
theorem cutAt_sound {mid : Fml C []} {Γ : Ctx} {n : Nat} {φ a : Fml C Γ} {b : Fml C []}
    (h : cutAt mid n φ = some (a, b)) (hb : ∀ τ : State C [], holds τ mid → holds τ b)
    (σ : State C Γ) (ha : holds σ a) : holds σ φ := by
  fun_induction cutAt mid n φ
  case case4 => cases h; exact Upd.afterT_imp ha hb
  case case7 => cases h
  all_goals
    rename_i ih
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r, hr, rfl, rfl⟩ := h
  case case1 => exact fun hx => ih hr σ (ha hx)
  case case2 => exact fun v => ih hr _ (ha v)
  case case3 m _ _ _ _ => cases m <;> exact fun v => ih hr _ (ha v)
  all_goals exact Upd.afterT_imp ha (ih hr)

/-- The scoped closer on a leaf cut at each formula of `cs` in turn, at the count beside it. -/
def checkCuts : List (Nat × Fml C []) → Fml C [] → Bool
  | [], ψ => Seq.checkCore ψ == some true
  | (n, mid) :: cs, ψ => (cutAt mid n ψ).any fun r =>
    Seq.checkCore r.1 == some true && checkCuts cs (.imp mid r.2)

/-- A leaf closed at its cuts is valid. -/
theorem checkCuts_valid : (cs : List (Nat × Fml C [])) → {ψ : Fml C []} →
    checkCuts cs ψ = true → Fml.Valid ψ
  | [], _, h => Seq.checkCore_valid (eq_of_beq h)
  | (n, mid) :: cs, ψ, h => by
    simp only [checkCuts, Option.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨r, hr, ha, hb⟩ := h
    exact fun σ => cutAt_sound hr (checkCuts_valid cs hb) σ (Seq.checkCore_valid (eq_of_beq ha) σ)

/-- A leaf of the walk, closed by `check` or left. -/
def leafBy (check : Fml C [] → Bool) {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) :
    Option (List (Seq.SLeaf C)) :=
  if (H.wrap φ).modalFree && check (H.wrap φ) then some [] else some [⟨_, H, φ⟩]

/-- **A problem whose walk (`sol_prove`'s) closes every leaf by a sound `check` is derivable.** -/
theorem of_walkBy {check : Fml C [] → Bool} (hc : ∀ {ψ}, check ψ = true → Fml.Valid ψ)
    (steps : Nat) {φ : Fml C []}
    (h : ((Seq.run .all (leafBy check) (fun _ _ => false) steps .nil φ steps).any
      (·.1.isEmpty)) = true) : Proves C .all [] .nil φ := by
  obtain ⟨r, hr, h⟩ := Option.any_eq_true .. |>.1 h
  refine Seq.run_sound (P := fun _ => False) (rf := fun _ _ => false) (leaf := leafBy check)
    ?_ (by intros; contradiction) steps .nil φ steps r.1 r.2 hr
    (by rw [List.isEmpty_iff.1 h]; intro _ hl; cases hl)
  intro Γ H φ ls hl hls
  simp only [leafBy] at hl
  split at hl
  · rename_i hφ
    rw [Bool.and_eq_true] at hφ
    exact .closeHolds (hc hφ.2) hφ.1
  · cases hl; exact (hls _ (List.mem_singleton_self _)).elim

end Solidity.Taclets.Remaining

open Solidity
open scoped Scoped
open Solidity.Taclets.Remaining

local instance : InContract := ⟨Solkey.Taclets.Storage⟩

/-- The two cuts: after the block on `balances[1]`, and after the one on `ledger.balances[2]`. -/
theorem Solkey.Taclets.Storage.storageIndexBitwiseAssign.proved :
    ⊢ Solkey.Taclets.Storage.storageIndexBitwiseAssign.problem :=
  of_walkBy (checkCuts_valid [
    (3, dl!{ balances[1] = 10 }),
    (3, dl!{ balances[1] = 10 ∧ ledger.balances[2] = 10 })]) 256
    (by decide +kernel)

/--
info: 'Solkey.Taclets.Storage.storageIndexBitwiseAssign.proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.Storage.storageIndexBitwiseAssign.proved
