import Solidity.Calculus.ProvesDerive
import Solidity.Taclets.Remaining.ComposedCallReceiver.Cut
import Solidity.Taclets.Remaining.LoopsDoWhile.FirstIteration

/-!
# A walk that unwinds loops with a written invariant

`Stmt.step` never unwinds such a loop, so `sol_prove` never uses `Proves.unwindInv`.  `run u`
is its walk with one choice more: at a loop with a written invariant for which the plan `u`
gives `(n, a')`, that rule with these arguments.  `proves_of_run` derives `⊢ φ` from it, by one
kernel evaluation and proofs of the leaves.  A `¬X` premise is assumed, never proved instead
(`notLeft`), and a conjunction is a leaf, also where it holds a program (a break test's).
-/

namespace Solidity.Taclets.Remaining.LoopsDoWhileJumps

open Solidity Solidity.Seq

variable {C : Contract}

/-- What to do at the loop `while (c) body` with the written invariant `I`: `(n, a')` for `n`
turns, the loop left annotated `a'`; `none` for `Stmt.step`'s rule.  Its arguments are the
invariant, `decreases`, whether there is a break test, the quantified clauses and `c`. -/
def Plan (C : Contract) : Type :=
  {Γ : Ctx} → Val C Γ .bool → Option (Val C Γ .uint) → Bool → List (LoopQ C Γ) →
    Val C Γ .bool → Option (Nat × LoopAnn C Γ)

/-- The turns the plan puts in the place of `s`, with the rule: `Proves.unwindInv`. -/
def Plan.turns? (u : Plan C) : {Γ Γ₁ : Ctx} → (s : Stmt C Γ Γ₁) → Option { s' : Stmt C Γ Γ₁ //
    ∀ {Γ₂ Γ₀ : Ctx} (H : Hyps C [] Γ) (m : Modality) (ω : Prog C Γ₁ Γ₂) (κ : Frames C Γ₂ Γ₀)
      (φ : Fml C Γ₀), Proves C .all [] H (.modal m (.cons s' .nil) (.pop .capture .refl (.seq ω κ)) φ) →
        Proves C .all [] H (.modal m (.cons s ω) κ φ) }
  | _, _, .loop (.inv I dec brk qs) c body =>
    (u I dec brk qs c).map fun p =>
      ⟨loopTurns p.2 c body p.1, fun _ _ _ _ _ h => .unwindInv p.1 p.2 h rfl⟩
  | _, _, _ => none

/-- The premise of the rule where the plan uses it on the first statement. -/
def Plan.premise? (u : Plan C) (m : Modality) {Γ₀ : Ctx} (φ : Fml C Γ₀) :
    {Γ Γ₁ : Ctx} → Prog C Γ Γ₁ → Frames C Γ₁ Γ₀ → Option (Fml C Γ)
  | _, _, .nil, _ => none
  | _, _, .cons s ω, κ => (u.turns? s).map fun s' =>
      .modal m (.cons s'.1 .nil) (.pop .capture .refl (.seq ω κ)) φ

theorem Plan.premise?_sound {u : Plan C} {m : Modality} {Γ₀ : Ctx} {φ : Fml C Γ₀}
    {Γ Γ₁ : Ctx} {P : Prog C Γ Γ₁} {κ : Frames C Γ₁ Γ₀} {ψ : Fml C Γ} {H : Hyps C [] Γ}
    (h : u.premise? m φ P κ = some ψ) (d : Proves C .all [] H ψ) :
    Proves C .all [] H (.modal m P κ φ) := by
  cases P with
  | nil => cases h
  | cons s ω =>
    obtain ⟨s', _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact s'.2 H m ω κ φ d

/-- `Seq.runK` with the plan `u` and the closer of `sol_prove`, `leafS`: `n` bounds a path, `b`
the walk, `k` is the largest index `H` binds. -/
def runK (u : Plan C) : Nat → {Γ : Ctx} → Hyps C [] Γ → Nat → Fml C Γ → Nat →
    Option (List (SLeaf C) × Nat)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, 0 => none
  | n + 1, _, H, k, φ, b + 1 =>
    match φ with
    | .tt => cond H.boxOnly (some ([], b)) ((leafS H .tt).map (·, b))
    | .imp a ψ => runK u n (H.pre a) (max k a.maxIdx) ψ b
    | .upd m U ψ => runK u n (H.upd m U) (max k U.maxIdx) ψ b
    | .all x p ψ => runK u n (H.all x p) (max k x.idx) ψ b
    | .bind m x t ψ => runK u n (H.bind m x t) (max k x.idx) ψ b
    | .allocAll x A ψ => runK u n (H.allocAll x A) (max k x.idx) ψ b
    | .modal m P κ ψ => match u.premise? m ψ P κ with
      | some χ => runK u n H k χ b
      | none => Seq.modal .all (fun H k φ b => runK u n H k φ b) refuteLanded m H k P κ ψ b
    | φ => (leafS H φ).map (·, b)

/-- **The walk is a derivation**, its leaves proved. -/
theorem runK_sound {u : Plan C} : ∀ (n : Nat) {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) (b : Nat)
    (ls : List (SLeaf C)) (b' : Nat), runK u n H H.maxIdxH φ b = some (ls, b') →
      (∀ l ∈ ls, Proves C .all [] l.2.1 l.2.2) → Proves C .all [] H φ
  | 0, _, _, _, _, _, _, h, _ => by simp only [runK, reduceCtorEq] at h
  | _ + 1, _, _, _, 0, _, _, h, _ => by simp only [runK, reduceCtorEq] at h
  | n + 1, _, H, φ, b + 1, ls, b', h, hl => by
    have ih := fun {Γ : Ctx} => @runK_sound u n Γ
    cases φ with
    | tt =>
      cases hb : H.boxOnly
      · exact leaf_sound leafS_sound (b := b) (by simpa only [runK, hb, cond_false] using h) hl
      · exact .closeTrue hb
    | imp a ψ => exact .intro (ih _ _ _ _ _ h hl)
    | upd m U ψ => exact .updIntro (ih _ _ _ _ _ h hl)
    | all x p ψ => exact .allIntro (ih _ _ _ _ _ h hl)
    | bind m x t ψ => exact .bindIntro (ih _ _ _ _ _ h hl)
    | allocAll x A ψ => exact .allocIntro (ih _ _ _ _ _ h hl)
    | modal m Q κ ψ =>
      simp only [runK] at h
      split at h
      · rename_i χ hχ
        exact Plan.premise?_sound hχ (ih _ _ _ _ _ h hl)
      · cases Q with
        | nil => exact .empty (ih _ _ _ _ _ h hl)
        | cons s ω =>
          simp only [Seq.modal] at h
          split at h
          · rename_i p hp
            rw [← Hyps.fresh_eq_freshK] at hp
            exact premise_sound ih (fun {_} H c h {_ _} live => refuteLanded_sound H c h live)
              H m s ω κ ψ p hp h hl
          · cases h
    | eq | wellFormed | not | and | havoc | anon | grow => exact leaf_sound leafS_sound h hl

/-- The leaves the walk of `⊢ φ` leaves, `steps` its bounds. -/
def run (u : Plan C) (steps : Nat) (φ : Fml C []) : Option (List (SLeaf C)) :=
  (runK u steps .nil 0 φ steps).map (·.1)

/-- **`⊢ φ` from the walk's leaves**, each proved: `ls` is read off the proofs `hl`, and the
kernel evaluates the walk (`h`). -/
theorem proves_of_run (u : Plan C) {φ : Fml C []} {ls : List (SLeaf C)}
    (hl : ∀ l ∈ ls, Proves C .all [] l.2.1 l.2.2) (h : run u 512 φ = some ls) :
    Proves C .all [] .nil φ := by
  obtain ⟨⟨ls', b'⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
  cases he
  exact runK_sound _ .nil φ _ _ _ hr hl

/-! ## The end of the rule's scope

Past the loop the rule leaves an update that pops nothing (`.pop .capture .refl`), which the
leaves of a program with the turn written out in it do not have. -/

/-- The leaf `H ⊢ φ` with an update that pops nothing `n` entries before the end of its
context; the leaf itself where the context has no such place in its last block. -/
def withPop (m : Modality) : Nat → {Γ : Ctx} → Hyps C [] Γ → Hyps C [] Γ
  | 0, _, H => .upd H m (.pop .nil .refl)
  | n + 1, _, .pre H a => .pre (withPop m n H) a
  | n + 1, _, .upd H m' U => .upd (withPop m n H) m' U
  | n + 1, _, .bind H m' x t => .bind (withPop m n H) m' x t
  | _ + 1, _, H => H

theorem holds_withPop (m : Modality) (n : Nat) {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ)
    (σ : State C []) (h : holds σ (H.wrap φ)) : holds σ ((withPop m n H).wrap φ) := by
  fun_induction withPop m n H with
  | case1 =>
    rename_i H
    exact H.wrap_mono (ψ := .upd m (.pop .nil .refl) φ)
      (fun τ hτ => (holds_upd_popNil m .refl τ φ).2 hτ) σ h
  | case5 => exact h
  | _ => rename_i ih; exact ih _ h

theorem addPop (n : Nat) {Γ : Ctx} {H : Hyps C [] Γ} {φ : Fml C Γ} (d : Proves C .all [] H φ)
    (hm : ((withPop .box n H).wrap φ).modalFree = true) : Proves C .all [] (withPop .box n H) φ :=
  .closeHolds (fun σ => holds_withPop .box n H φ σ (d.sound σ)) hm

/-! ## Plans -/

/-- Every loop with a written invariant is annotated `unwind k` instead. -/
def bounded (k : Nat) : Plan C := fun _ _ _ _ _ => some (0, .unwind k)

/-- One turn of a loop `while (x || r)` with the invariant `I`, a lowered `do … while` with
its flag `x`, the loop left with `I && !x`; that loop keeps its invariant.  An invariant
of the form `_ && !_` counts as such a loop left, so a written one of that form gets no turn. -/
def pastFirst : Plan C := fun I dec brk qs c =>
  match I with
  | .binop .and _ _ _ (.unop .not _ _ _) => none
  | I => (LoopsDoWhile.firstFlag c).map fun x => (1, .inv (.binop (p := .bool) .and rfl rfl I
      (.unop (p := .bool) .not rfl rfl (.simple (.local x)))) dec brk qs)

end Solidity.Taclets.Remaining.LoopsDoWhileJumps
