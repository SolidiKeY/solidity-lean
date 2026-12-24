import Solidity.Site.Playground.GoalProof.Transport.Term

/-! # Updates land alike in a contract with other functions

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-contract-transport`).
`unstate` undoes `state` (`state_unstate`, `unstate_state`); `upd_afterT`: what a
mapped update leaves of the mapped state is what the original leaves, carried
over. -/

namespace Solidity.Site.Playground.GoalProof.Transport

open Solidity

variable {C : Contract} (fs : List (Name × FunDecl)) {Γ Δ : Ctx} {H : HTy}

/-! ## Back to the first contract -/

def unenv (e : TEnv (withFuns C fs) H Γ) : TEnv C H Γ := env (C := withFuns C fs) C.funs e

/-- A state of the second contract carried back. -/
def unstate (σ : State (withFuns C fs) Γ) : State C Γ := state (C := withFuns C fs) C.funs σ

theorem den_den (t : LTy) (v : t.TDenote C H) :
    (den (C := withFuns C fs) C.funs t (den fs t v) : t.TDenote C H) = v := by
  cases t with
  | alias R => cases (v : Option _) <;> rfl
  | _ => rfl

theorem unenv_env : {Γ : Ctx} → (e : TEnv C H Γ) → unenv fs (env fs e) = e
  | [], _ => rfl
  | t :: _, e => Prod.ext (den_den fs t e.1) (unenv_env e.2)

theorem unstate_state (σ : State C Γ) : unstate fs (state fs σ) = σ :=
  congrArg (fun e => (⟨σ.storage, σ.H, σ.heap, e, σ.net, σ.selfBalance, σ.tx⟩ : State C Γ))
    (unenv_env fs σ.env)

theorem state_unstate (σ : State (withFuns C fs) Γ) : state fs (unstate fs σ) = σ :=
  unstate_state (C := withFuns C fs) C.funs σ

theorem state_inj {σ τ : State C Γ} (h : state fs σ = state fs τ) : σ = τ := by
  rw [← unstate_state fs σ, h, unstate_state]

/-- Every state of the second contract is a carried one. -/
theorem forall_state {p : State (withFuns C fs) Γ → Prop} :
    (∀ σ, p σ) ↔ ∀ σ : State C Γ, p (state fs σ) :=
  ⟨fun h _ => h _, fun h σ => state_unstate fs σ ▸ h (unstate fs σ)⟩

/-! ## Right-hand sides and global parts -/

def lden : (t : LTy) → t.VDen C → t.VDen (withFuns C fs)
  | .alias _, a => a.map (sref fs)
  | .val _, v | .mem _, v | .old, v | .oldNet, v | .kint, v => v

theorem lden_inj {t : LTy} {v w : t.VDen C} (h : lden fs t v = lden fs t w) : v = w := by
  cases t with
  | alias R =>
    revert h
    cases (v : Option _) <;> cases (w : Option _) <;> intro h
    · rfl
    · cases h
    · cases h
    · exact congrArg (fun a : Option (SRef (withFuns C fs) (.ref R)) =>
        a.map fun r => (⟨r.root, r.hroot, r.path⟩ : SRef C (.ref R))) h
  | _ => exact h

theorem getV_state (σ : State C Γ) {t : LTy} (i : Idx Γ t) :
    (state fs σ).getV i = lden fs t (σ.getV i) := by
  show LTy.VDen.ofT t (TEnv.get i (env fs σ.env)) = _
  rw [get_env]
  cases t <;> rfl

theorem rhs_eval (σ : State C Γ) {t : LTy} (r : Rhs C Γ t) :
    (rhs fs r).eval (state fs σ) = (r.eval σ).map (lden fs t) := by
  rw [Rhs.eval_eq_evalM, Rhs.eval_eq_evalM]
  cases r <;> simp only [rhs, Rhs.evalM, tm_eval] <;> first
    | rfl
    | (rename_i x; cases x.eval σ <;> rfl)

def gmap (g : GlobT C H) : GlobT (withFuns C fs) H := ⟨state fs g.1, g.2⟩

theorem updElem_globT (σ : State C Γ) (e : UpdElem C Γ Δ) (g : GlobT C σ.H) :
    (updElem fs e).globT (state fs σ) (gmap fs g) = (e.globT σ g).map (gmap fs) := by
  rw [UpdElem.globT_eq_globTM, UpdElem.globT_eq_globTM]
  cases e with
  | «local» i r =>
    simp only [updElem, UpdElem.globTM, rhs_eval]
    cases r.eval σ <;> rfl
  | storage a | memory a | setBalance a =>
    simp only [updElem, UpdElem.globTM, tm_eval]
    cases a.eval σ <;> rfl
  | selfBalance op a =>
    simp only [updElem, UpdElem.globTM, tm_eval]
    cases a.eval σ with
    | none => rfl
    | some v =>
      show Option.bind (PrimTy.uint.ofInt? (op.apply σ.selfBalance.1 v.1)) _ =
        Option.map _ (Option.bind (PrimTy.uint.ofInt? (op.apply σ.selfBalance.1 v.1)) _)
      cases PrimTy.uint.ofInt? (op.apply σ.selfBalance.1 v.1) <;> rfl
  | net r op a | pay r a | netMt r a =>
    simp only [updElem, UpdElem.globTM, tm_eval]
    cases r.eval σ <;> cases a.eval σ <;> rfl

theorem upd_globT (σ : State C Γ) : {Δ : Ctx} → (U : Upd C Γ Δ) →
    (upd fs U).globT (state fs σ) = (U.globT σ).map (gmap fs)
  | _, .nil => rfl
  | _, .snoc U e => by
    show ((upd fs U).globT (state fs σ)).bind _ = Option.map _ ((U.globT σ).bind _)
    rw [upd_globT σ U]
    cases U.globT σ with
    | none => rfl
    | some g => exact updElem_globT fs σ e g
  | _, .decl U _ r => by
    show ((upd fs U).globT (state fs σ)).bind (fun g => ((rhs fs r).eval (state fs σ)).bind _) =
      Option.map _ ((U.globT σ).bind _)
    rw [upd_globT σ U, rhs_eval]
    cases U.globT σ <;> cases r.eval σ <;> rfl
  | _, .pop U _ => upd_globT σ U
  | _, .drop U _ => upd_globT σ U

/-! ## Out of gas -/

theorem rhs_exhB (σ : State C Γ) {t : LTy} (r : Rhs C Γ t) :
    (rhs fs r).exhB (state fs σ) = r.exhB σ := by
  cases r <;> first | rfl | exact tm_exhB fs σ _

theorem updElem_exhB (σ : State C Γ) (e : UpdElem C Γ Δ) :
    (updElem fs e).exhB (state fs σ) = e.exhB σ := by
  cases e <;> simp only [updElem, UpdElem.exhB, tm_exhB, tm_eval, rhs_exhB, Option.isSome_map]

theorem updElem_okB (σ : State C Γ) (e : UpdElem C Γ Δ) :
    (updElem fs e).okB (state fs σ) = e.okB σ := by
  cases e with
  | selfBalance op a =>
    simp only [updElem, UpdElem.okB, tm_eval]
    cases a.eval σ <;> rfl
  | _ => simp only [updElem, UpdElem.okB, tm_eval, rhs_eval, Option.isSome_map]

theorem upd_exhAny (σ : State C Γ) : {Δ : Ctx} → (U : Upd C Γ Δ) →
    (upd fs U).exhAny (state fs σ) = U.exhAny σ
  | _, .nil => rfl
  | _, .snoc U e => by simp only [upd, Upd.exhAny, upd_exhAny σ U, updElem_exhB]
  | _, .decl U _ r => by simp only [upd, Upd.exhAny, upd_exhAny σ U, rhs_exhB]
  | _, .pop U _ | _, .drop U _ => upd_exhAny σ U

theorem upd_exhOk (σ : State C Γ) : {Δ : Ctx} → (U : Upd C Γ Δ) →
    (upd fs U).exhOk (state fs σ) = U.exhOk σ
  | _, .nil => rfl
  | _, .snoc U e => by simp only [upd, Upd.exhOk, upd_exhOk σ U, updElem_exhB, updElem_okB]
  | _, .decl U _ r => by
    simp only [upd, Upd.exhOk, upd_exhOk σ U, rhs_exhB, rhs_eval, Option.isSome_map]
  | _, .pop U _ | _, .drop U _ => upd_exhOk σ U

theorem upd_exh (σ : State C Γ) (U : Upd C Γ Δ) :
    (upd fs U).exh (state fs σ) = U.exh σ := by
  simp only [Upd.exh, upd_exhAny, upd_exhOk]

/-! ## Landing -/

def hmap {t : LTy} : Held C Γ t → Held (withFuns C fs) Γ t
  | .pos i => .pos i
  | .rhs r => .rhs (rhs fs r)

theorem upd_held : {Δ : Ctx} → (U : Upd C Γ Δ) → {t : LTy} → (i : Idx Δ t) →
    (upd fs U).held i = hmap fs (U.held i)
  | _, .nil, _, _ => rfl
  | _, .snoc U e, t, i => by
    cases e with
    | «local» k r =>
      show Subst.set (upd fs U).held k (rhs fs r) i = hmap fs (Subst.set U.held k r i)
      unfold Subst.set
      split
      · rename_i h
        generalize Idx.ty_eq_of_toNat h = e
        subst e
        rfl
      · exact upd_held U i
    | _ => exact upd_held U i
  | _, .decl U _ _, _, i => by
    cases i with
    | here => rfl
    | there j => exact upd_held U j
  | _, .pop U h, _, i => upd_held U (i.ext h)
  | _, .drop U h, _, i => upd_held U (i.wk h)

theorem hmap_ok (σ : State C Γ) (σ' : State C Δ) {t : LTy} (i : Idx Δ t) (h : Held C Γ t) :
    Held.OK (state fs σ) (state fs σ') i (hmap fs h) ↔ Held.OK σ σ' i h := by
  cases h with
  | pos j =>
    show (state fs σ').getV i = (state fs σ).getV j ↔ σ'.getV i = σ.getV j
    rw [getV_state, getV_state]
    exact ⟨lden_inj fs, congrArg _⟩
  | rhs r =>
    show (rhs fs r).eval (state fs σ) = some ((state fs σ').getV i) ↔ r.eval σ = some (σ'.getV i)
    rw [rhs_eval, getV_state]
    constructor
    · intro h
      obtain ⟨v, hv, hw⟩ := Option.map_eq_some_iff.1 h
      rw [hv, lden_inj fs hw]
    · intro h; rw [h]; rfl

theorem upd_lands (σ : State C Γ) (U : Upd C Γ Δ) (g : GlobT C σ.H) (σ' : State C Δ)
    (hg : U.globT σ = some g) :
    (upd fs U).Lands (state fs σ) (gmap fs g) (state fs σ') ↔ U.Lands σ g σ' := by
  have hg' : (upd fs U).globT (state fs σ) = some (gmap fs g) := by rw [upd_globT, hg]; rfl
  constructor
  · rintro ⟨-, h₂, h₃⟩
    exact ⟨hg, state_inj fs (σ := σ'.glob) h₂,
      fun i => (hmap_ok fs σ σ' i _).1 (upd_held fs U i ▸ h₃ i)⟩
  · rintro ⟨-, h₂, h₃⟩
    exact ⟨hg', congrArg (state fs) h₂,
      fun i => (upd_held fs U i).symm ▸ (hmap_ok fs σ σ' i _).2 (h₃ i)⟩

/-- **After the mapped update, what holds after the update**, carried over. -/
theorem upd_afterT (m : Modality) (σ : State C Γ) (U : Upd C Γ Δ)
    {p : State C Δ → Prop} {p' : State (withFuns C fs) Δ → Prop}
    (hp : ∀ σ', p' (state fs σ') ↔ p σ') :
    (upd fs U).afterT m (state fs σ) p' ↔ U.afterT m σ p := by
  cases hg : U.globT σ with
  | none =>
    have hg' : (upd fs U).globT (state fs σ) = none := by rw [upd_globT, hg]; rfl
    unfold Upd.afterT
    rw [hg, hg', upd_exh]
  | some g =>
    have hg' : (upd fs U).globT (state fs σ) = some (gmap fs g) := by rw [upd_globT, hg]; rfl
    unfold Upd.afterT
    rw [hg, hg']
    refine (forall_state fs).trans (forall_congr' fun σ' => ?_)
    exact imp_congr (upd_lands fs σ U g σ' hg) (hp σ')

end Solidity.Site.Playground.GoalProof.Transport
