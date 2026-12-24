import Solidity.Site.Playground.GoalProof.Transport.Callback
import Solidity.Site.PlaygroundDraft

/-! # A formula holds alike in a contract with other functions

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-contract-transport`).
`frames_exec` carries the runs of frames; `fml_holdsC` reads a mapped formula in
a mapped state; `holds_fml`: `Holds (fml fs φ) ↔ Holds φ`. -/

namespace Solidity.Site.Playground.GoalProof.Transport

open Solidity

variable {C : Contract} {fs : List (Name × FunDecl)} {Γ Γ₀ Δ : Ctx} {H : HTy} {pay : Bool}

/-! ## Frames -/

variable (fs) in
theorem thin_env : {Γ Δ : Ctx} → (h : Thin Γ Δ) → (e : TEnv C H Δ) →
    TEnv.thin h (env fs e) = env fs (TEnv.thin h e)
  | _, _, .refl, _ => rfl
  | _, _, .drop h, e => thin_env h e.2
  | _, _, .keep h, e => congrArg (Prod.mk _) (thin_env h e.2)

variable (fs) in
/-- Frames that run alike, frame by frame. -/
inductive RelF {Γ₀ : Ctx} : {Γ : Ctx} → Frames C Γ Γ₀ → Frames (withFuns C fs) Γ Γ₀ → Prop where
  | nil : RelF .nil .nil
  | seq {Γ Γ₁ : Ctx} {P : Prog C Γ Γ₁} {Q : Prog (withFuns C fs) Γ Γ₁} {κ : Frames C Γ₁ Γ₀}
      {κ' : Frames (withFuns C fs) Γ₁ Γ₀} : RelP fs P Q → RelF κ κ' → RelF (.seq P κ) (.seq Q κ')
  | pop {Γ Γ' : Ctx} {b : BlockKind} {h : Ext Γ Γ'} {κ : Frames C Γ Γ₀}
      {κ' : Frames (withFuns C fs) Γ Γ₀} : RelF κ κ' → RelF (.pop b h κ) (.pop b h κ')
  | drop {Γ Γ' : Ctx} {h : Thin Γ Γ'} {κ : Frames C Γ Γ₀}
      {κ' : Frames (withFuns C fs) Γ Γ₀} : RelF κ κ' → RelF (.drop h κ) (.drop h κ')

theorem RelF.symm {κ : Frames C Γ Γ₀} {κ' : Frames (withFuns C fs) Γ Γ₀} (r : RelF fs κ κ') :
    RelF (C := withFuns C fs) C.funs κ' κ := by
  induction r with
  | nil => exact .nil
  | seq h _ ih => exact .seq h.symm ih
  | pop _ ih => exact .pop ih
  | drop _ ih => exact .drop ih

theorem relF_frames : {Γ : Ctx} → (κ : Frames C Γ Γ₀) → RelF fs κ (frames fs κ)
  | _, .nil => .nil
  | _, .seq P κ => .seq (relP_prog fs P) (relF_frames κ)
  | _, .pop _ _ κ => .pop (relF_frames κ)
  | _, .drop _ κ => .drop (relF_frames κ)

theorem execF_env {τ : State C Γ} {e : TEnv (withFuns C fs) τ.H Γ}
    {κ : Frames (withFuns C fs) Γ Γ₀} {o : COut (withFuns C fs) τ.H Γ₀} (he : e = env fs τ.env)
    (h : ExecF (topInv _ pay) (state fs τ) κ o) :
    ExecF (topInv _ pay) (⟨τ.storage, τ.H, τ.heap, e, τ.net, τ.selfBalance, τ.tx⟩ :
      State (withFuns C fs) Γ) κ o := he ▸ h

theorem execF_env_eq {τ : State C Γ} {e : TEnv C τ.H Γ} {κ : Frames C Γ Γ₀} {o : COut C τ.H Γ₀}
    (he : e = τ.env)
    (h : ExecF (topInv _ pay) (⟨τ.storage, τ.H, τ.heap, e, τ.net, τ.selfBalance, τ.tx⟩ :
      State C Γ) κ o) : ExecF (topInv _ pay) τ κ o := by subst he; exact h

/-- A run of frames, carried over, is one of related frames. -/
theorem RelF.exec {σ : State C Γ} {κ : Frames C Γ Γ₀} {o : COut C σ.H Γ₀}
    (h : ExecF (topInv C pay) σ κ o) : ∀ {κ' : Frames (withFuns C fs) Γ Γ₀}, RelF fs κ κ' →
      ExecF (topInv _ pay) (state fs σ) κ' (cout fs o) := by
  induction h with
  | nil => intro _ r; cases r; exact .nil
  | seq hP _ ih =>
    rename_i o₁ _ _
    intro _ r
    cases r with
    | seq hr r =>
      rw [← cout_map (f' := Out.cat (out fs o₁)) fun _ => rfl]
      exact .seq (RelP.exec hP hr) (ih r)
  | seqHalt hP => intro _ r; cases r with | seq hr _ => exact .seqHalt (RelP.exec hP hr)
  | seqViolated hP => intro _ r; cases r with | seq hr _ => exact .seqViolated (RelP.exec hP hr)
  | @pop _ _ σ _ h _ _ _ ih =>
    intro _ r
    cases r with
    | pop r => exact .pop (execF_env (τ := σ.drop h) (drop_env fs h σ.env) (ih r))
  | @drop _ _ σ h _ _ _ ih =>
    intro _ r
    cases r with
    | drop r => exact .drop (execF_env (τ := σ.thin h) (thin_env fs h σ.env) (ih r))

theorem frames_exec (κ : Frames C Γ Γ₀) {σ : State C Γ} (o : COut C σ.H Γ₀) :
    ExecF (topInv _ pay) (state fs σ) (frames fs κ) (cout fs o) ↔ ExecF (topInv C pay) σ κ o := by
  refine ⟨fun h => ?_, fun h => RelF.exec h (relF_frames κ)⟩
  have := RelF.exec (C := withFuns C fs) (fs := C.funs) h (relF_frames κ).symm
  rw [out_back'] at this
  exact execF_env_eq (unenv_env fs σ.env) this

/-! ## Formulas -/

theorem forall_cout {p : COut (withFuns C fs) H Γ → Prop} :
    (∀ o, p o) ↔ ∀ o : COut C H Γ, p (cout fs o) :=
  ⟨fun h _ => h _, fun h o => out_back' (C := withFuns C fs) (fs := C.funs) o ▸ h _⟩

theorem forall_den {t : LTy} {p : t.TDenote (withFuns C fs) H → Prop} :
    (∀ v, p v) ↔ ∀ v : t.TDenote C H, p (den fs t v) :=
  ⟨fun h _ => h _, fun h v => den_den (C := withFuns C fs) C.funs t v ▸ h _⟩

theorem cout_after {m : Modality} {p : State C Γ → Prop} {p' : State (withFuns C fs) Γ → Prop}
    (hp : ∀ σ, p' (state fs σ) ↔ p σ) (o : COut C H Γ) :
    (cout fs o).after m p' ↔ o.after m p := by
  cases o with
  | ok o => exact hp o.st
  | halt | violated => exact Iff.rfl

theorem cout_thenF {m : Modality} {κ : Frames C Γ Γ₀} {p : State C Γ₀ → Prop}
    {p' : State (withFuns C fs) Γ₀ → Prop} (hp : ∀ σ, p' (state fs σ) ↔ p σ) (o : COut C H Γ) :
    (cout fs o).thenF (topInv _ pay) (frames fs κ) m p' ↔ o.thenF (topInv C pay) κ m p := by
  cases o with
  | ok o =>
    exact forall_cout.trans (forall_congr' fun o' => imp_congr (frames_exec κ o') (cout_after hp o'))
  | halt | violated => exact Iff.rfl

theorem foldl_env (xs : List ((t : LTy) × Idx Γ t))
    (b : (x : (t : LTy) × Idx Γ t) → x.1.TDenote C H) : ∀ e : TEnv C H Γ,
    xs.foldl (fun e x => TEnv.set x.2 (den fs x.1 (b x)) e) (env fs e) =
      env fs (xs.foldl (fun e x => TEnv.set x.2 (b x) e) e) := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro e
    rw [List.foldl_cons, List.foldl_cons, set_env, ih]

theorem anon_state (σ : State C Γ) (xs : List ((t : LTy) × Idx Γ t))
    (b : (x : (t : LTy) × Idx Γ t) → x.1.TDenote C σ.H) :
    (state fs σ).anon xs (fun x => den fs x.1 (b x)) = state fs (σ.anon xs b) :=
  congrArg (fun e => (⟨σ.storage, σ.H, σ.heap, e, σ.net, σ.selfBalance, σ.tx⟩ :
    State (withFuns C fs) Γ)) (foldl_env xs b σ.env)

/-- **A mapped formula in a mapped state holds when the formula holds in the state.** -/
theorem fml_holdsC : {Γ : Ctx} → (φ : Fml C Γ) → ∀ σ : State C Γ,
    holdsC .tt pay (state fs σ) (fml fs φ) ↔ holdsC .tt pay σ φ
  | _, .tt, _ => Iff.rfl
  | _, .eq a b, σ => by
    show (tm fs a).denote (state fs σ) = (tm fs b).denote (state fs σ) ↔ a.denote σ = b.denote σ
    rw [tm_denote, tm_denote]
    exact Iff.rfl
  | _, .wellFormed s, σ => by
    show (∃ st, (tm fs s).eval (state fs σ) = some st ∧ st.wtB = true) ↔
      ∃ st, s.eval σ = some st ∧ st.wtB = true
    rw [tm_eval]
    cases s.eval σ <;> exact Iff.rfl
  | _, .not φ, σ => not_congr (fml_holdsC φ σ)
  | _, .and φ ψ, σ => and_congr (fml_holdsC φ σ) (fml_holdsC ψ σ)
  | _, .imp φ ψ, σ => imp_congr (fml_holdsC φ σ) (fml_holdsC ψ σ)
  | _, .upd m U φ, σ => upd_afterT fs m σ U (fml_holdsC φ)
  | _, .modal _ P _ φ, _ => forall_cout.trans (forall_congr' fun o =>
      imp_congr (prog_exec P o) (cout_thenF (fml_holdsC φ) o))
  | _, .havoc φ, σ => forall_congr' fun st => forall_congr' fun nt => forall_congr' fun sb =>
      fml_holdsC φ (σ.havoc st nt sb)
  | _, .all _ p φ, σ => forall_congr' fun v : p.Denote => fml_holdsC φ (σ.push (t := .val p) v)
  | _, .bind _ _ _ φ, σ => forall_den.trans (forall_congr' fun v => fml_holdsC φ (σ.push v))
  | _, .anon xs φ, σ => by
    refine Iff.trans ⟨fun h b => ?_, fun h b => ?_⟩ (forall_congr' fun b => fml_holdsC φ (σ.anon xs b))
    · rw [← anon_state]; exact h _
    · have := h fun x => den (C := withFuns C fs) C.funs x.1 (b x)
      rw [← anon_state] at this
      rw [show b = fun x => den fs x.1 (den (C := withFuns C fs) C.funs x.1 (b x)) from
        funext fun x => (den_den (C := withFuns C fs) C.funs x.1 (b x)).symm]
      exact this
  | _, .allocAll _ A φ, σ => forall_congr' fun o : MObj σ.H A => by
    refine Iff.trans (iff_of_eq (congrArg (fun e : TEnv (withFuns C fs) (σ.alloc o).1.H _ =>
      holdsC .tt pay ((⟨σ.storage, _, (σ.alloc o).1.heap, e, σ.net, σ.selfBalance, σ.tx⟩ :
        State (withFuns C fs) _).push (t := .mem A) (some (σ.alloc o).2)) (fml fs φ)) (wk_env fs (List.prefix_append σ.H _) _ σ.env))) ?_
    exact fml_holdsC φ ((σ.alloc o).1.push (t := .mem A) (some (σ.alloc o).2))
  | _, .grow φ, σ => forall_congr' fun g => imp_congr Iff.rfl (by
    refine Iff.trans (iff_of_eq (congrArg (fun e => holdsC .tt pay (⟨σ.storage, _, g.heap, e, σ.net,
      σ.selfBalance, σ.tx⟩ : State (withFuns C fs) _) (fml fs φ)) (wk_env fs g.ext _ σ.env))) ?_
    exact fml_holdsC φ (σ.adopt g).1)

/-- **A closed formula holds of the playground's readings in the one contract
when it does in the other.** -/
theorem holds_fml (fs : List (Name × FunDecl)) (φ : Fml C []) :
    PlaygroundDraft.Holds (fml fs φ) ↔ PlaygroundDraft.Holds φ :=
  and_congr Iff.rfl ((forall_state fs).trans (forall_congr' fun σ => fml_holdsC φ σ))

end Solidity.Site.Playground.GoalProof.Transport
