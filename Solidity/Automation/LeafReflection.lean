import Solidity.Calculus.ProvesDerive

/-!
Premise selection is an untrusted optimization: any selection is sound when
its stronger residual closes. Refusal always returns to the original closer.
Neither a negative candidate result nor failed lowering refutes the input.
-/
namespace Solidity.Automation.Leaf
open Decide
variable {C : Contract}

/-- Reflect a selected residual, retaining the existing closer's bounds. -/
def trimmed (drop : LFml C → Bool) (ψ : Fml C []) : Option Bool :=
  (ψ.toLS true SymS.init).map fun l =>
    l.boundsOk && (l.dropPrem drop).decideLift

theorem trimmed_valid {drop : LFml C → Bool} {ψ : Fml C []}
    (h : trimmed drop ψ = some true) : Fml.Valid ψ := by
  simp only [trimmed, Option.map_eq_some_iff, Bool.and_eq_true] at h
  obtain ⟨l, hl, _, hc⟩ := h
  exact Fml.Valid.of_toLS hl (fun g ν =>
    LFml.dropPrem_holds drop g l ν (LFml.decideLift_valid hc g ν))

/-- Only a successful candidate replaces the verified fallback. -/
def prefer (candidate : Option Bool) (fallback : Unit → Option Bool) : Option Bool :=
  match candidate with
  | some true => some true
  | _ => fallback ()

theorem prefer_accepts {candidate : Option Bool} {fallback : Unit → Option Bool}
    (h : fallback () = some true) : prefer candidate fallback = some true := by
  cases candidate with
  | none => exact h
  | some b => cases b <;> simp only [prefer, h]

theorem prefer_refusal {candidate : Option Bool} {fallback : Unit → Option Bool}
    (h : candidate ≠ some true) : prefer candidate fallback = fallback () := by
  cases candidate with
  | none => rfl
  | some b => cases b <;> simp_all only [prefer, ne_eq, not_true_eq_false]

/-- Generalized trimmed leaf checking, with the original clean-tail path intact. -/
def check (drop : LFml C → Bool) (ψ : Fml C []) : Option Bool :=
  prefer (trimmed drop ψ) (fun _ => Seq.checkCore ψ)

theorem check_accepts {drop : LFml C → Bool} {ψ : Fml C []}
    (h : Seq.checkCore ψ = some true) : check drop ψ = some true :=
  prefer_accepts h

theorem check_valid {drop : LFml C → Bool} {ψ : Fml C []}
    (h : check drop ψ = some true) : Fml.Valid ψ := by
  unfold check prefer at h
  split at h
  · exact trimmed_valid (by assumption)
  · exact Seq.checkCore_valid h

/-- Premise-free conclusions avoid reading irrelevant state histories. -/
def dropAll (_ : LFml C) : Bool := true

/-- The original closed-spec policy, usable without the frontend. -/
def dropTrue (P : LFml C) : Bool :=
  match P with
  | @LFml.eq _ .bool a b => a.isTT && b.isTT
  | _ => false

/-! ## Leaves that fold while their updates are pushed in

After a run of literal writes (the bytes of a revert's data, say) pushing the
updates in (`Upd.toLS`) already reads each value back as a literal.  Such a
leaf holds by its conclusion, a literal equal to itself; the refutation of a
branch the run does not take holds by its last premise, which equates two
different literals.  `folds` reads that one equation and evaluates no other
premise and no box update's guard, which `LFml.boundsOk` counts. -/

/-- Whether the two sides, pushed in, are equal literals; `none` where one
is not a literal. -/
def litEq {Γ : Ctx} {p : PrimTy} (a b : Tm C Γ (.val p)) (ρ : SymS C Γ) : Option Bool :=
  (a.toL ρ).bind fun a' => a'.litV?.bind fun x =>
    (b.toL ρ).bind fun b' => b'.litV?.map fun y => decide (x = y)

theorem litEq_denote {g₀ : State C []} {ν : AEnv} {Γ : Ctx} {ρ : SymS C Γ} {τ : State C Γ}
    (hA : Agrees g₀ ν ρ τ) {p : PrimTy} {a b : Tm C Γ (.val p)} {r : Bool}
    (h : litEq a b ρ = some r) : r = true ↔ holds τ (.eq a b) := by
  simp only [litEq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨a', ha, x, hx, b', hb, y, hy, rfl⟩ := h
  cases LTm.eq_of_litV? hx
  cases LTm.eq_of_litV? hy
  have hda : (some x : Option p.Denote) = a.eval τ := Tm.toL_drel hA a _ ha
  have hdb : (some y : Option p.Denote) = b.eval τ := Tm.toL_drel hA b _ hb
  show _ ↔ a.denote τ = b.denote τ
  rw [Tm.denote_eval τ a x hda.symm, Tm.denote_eval τ b y hdb.symm, decide_eq_true_iff]
  exact ⟨congrArg some, Option.some.inj⟩

/-- Whether a premise equates two different literals. -/
def absurdAt {Γ : Ctx} (φ : Fml C Γ) (ρ : SymS C Γ) : Bool :=
  Fml.casesOn (motive := fun Γ _ => SymS C Γ → Bool) φ
    (fun _ => false) (fun a b ρ => (litEq a b ρ).elim false (!·))
    (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ => false) (fun _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ => false) ρ

theorem absurdAt_sound {g₀ : State C []} {ν : AEnv} {Γ : Ctx} {ρ : SymS C Γ} {τ : State C Γ}
    (hA : Agrees g₀ ν ρ τ) {φ : Fml C Γ} (h : absurdAt φ ρ = true) : ¬ holds τ φ := by
  cases φ with
  | eq a b =>
    change (litEq a b ρ).elim false (!·) = true at h
    cases hl : litEq a b ρ with
    | none => rw [hl] at h; cases h
    | some r =>
      rw [hl] at h
      cases r with
      | true => cases h
      | false => exact fun hφ => Bool.false_ne_true ((litEq_denote hA hl).2 hφ)
  | _ => cases h

/-- Whether a formula is a negation, as `false` (`¬true`) is. -/
def isNot {Γ : Ctx} (φ : Fml C Γ) : Bool :=
  Fml.casesOn (motive := fun _ _ => Bool) φ
    false (fun _ _ => false) (fun _ => false) (fun _ => true) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ _ => false) (fun _ _ _ _ => false) (fun _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ => false)

/-- `folds`' compiled twin. -/
def foldsM : {Γ : Ctx} → Fml C Γ → SymS C Γ → Bool
  | _, .tt, _ => true
  | _, .eq a b, ρ => (litEq a b ρ).getD false
  | _, .and φ ψ, ρ => foldsM φ ρ && foldsM ψ ρ
  | _, .imp a ψ, ρ => bif isNot ψ then absurdAt a ρ else foldsM ψ ρ
  | _, .upd m U φ, ρ => match U.toLS ρ with
    | some p => (match m with | .diamond => p.2.isTT | .box => true) && foldsM φ p.1
    | none => false
  | _, .all _ p φ, ρ => foldsM φ (ρ.pushQ p)
  | _, .bind _ _ t φ, ρ => foldsM φ (ρ.pushB t)
  | _, _, _ => false

/-- **Whether a leaf folds**: its conclusion a literal equal to itself, or,
where it concludes a negation (a refuted branch's `false`), the premise in
front of it false on literals.  A diamond's updates must also be seen
to land; a box's need not.  By the recursor. -/
@[implemented_by foldsM]
def folds {Γ : Ctx} (φ : Fml C Γ) (ρ : SymS C Γ) : Bool :=
  @Fml.rec C (fun Γ _ => SymS C Γ → Bool)
    (fun _ => true) (fun a b ρ => (litEq a b ρ).getD false)
    (fun _ _ => false) (fun _ _ _ => false)
    (fun _ _ ihφ ihψ ρ => ihφ ρ && ihψ ρ)
    (fun a ψ _ ihψ ρ => bif isNot ψ then absurdAt a ρ else ihψ ρ)
    (fun m U _ ih ρ => match U.toLS ρ with
      | some p => (match m with | .diamond => p.2.isTT | .box => true) && ih p.1
      | none => false)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun _ p _ ih ρ => ih (ρ.pushQ p)) (fun _ _ t _ ih ρ => ih (ρ.pushB t))
    (fun _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false) _ φ ρ

theorem folds_eq_foldsM {Γ : Ctx} (φ : Fml C Γ) (ρ : SymS C Γ) : folds φ ρ = foldsM φ ρ := by
  induction φ with
  | and φ ψ ihφ ihψ => simp only [foldsM, ← ihφ, ← ihψ]; rfl
  | imp a ψ _ ihψ => simp only [foldsM, ← ihψ]; rfl
  | upd m U φ ih | all x p φ ih | bind m x t φ ih => simp only [foldsM, ← ih]; rfl
  | _ => rfl

theorem foldsM_sound {g₀ : State C []} : ∀ {Γ : Ctx} (φ : Fml C Γ) {ρ : SymS C Γ},
    foldsM φ ρ = true → ∀ (τ : State C Γ) (ν : AEnv), Agrees g₀ ν ρ τ → ρ.Fresh → holds τ φ
  | _, .tt, _, _, _, _, _, _ => trivial
  | _, .eq a b, ρ, h, _, _, hA, _ => by
    cases hl : litEq a b ρ with
    | none => rw [foldsM, hl] at h; cases h
    | some r => rw [foldsM, hl] at h; exact (litEq_denote hA hl).1 h
  | _, .and φ ψ, _, h, τ, ν, hA, hF => by
    rw [foldsM, Bool.and_eq_true] at h
    exact ⟨foldsM_sound φ h.1 τ ν hA hF, foldsM_sound ψ h.2 τ ν hA hF⟩
  | _, .imp a ψ, _, h, τ, ν, hA, hF => by
    rw [foldsM] at h
    cases hn : isNot ψ
    · rw [hn, cond_false] at h; exact fun _ => foldsM_sound ψ h τ ν hA hF
    · rw [hn, cond_true] at h; exact fun ha => absurd ha (absurdAt_sound hA h)
  | _, .upd m U φ, ρ, h, τ, ν, hA, hF => by
    rw [foldsM] at h
    split at h
    case h_2 => cases h
    rename_i p hU
    rw [Bool.and_eq_true] at h
    obtain ⟨hg, hag, hf', -⟩ := Upd.toLS_sound hA hF U hU
    refine guardM_holds (ν := ν) (g₀ := g₀) (x := none) (ψ := .tt) m U nofun hg
      (fun q hq _ σ' hσ hl => ?_) ?_
    · refine foldsM_sound (g₀ := g₀) φ h.2 σ' ν ?_ hf'
      have hl' : σ'.locV = q.2 := funext fun _ => funext fun i => hl i
      show AgreesV g₀ ν p.1 σ'.glob σ'.locV
      rw [hσ, hl']
      exact hag q hq
    · cases m with
      | box => exact fun _ => trivial
      | diamond => exact ⟨(LFml.holds_rets _ _ _).2 ⟨true, LTm.isTT_eval h.1⟩, trivial⟩
  | _, .all _ p φ, ρ, h, τ, ν, hA, hF => fun v =>
    foldsM_sound φ h (τ.push (t := .val p) v) (ν.set p ρ.next v) (hA.pushQ hF p v) (hF.pushQ p)
  | _, .bind _ _ t φ, _, h, _, _, hA, hF => fun v =>
    Fml.allB_push (ψ₁ := .tt) hA hF (fun τ' ν' hA' hF' _ => foldsM_sound φ h τ' ν' hA' hF')
      (by cases t <;> first | exact fun _ => trivial | trivial) v

/-- A leaf that folds from the starting state. -/
def folded (ψ : Fml C []) : Bool := ψ.modalFree && folds ψ SymS.init

theorem folded_valid {ψ : Fml C []} (h : folded ψ = true) : Fml.Valid ψ := by
  rw [folded, Bool.and_eq_true, folds_eq_foldsM] at h
  exact fun τ => foldsM_sound ψ h.2 τ AEnv.dflt (Agrees.init τ AEnv.dflt) SymS.Fresh.init

/-! ## A goal walked, its leaves folded

`Seq.run` walks the goal once and structurally; a leaf, and a split's refuted
branch, is folded first and read by the scoped closer only where it does not
fold.  The kernel evaluates one `Bool` on the goal as stated: no leaf is
quoted, so none is compared with the walk that made it. -/

/-- A walk's leaf: `folded`, else the scoped closer. -/
def closeLeaf {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) : Option (List Empty) :=
  bif folded (H.wrap φ) then some [] else
    match Seq.leafCheckS H φ with
    | some true => some []
    | _ => none

/-- A split's branch refuted: `folded`, else the walk's own refutation, not
asked where the condition folds to true, so that the branch is the one taken. -/
def refuteLeaf {Γ : Ctx} (H : Hyps C [] Γ) (c : Fml C Γ) : Bool :=
  folded ((H.pre c).wrap .ff) || (!folded (H.wrap c) && Seq.refuteLanded H c)

/-- **The goal closed by the walk**, at most `steps` rules long, no leaf left. -/
def walked (steps : Nat) (φ : Fml C []) : Bool :=
  (Seq.run .all closeLeaf refuteLeaf steps .nil φ steps).isSome

theorem closeLeaf_sound {R : RuleSet} {Γ : Ctx} {H : Hyps C [] Γ} {φ : Fml C Γ} {ls : List Empty}
    (h : closeLeaf H φ = some ls) : Proves C R [] H φ := by
  unfold closeLeaf at h
  cases hf : folded (H.wrap φ)
  · rw [hf, cond_false] at h
    split at h
    · exact Seq.leafCheckS_sound (by assumption)
    · cases h
  · exact .closeHolds (folded_valid hf) (Bool.and_eq_true_iff.1 hf).1

theorem walked_valid {steps : Nat} {φ : Fml C []} (h : walked steps φ = true) : Fml.Valid φ := by
  obtain ⟨⟨ls, b⟩, hr⟩ := Option.isSome_iff_exists.1 h
  refine Proves.fmlValid (R := .all) (Seq.run_sound (P := fun _ : Empty => True)
    (fun _ _ _ h _ => closeLeaf_sound h) (fun H c h _ _ live => ?_) _ _ _ _ _ _ hr
    (fun l _ => l.elim))
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact .closeHolds (folded_valid h) (Bool.and_eq_true_iff.1 h).1
  · exact Seq.refuteLanded_sound H c (Bool.and_eq_true_iff.1 h).2 live

end Solidity.Automation.Leaf
