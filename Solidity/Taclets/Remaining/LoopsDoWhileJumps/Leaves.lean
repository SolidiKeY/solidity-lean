import Solidity.Solkey.Taclets.Loops
import Solidity.Tools.Counterexample

/-! The leaves of a diagnostic walk of a problem, as closed formulas, and a certificate that
one is false.  `Fml.eval3` tries an anonymised local on its current
value alone; `fails` reads it at a value the certificate gives. -/

open Solidity Solidity.Tools

namespace Solidity.Taclets.Remaining.LoopsDoWhileJumps

variable {C : Contract}

/-- Every leaf of the walk of `φ` (`Seq.run`, 512 steps), each with its context in front.  The
closer and the branch refuter of `sol_prove` are off, so these are not the leaves it reports. -/
def leaves (φ : Fml C []) : List (Fml C []) :=
  ((Seq.run .all (fun H ψ => some [H.wrap ψ]) (fun _ _ => false) 512 .nil φ 512).map
    (·.1)).getD []

/-- The value of an anonymised local: the one `w` gives at its depth, or its current one. -/
def pick (w : List (Nat × Semantics.CallValue)) {Γ : Ctx} (σ : State C Γ) :
    (x : (t : LTy) × Idx Γ t) → x.1.TDenote C σ.H
  | ⟨.val p, i⟩ => ((w.lookup i.toNat).bind (Semantics.CallValue.as? p)).getD (TEnv.get i σ.env)
  | ⟨_, i⟩ => TEnv.get i σ.env

/-- `φ` is false in `σ`: down its quantifiers and binders (at the values of `dom`), premises, updates and
anonymised locals (at `w`), then by `Fml.eval3`. -/
def fails (dom : TDom) (w : List (Nat × Semantics.CallValue)) :
    {Γ : Ctx} → State C Γ → Fml C Γ → Bool
  | _, σ, .all _ p φ => (dom p).any fun v => fails dom w (σ.push (t := .val p) v) φ
  | _, σ, .bind _ _ t φ => (dom.bind σ t).any fun v => fails dom w (σ.push v) φ
  | _, σ, .imp a φ => decide (a.eval3 dom σ = .tt) && fails dom w σ φ
  | _, σ, .upd _ U φ => (U.applyV σ).elim false fun τ =>
      (σ.lift? τ).elim false fun σ' => fails dom w σ' φ
  | _, σ, .anon xs φ => fails dom w (σ.anon xs (pick w σ)) φ
  | _, σ, φ => decide (φ.eval3 dom σ = .ff)

/-- What `fails` finds false does not hold. -/
theorem not_holds_of_fails (dom : TDom) (w : List (Nat × Semantics.CallValue)) {Γ : Ctx}
    (σ : State C Γ) (φ : Fml C Γ) (h : fails dom w σ φ = true) : ¬ holds σ φ := by
  fun_induction fails dom w σ φ with
  | case1 _ σ _ p φ ih =>
    obtain ⟨v, _, hv⟩ := List.any_eq_true.mp h
    exact fun hall => ih v hv (hall v)
  | case2 _ σ _ _ t φ ih =>
    obtain ⟨v, _, hv⟩ := List.any_eq_true.mp h
    exact fun hall => ih v hv (hall v)
  | case3 _ σ a φ ih =>
    rw [Bool.and_eq_true] at h
    exact fun hi => ih h.2 (hi (Fml.eval3_tt (of_decide_eq_true h.1)))
  | case4 _ σ _ m U φ ih =>
    show ¬ U.afterT m σ (holds · φ)
    rw [Upd.afterT_applyV]
    cases hU : U.applyV σ with
    | none => rw [hU] at h; cases h
    | some τ =>
      rw [hU] at h
      cases hl : σ.lift? τ with
      | none => simp only [Option.elim, hl] at h; cases h
      | some σ' =>
        simp only [Option.elim, hl] at h
        obtain ⟨hg, hl'⟩ := State.lift?_spec hl
        exact fun hall => ih σ' h (hall σ' hg hl')
  | case5 _ σ xs φ ih => exact fun hall => ih h (hall _)
  | case6 => exact Fml.eval3_ff (of_decide_eq_true h)

/-- A leaf that fails in some state is not valid. -/
theorem not_valid_of_fails (dom : TDom) (w : List (Nat × Semantics.CallValue)) (σ : State C [])
    {φ : Fml C []} (h : fails dom w σ φ = true) : ¬ Fml.Valid φ :=
  fun hv => not_holds_of_fails dom w σ φ h (hv σ)

end Solidity.Taclets.Remaining.LoopsDoWhileJumps
