import Solidity.Tools.Counterexample
import Solidity.Taclets.Remaining.ComposedCallReceiver.Cut

/-!
# Refuting a walk's leaf past an invariant's havoc

`sol_refute` keeps the locals as they are at `{anon(xs)}` (`Fml.eval3C`), so it finds no
counterexample to a leaf that fails only at another loop head.  `fails` evaluates a leaf
with the havocked value locals set to a chosen `pick`.
-/

namespace Solidity.Taclets.Remaining.LoopsDoWhile

open Solidity Solidity.Tools

variable {C : Contract}

open Lean Elab Term in
/-- `literal% f.problem`: the formula an import's obligation is, as a term with code. -/
elab "literal% " t:term : term => do Symex.evaluable (← elabTerm t none)

/-- A value for a hidden binder: `pick`'s, unset for an alias or a memory local, `σ`'s
storage and ledger for a snapshot (as `TDom.bind`). -/
def bound (pick : (p : PrimTy) → p.Denote) {Γ : Ctx} (σ : State C Γ) :
    (t : LTy) → t.TDenote C σ.H
  | .val p => pick p
  | .alias _ | .mem _ => none
  | .old => σ.storage
  | .oldNet => σ.net
  | .kint => (pick .int).1

/-- What `{anon(xs)}` leaves in a local: `pick`'s in a value local, any other as it is. -/
def picked (pick : (p : PrimTy) → p.Denote) {Γ : Ctx} (σ : State C Γ) :
    (x : (t : LTy) × Idx Γ t) → x.1.TDenote C σ.H
  | ⟨.val p, _⟩ => pick p
  | ⟨.alias _, i⟩ | ⟨.mem _, i⟩ | ⟨.old, i⟩ | ⟨.oldNet, i⟩ | ⟨.kint, i⟩ => TEnv.get i σ.env

/-- Whether `φ` is seen to fail in `σ`: through its premises, updates, binders and
`{anon(xs)}`, each value `pick`'s, then as `Fml.eval3` says. -/
def fails (pick : (p : PrimTy) → p.Denote) : {Γ : Ctx} → State C Γ → Fml C Γ → Bool
  | _, σ, .imp a φ => a.eval3 (fun _ => []) σ = .tt && fails pick σ φ
  | _, σ, .upd _ U φ => ((U.applyV σ).bind σ.lift?).elim false (fails pick · φ)
  | _, σ, .all _ p φ => fails pick (σ.push (t := .val p) (pick p)) φ
  | _, σ, .bind _ _ t φ => fails pick (σ.push (bound pick σ t)) φ
  | _, σ, .anon xs φ => fails pick (σ.anon xs (picked pick σ)) φ
  | _, σ, φ => φ.eval3 (fun _ => []) σ = .ff

/-- A formula seen to fail fails. -/
theorem fails_sound (pick : (p : PrimTy) → p.Denote) : {Γ : Ctx} → (φ : Fml C Γ) →
    ∀ σ : State C Γ, fails pick σ φ = true → ¬ holds σ φ
  | _, .imp a φ, σ, h => by
    obtain ⟨ha, hφ⟩ := Bool.and_eq_true_iff.1 h
    exact fun hh => fails_sound pick φ σ hφ (hh ((a.eval3_sound _ σ).1 (of_decide_eq_true ha)))
  | _, .upd m U φ, σ, h => by
    unfold fails at h
    show ¬ U.afterT m σ (holds · φ)
    rw [Upd.afterT_applyV]
    cases hU : (U.applyV σ).bind σ.lift? with
    | none => rw [hU] at h; cases h
    | some σ' =>
      rw [hU] at h
      obtain ⟨τ, hτ, hl⟩ := Option.bind_eq_some_iff.1 hU
      obtain ⟨hg, hl'⟩ := State.lift?_spec hl
      rw [hτ]
      exact fun hall => fails_sound pick φ σ' h (hall σ' hg hl')
  | _, .all _ p φ, σ, h => fun hh => fails_sound pick φ _ h (hh (pick p))
  | _, .bind _ _ t φ, σ, h => fun hh => fails_sound pick φ _ h (hh (bound pick σ t))
  | _, .anon xs φ, σ, h => fun hh => fails_sound pick φ _ h (hh (picked pick σ))
  | _, .tt, σ, h | _, .eq .., σ, h | _, .wellFormed _, σ, h | _, .not _, σ, h
  | _, .and .., σ, h | _, .modal .., σ, h | _, .havoc _, σ, h
  | _, .allocAll .., σ, h | _, .grow _, σ, h => (Fml.eval3_sound _ _ σ).2 (of_decide_eq_true h)

/-- The leaves `sol_prove (steps := 512)` meets, those it closes by itself among them, each
with its context in front. -/
def walkLeaves (φ : Fml C []) : List (Fml C []) :=
  (ComposedCallReceiver.leafFmls 512 φ).getD []

/-- A closed formula seen to fail is not derivable. -/
theorem not_proves_of_fails {φ : Fml C []} (pick : (p : PrimTy) → p.Denote) (σ : State C [])
    (h : fails pick σ φ = true) : ¬ Proves C .all [] .nil φ :=
  Proves.not_of_not_valid fun hv => fails_sound pick φ σ h (hv σ)

/-- The value locals of a loop head: the `uint`s `u`, the `int`s `0`, the `bool`s `true`
(the `first` flag). -/
def head (u : Int) : (p : PrimTy) → p.Denote
  | .bool => true
  | .uint => uintD u
  | .int => PrimTy.dflt .int

/-- `sol_refute`'s first state: the default storage. -/
def σ₀ (C : Contract) : State C [] := ({ st := Storage.init C, args := [] } : Cand C).tstate _

end Solidity.Taclets.Remaining.LoopsDoWhile
