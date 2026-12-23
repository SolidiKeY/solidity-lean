import Solidity.Tools.Counterexample

/-!
# Refuting a leaf at chosen instances

`Fml.eval3` (`Tools/Counterexample.lean`) reads `{anon(xs)}` at the locals' present values
only, so `sol_refute` cannot reach a loop head other than the first.  `refutes` takes the
instances: a value per explicit `∀`, and per `{anon(xs)}` a value for each local it
anonymises, counted from the innermost.  `not_proves`: a sequent it refutes has no
derivation (`Proves.sound`).

`residual% leafN φ` is the sequent `sol_prove` leaves of `⊢ φ` under that name, and
`unwound% k f` the formula `f` with every invariant loop annotated `unwind k` instead.
-/

namespace Solidity.Taclets.LoopsReturn

open Solidity Solidity.Tools
open scoped Scoped

variable {C : Contract}

/-- An index's distance from the innermost local. -/
def pos : {Γ : Ctx} → {t : LTy} → Idx Γ t → Nat
  | _, _, .here => 0
  | _, _, .there i => pos i + 1

/-- The instance of `{anon(xs)}` that gives the value local at distance `n` the value
`w n` (a `bool` `false` at `0` alone), and leaves a local without one, or of another type,
as it is. -/
def inst (w : Nat → Option Int) {Γ : Ctx} (σ : State C Γ) :
    (x : (t : LTy) × Idx Γ t) → x.1.TDenote C σ.H
  | ⟨.val .bool, i⟩ => ((w (pos i)).map (· != 0)).getD (TEnv.get i σ.env)
  | ⟨.val p, i⟩ => ((w (pos i)).bind (PrimTy.ofInt? p)).getD (TEnv.get i σ.env)
  | ⟨.alias _, i⟩ | ⟨.mem _, i⟩ | ⟨.old, i⟩ | ⟨.oldNet, i⟩ | ⟨.kint, i⟩ => TEnv.get i σ.env

/-- Whether `φ`, a sequent's context in front of an equation, is false at `σ` with the
instances `vs` of its `∀`s and `ws` of its `{anon(…)}`s.  `false` also where this
evaluation cannot tell. -/
def refutes : {Γ : Ctx} → Fml C Γ → List Int → List (Nat → Option Int) → State C Γ → Bool
  | _, .imp a φ, vs, ws, σ => decide (a.eval3 (fun _ => []) σ = .tt) && refutes φ vs ws σ
  | _, .upd _ U φ, vs, ws, σ =>
    match (U.applyV σ).bind σ.lift? with
    | none => false
    | some σ' => refutes φ vs ws σ'
  | _, .all _ p φ, vs, ws, σ =>
    match vs.head?.bind (PrimTy.ofInt? p) with
    | none => false
    | some v => refutes φ vs.tail ws (σ.push (t := .val p) v)
  | _, .bind _ _ t φ, vs, ws, σ =>
    match (TDom.bind (fun p => [p.dflt]) σ t).head? with
    | none => false
    | some v => refutes φ vs ws (σ.push v)
  | _, .anon xs φ, vs, ws, σ =>
    refutes φ vs ws.tail (σ.anon xs (inst (ws.headD fun _ => none) σ))
  | _, .eq a b, _, _, σ => decide ((Fml.eq a b).eval3 (fun _ => []) σ = .ff)
  | _, _, _, _, _ => false
  termination_by structural _ φ => φ

/-- What `refutes` refutes does not hold. -/
theorem not_holds : {Γ : Ctx} → (φ : Fml C Γ) → ∀ (vs : List Int) (ws : List (Nat → Option Int))
    (σ : State C Γ), refutes φ vs ws σ = true → ¬ holds σ φ
  | _, .imp a φ, vs, ws, σ => by
    intro h hh
    simp only [refutes, Bool.and_eq_true, decide_eq_true_eq] at h
    exact not_holds φ vs ws σ h.2 (hh (Fml.eval3_tt h.1))
  | _, .upd m U φ, vs, ws, σ => by
    intro h hh
    replace hh : U.afterT m σ (holds · φ) := hh
    rw [Upd.afterT_applyV] at hh
    simp only [refutes] at h
    split at h
    · cases h
    · rename_i σ' hq
      obtain ⟨q, hq, hl⟩ := Option.bind_eq_some_iff.1 hq
      rw [hq] at hh
      obtain ⟨hg, hl'⟩ := State.lift?_spec hl
      exact not_holds φ vs ws σ' h (hh σ' hg hl')
  | _, .all _ p φ, vs, ws, σ => by
    intro h hh
    simp only [refutes] at h
    split at h
    · cases h
    · exact not_holds φ _ ws _ h (hh _)
  | _, .bind m _ t φ, vs, ws, σ => by
    intro h hh
    simp only [refutes] at h
    split at h
    · cases h
    · exact not_holds φ vs ws _ h (hh _)
  | _, .anon xs φ, vs, ws, σ => fun h hh => not_holds φ vs ws.tail _ h (hh _)
  | _, .eq _ _, _, _, _ => fun h => Fml.eval3_ff (of_decide_eq_true h)
  | _, .tt, _, _, _ | _, .wellFormed _, _, _, _ | _, .not _, _, _, _ | _, .and _ _, _, _, _
  | _, .modal .., _, _, _ | _, .havoc _, _, _, _ | _, .allocAll .., _, _, _
  | _, .grow _, _, _, _ => fun h => nomatch h

/-- **A sequent refuted at some instance has no derivation**, by soundness. -/
theorem not_proves {R : RuleSet} {Γ : Ctx} {H : Hyps C [] Γ} {φ : Fml C Γ} (vs : List Int)
    (ws : List (Nat → Option Int)) (σ : State C []) (h : refutes (H.wrap φ) vs ws σ = true) :
    ¬ Proves C R [] H φ :=
  fun d => not_holds _ vs ws σ h (d.sound σ)

open Lean Meta Elab Term Tactic in
/-- `residual% leafN φ`: the sequent `sol_prove` leaves of `⊢ φ` under the name `leafN`. -/
elab "residual% " n:ident φ:term : term => do
  let ty ← elabType (← `(⊢ $φ))
  synthesizeSyntheticMVarsNoPostponing
  let g ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars ty)
  for l in ← Tactic.run g.mvarId! (evalTactic (← `(tactic| sol_prove (steps := 512)))) do
    if (← l.getTag).eraseMacroScopes == n.getId then return ← instantiateMVars (← l.getType)
  throwErrorAt n "`sol_prove` leaves no such leaf"

open Lean Meta Elab Term in
/-- `unwound% k f`: the formula `f` names, each `LoopAnn.inv …` in it `LoopAnn.unwind k`. -/
elab "unwound% " k:num f:ident : term => do
  let e ← Symex.evaluable (Lean.mkConst (← realizeGlobalConstNoOverloadWithInfo f))
  return e.replace fun s =>
    if s.isAppOfArity ``LoopAnn.inv 6 then
      some (mkApp3 (Lean.mkConst ``LoopAnn.unwind) (s.getArg! 0) (s.getArg! 1)
        (mkNatLit k.getNat))
    else none

end Solidity.Taclets.LoopsReturn
