import Solidity.Examples.Benchmark.SolkeyOz.OZNonces
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of `OZNonces`

`nonces`, `useNonce` and `useCheckedNonce` of solkey's `OZNonces` port
(`Examples/Benchmark/SolkeyOz/OZNonces.lean`) as total specifications.  The
increment is unchecked, so a nonce at the `uint` maximum wraps to `0`: each
`ensures` says the new nonce in both cases.

* `nonces_total`, `useNonce_total`: `requires true`, the call always returns.
* `useCheckedNonce_total`: `requires nonce == _nonces[owner]`, a revert otherwise.
* `reuse_fails_below_max`: a second `useCheckedNonce` with one value never returns.
* `useCheckedNonce_obligation_valid`: the clause the port leaves unknown.
* `useCheckedNonce_true_not_total`: the control.
-/

namespace Solidity.Examples.TotalSpecs.OZNonces

open scoped Scoped
open Solidity.Examples.Benchmark.SolkeyOz.OZNonces
local instance : InContract := ⟨OZNonces⟩

def noncesCall : Fml OZNonces [] := dl!{ [ uint n = nonces(o); ] true }
def useCall : Fml OZNonces [] := dl!{ [ uint n = useNonce(o); ] true }
def checkedCall : Fml OZNonces [] := dl!{ [ useCheckedNonce(o, v); ] true }

/-- `function nonces(address owner) returns (uint256 n) { return _nonces[owner]; }`:
`requires true; ensures n == _nonces[owner];`, and every nonce is kept. -/
theorem nonces_total :
    TotalSpec (call_part% 1 noncesCall) (call_part% 2 noncesCall)
      cdlIn![uint se1]{ true }
      cdlIn![uint se1, old, oldNet, uint n]{ n = find(storage, _nonces[se1]) }
      cdlIn![uint se1, old, oldNet, uint n]{
        ∀ uint k; find(storage, _nonces[k]) = find(old, _nonces[k]) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 noncesCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `requires true; ensures n == \old(_nonces[owner])` and `_nonces[owner] ==
\old(_nonces[owner]) + 1`, or `0` where it was the maximum; `assignable _nonces[owner];`. -/
theorem useNonce_total :
    TotalSpec (call_part% 1 useCall) (call_part% 2 useCall)
      cdlIn![uint se1]{ true }
      cdlIn![uint se1, old, oldNet, uint n]{
        n = find(old, _nonces[se1]) ∧
          (find(old, _nonces[se1]) < 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
            find(storage, _nonces[se1]) = find(old, _nonces[se1]) + 1) ∧
          (find(old, _nonces[se1]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
            find(storage, _nonces[se1]) = 0) }
      cdlIn![uint se1, old, oldNet, uint n]{
        ∀ uint k; (k != se1 → find(storage, _nonces[k]) = find(old, _nonces[k])) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 useCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close

/-- A call whose body only reverts only reverts. -/
theorem call_revertOnly {C : Contract} {Γ Γ' ps rs Γf : Ctx} (f : Name) (args : Args C Γ ps)
    (ret : CallRet Γ rs Γ') {body : Prog C (rs ++ ps) Γf}
    (h : ∀ σ, (Prog.run σ body).RevertOnly) (σ : State C Γ) :
    (Stmt.run σ (.call f args ret body)).RevertOnly := by
  show (TRun.call args ret body.ext body.runR σ).RevertOnly
  rw [TRun.call_eq]
  exact (Args.evalT_revertOnly σ args).bind fun _ => (h _).bind fun _ => TRes.RevertOnly.ok _

/-- A sequence of statements that only revert only reverts. -/
theorem cons_revertOnly {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
    (hs : ∀ σ, (Stmt.run σ s).RevertOnly) (hP : ∀ σ, (Prog.run σ P).RevertOnly) (σ : State C Γ) :
    (Prog.run σ (.cons s P)).RevertOnly := by
  show (TRun.seq s.runR P.runR σ).RevertOnly
  have h : (s.runR σ).RevertOnly := hs σ
  unfold TRun.seq
  revert h
  cases s.runR σ with
  | ok o => exact fun _ => TRes.RevertOnly.map' (hP o.st) _
  | error e => exact fun h e' he => by cases he; exact h _ rfl

/-- The empty program does not halt. -/
theorem nil_revertOnly {C : Contract} {Γ : Ctx} (σ : State C Γ) :
    (Prog.run σ (.nil : Prog C Γ Γ)).RevertOnly := TRes.RevertOnly.ok _

/-- `useCheckedNonce`'s body halts only by a revert (`Prog.revOnly` reads no calls). -/
theorem useCheckedNonce_revertOnly (σ : State OZNonces [.val .uint, .val .uint]) :
    (Prog.run σ (call_part% 2 checkedCall)).RevertOnly := by
  refine cons_revertOnly (call_revertOnly _ _ _ (cons_revertOnly ?_
    (cons_revertOnly (call_revertOnly _ _ _ (cons_revertOnly ?_ (cons_revertOnly ?_
      (cons_revertOnly ?_ nil_revertOnly)))) (cons_revertOnly ?_ nil_revertOnly))))
    nil_revertOnly σ
  · exact fun _ => TRes.RevertOnly.ok _
  · exact fun σ => (Val.evalT_revertOnly σ _).bind fun _ => TRes.RevertOnly.ok _
  · exact fun σ => (Src.valueT_revertOnly σ _).bind fun _ => (Loc.resolveT_revertOnly σ _).bind
      fun _ => (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _
  · exact fun σ => Stmt.run_revertOnly _ rfl σ
  · refine fun σ => (Val.evalT_revertOnly σ _).bind fun v => ?_
    split
    · exact fun _ he => by cases he; rfl
    · exact TRes.RevertOnly.ok _

/-- The exceptional half: a wrong nonce reverts. -/
theorem useCheckedNonce_reverts : RevertSpec (call_part% 1 checkedCall) (call_part% 2 checkedCall)
    cdlIn![uint se1, uint se2]{ se2 == _nonces[se1] } := by
  have hf : FunContract (call_part% 1 checkedCall) (call_part% 2 checkedCall)
      (.not cdlIn![uint se1, uint se2]{ se2 == _nonces[se1] }) .ff .box := by
    refine FunContract.ofValid' (args := call_part% 0 checkedCall) ?_
    sol_symex; sol_close
  intro σ hn
  have h := hf σ hn
  have hr := useCheckedNonce_revertOnly (CallRet.enterT (call_part% 1 checkedCall) σ).st
  revert h hr
  cases Prog.run (CallRet.enterT (call_part% 1 checkedCall) σ).st (call_part% 2 checkedCall) with
  | ok o => exact fun h _ => absurd h.1 (fun hf => hf trivial)
  | error e => exact fun _ hr => ⟨e, rfl, .inl (hr e rfl)⟩

/-- `requires nonce == _nonces[owner]; ensures nonce == \old(_nonces[owner])` and
`_nonces[owner] == \old(_nonces[owner]) + 1`, or `0` where it was the maximum;
`assignable _nonces[owner];`, a revert otherwise.  The first conjunct repeats `requires`
for the box, which owes none (`useTotalBoxC`). -/
theorem useCheckedNonce_total :
    TotalSpec (call_part% 1 checkedCall) (call_part% 2 checkedCall)
      cdlIn![uint se1, uint se2]{ se2 == _nonces[se1] }
      cdlIn![uint se1, uint se2, old, oldNet]{
        se2 = find(old, _nonces[se1]) ∧
          (find(old, _nonces[se1]) < 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
            find(storage, _nonces[se1]) = find(old, _nonces[se1]) + 1) ∧
          (find(old, _nonces[se1]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
            find(storage, _nonces[se1]) = 0) }
      cdlIn![uint se1, uint se2, old, oldNet]{
        ∀ uint k; (k != se1 → find(storage, _nonces[k]) = find(old, _nonces[k])) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 checkedCall) ?_, useCheckedNonce_reverts⟩
  sol_symex; sol_close

/-- The clause the port records as unknown holds, by `useCheckedNonce_total` at the box. -/
theorem useCheckedNonce_obligation_valid : ⊨ᶠ useCheckedNonce_obligation := by
  unfold useCheckedNonce_obligation
  have h {Γ : Ctx} : TotalSpec (CallRet.rets (Γ := Γ) RetBinders.nil) (call_part% 2 checkedCall)
      _ _ _ := ⟨useCheckedNonce_total.normal, useCheckedNonce_total.revert⟩
  total_contract .nonpayable h
  all_goals (sol_symex; sol_close)

/-- `m s; P` after which `ψ` holds, from `m s;` after which `m P` does so. -/
theorem holds_modal_cons_of {C : Contract} {Γ Γ' Γ₁ : Ctx} {m : Modality} {s : Stmt C Γ Γ'}
    {P : Prog C Γ' Γ₁} {ψ : Fml C Γ₁} {σ : State C Γ}
    (h : holds σ (.modal m (.cons s .nil) .nil (.modal m P .nil ψ))) :
    holds σ (.modal m (.cons s P) .nil ψ) := by
  have h := (holds_modal_iff ..).1 h
  refine (holds_modal_iff ..).2 ?_
  rw [runSt_cons_frames, Modality.afterRunTR_bind_iff] at h ⊢
  exact Modality.afterRunTR_imp h fun τ hτ => (holds_modal_iff ..).1 hτ.1

/-- A modality's postcondition weakened. -/
theorem holds_modal_mono {C : Contract} {Γ Γ₁ : Ctx} {m : Modality} {P : Prog C Γ Γ₁}
    {φ ψ : Fml C Γ₁} {σ : State C Γ} (h : holds σ (.modal m P .nil φ))
    (hφ : ∀ τ, holds τ φ → holds τ ψ) : holds σ (.modal m P .nil ψ) :=
  (holds_modal_iff ..).2 (Modality.afterRunTR_imp ((holds_modal_iff ..).1 h) hφ)

/-- A valid `∀ x y. φ → ψ` at a state whose only locals are `x` and `y`. -/
theorem holds_of_all₂ {C : Contract} {p q : PrimTy} {x y : Var} {φ ψ : Fml C [.val q, .val p]}
    (h : Fml.Valid (.all x p (.all y q (.imp φ ψ)))) (τ : State C [.val q, .val p])
    (hφ : holds τ φ) : holds τ ψ :=
  h (τ.withEnv ()) τ.env.2.1 τ.env.1 hφ

/-- `⟨ useCheckedNonce(o, v); ⟩ v != _nonces[o]` where `v` is `o`'s nonce, below the maximum. -/
theorem checked_spends : ⊨ᶠ dl!{ ∀ uint o; ∀ uint v;
    ((_nonces[o] < 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
      v == _nonces[o]) →
    ⟨ useCheckedNonce(o, v); ⟩ v != _nonces[o]) } := by
  total_contract .nonpayable useCheckedNonce_total
  all_goals (sol_symex; sol_close)

/-- `[ useCheckedNonce(o, v); ] v != _nonces[o]`, whatever `o`'s nonce was. -/
theorem checked_box_spends :
    ⊨ᶠ dl!{ ∀ uint o; ∀ uint v; [ useCheckedNonce(o, v); ] v != _nonces[o] } := by
  total_contract .nonpayable useCheckedNonce_total
  all_goals (sol_symex; sol_close)

/-- `v != _nonces[o] → [ useCheckedNonce(o, v); ] false`: a wrong nonce never returns. -/
theorem checked_rejects :
    ⊨ᶠ dl!{ ∀ uint o; ∀ uint v; (v != _nonces[o] → [ useCheckedNonce(o, v); ] false) } := by
  total_contract .nonpayable useCheckedNonce_total
  all_goals (sol_symex; sol_close)

/-- **No successful reuse**: `[ useCheckedNonce(o, v); useCheckedNonce(o, v); ] false`, also
where `o`'s nonce wraps. -/
theorem reuse_fails :
    ⊨ᶠ dl!{ ∀ uint o; ∀ uint v; [ useCheckedNonce(o, v); useCheckedNonce(o, v); ] false } :=
  fun σ o v => holds_modal_cons_of <| holds_modal_mono (checked_box_spends σ o v) <|
    holds_of_all₂ checked_rejects

/-- …in particular for an owner whose nonce is below the maximum. -/
theorem reuse_fails_below_max : ⊨ᶠ dl!{ ∀ uint o; ∀ uint v;
    (_nonces[o] < 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    [ useCheckedNonce(o, v); useCheckedNonce(o, v); ] false) } :=
  fun σ o v _ => reuse_fails σ o v

/-- …and not because the first call fails: with `o`'s nonce it returns, and the second
call with the same value has no successful run. -/
theorem first_returns_reuse_fails : ⊨ᶠ dl!{ ∀ uint o; ∀ uint v;
    ((_nonces[o] < 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
      v == _nonces[o]) →
    ⟨ useCheckedNonce(o, v); ⟩ [ useCheckedNonce(o, v); ] false) } := fun σ o v hq =>
  holds_modal_mono (checked_spends σ o v hq) (holds_of_all₂ checked_rejects)

/-- **Control**: with `requires true` it is no total specification, whatever `ensures` and
frame: one of `useCheckedNonce(0, 0)` and `useCheckedNonce(0, 1)` reverts from the initial storage. -/
theorem useCheckedNonce_true_not_total {ens frame} :
    ¬ TotalSpec (call_part% 1 checkedCall) (call_part% 2 checkedCall)
      cdlIn![uint se1, uint se2]{ true } ens frame := by
  intro ht
  let τ (n : LTy.TDenote OZNonces [] (.val .uint)) : State OZNonces [.val .uint, .val .uint] :=
    ((State.init OZNonces).push (t := .val .uint) ⟨0, by decide⟩).push (t := .val .uint) n
  have hq (n) : holds (τ n) cdlIn![uint se1, uint se2]{ se2 == _nonces[se1] } :=
    Classical.byContradiction fun h =>
      TotalSpec.not_of_reverts (τ n) (by exact trivial) (useCheckedNonce_total.revert _ h) ht
  have h0 := (holds_eq ..).1 (hq ⟨0, by decide⟩)
  have h1 := (holds_eq ..).1 (hq ⟨1, by decide⟩)
  exact absurd (h0.trans h1.symm) (fun h => by injection h with h; exact absurd h (by decide))

/-- info: 'Solidity.Examples.TotalSpecs.OZNonces.nonces_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonces_total

/-- info: 'Solidity.Examples.TotalSpecs.OZNonces.useNonce_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms useNonce_total

/-- info: 'Solidity.Examples.TotalSpecs.OZNonces.useCheckedNonce_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms useCheckedNonce_total

/-- info: 'Solidity.Examples.TotalSpecs.OZNonces.useCheckedNonce_obligation_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms useCheckedNonce_obligation_valid

/-- info: 'Solidity.Examples.TotalSpecs.OZNonces.reuse_fails_below_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reuse_fails_below_max

/-- info: 'Solidity.Examples.TotalSpecs.OZNonces.first_returns_reuse_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms first_returns_reuse_fails

/-- info: 'Solidity.Examples.TotalSpecs.OZNonces.useCheckedNonce_true_not_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms useCheckedNonce_true_not_total

end Solidity.Examples.TotalSpecs.OZNonces
