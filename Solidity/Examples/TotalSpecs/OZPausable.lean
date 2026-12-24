import Solidity.Examples.Benchmark.SolkeyOz.OZPausable
import Solidity.Examples.TotalSpecs.Benchmarks

/-!
# Total specifications of the pausable mock

`TotalSpec`s of the functions of `Benchmark/SolkeyOz/OZPausable.lean`, whose
bodies branch (inlined modifiers) and call internal functions: where `requires`
holds the call returns with `ensures` and the frame, otherwise it reverts.
`TotalSpec.ofValid'` takes straight-line bodies only (`Prog.revOnly`), so
`ofValidReverting` takes a proof that the body halts only by a revert.
The port's clause of `normalProcess` does not mention the overflow of the
counter: `normalProcess_total` requires `count` below the `uint` maximum, and
`normalProcess_unbounded_not_total` refutes the specification without it.
-/

namespace Solidity.Examples.TotalSpecs.OZPausable

open Solidity.Examples.Benchmark.SolkeyOz.OZPausable
open scoped Scoped
local instance : InContract := ⟨OZPausable⟩

/-! ## Bodies that halt only by a revert -/

section RevertOnly
variable {C : Contract} {Γ Γ' Γ₁ Γ₂ ps rs Γf : Ctx}

/-- From every state the program returns or reverts. -/
def Reverting (P : Prog C Γ Γ') : Prop := ∀ σ : State C Γ, (Prog.run σ P).RevertOnly

theorem Reverting.nil : Reverting (.nil : Prog C Γ Γ) := fun _ => .ok _

theorem Reverting.cons {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
    (hs : ∀ σ, (Stmt.run σ s).RevertOnly) (hP : Reverting P) : Reverting (.cons s P) := by
  intro σ
  show (TRun.seq s.runR P.runR σ).RevertOnly
  have hs : (s.runR σ).RevertOnly := hs σ
  unfold TRun.seq
  revert hs
  cases s.runR σ with
  | ok o => exact fun _ => TRes.RevertOnly.map' (hP o.st) _
  | error e' => intro hs e he; cases he; exact hs _ rfl

theorem assign_reverting {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) (σ : State C Γ) :
    (Stmt.run σ (.assign l r)).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => .ok _

theorem incDec_reverting {p : PrimTy} (op : IncDec) (hp : p.isNumeric = true) (l : OpLoc C Γ p)
    (σ : State C Γ) : (Stmt.run σ (.incDec op hp l)).RevertOnly :=
  (OpLoc.bumpT_revertOnly σ op l).bind fun _ => .ok _

theorem ite_reverting (c : Val C Γ .bool) {P : Prog C Γ Γ₁} {Q : Prog C Γ Γ₂}
    (hP : Reverting P) (hQ : Reverting Q) (σ : State C Γ) :
    (Stmt.run σ (.ite c P Q)).RevertOnly := by
  refine (Val.evalT_revertOnly σ c).bind fun v => ?_
  show (if boolT v then _ else _ : TRes _).RevertOnly
  split
  · exact TRes.RevertOnly.map' (hP σ) _
  · exact TRes.RevertOnly.map' (hQ σ) _

theorem call_reverting (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    {body : Prog C (rs ++ ps) Γf} (hb : Reverting body) (σ : State C Γ) :
    (Stmt.run σ (.call f args ret body)).RevertOnly :=
  (Args.evalT_revertOnly σ args).bind fun _ => (hb _).bind fun _ => .ok _

/-- `TotalSpec.ofValid'` for a body with branches and calls, `Reverting` in
place of `Prog.revOnly`. -/
theorem ofValidReverting {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (hb : Reverting body)
    (hn : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body req (.and ens frame) .diamond)))
    (hr : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body (.not req) .ff .box))) :
    TotalSpec ret body req ens frame := by
  refine ⟨FunContract.ofValid' hn, fun σ hσ => ?_⟩
  have h := FunContract.ofValid' hr σ hσ
  have hr := hb (ret.enterT σ).st
  revert h hr
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h _ => absurd h.1 (fun hf => hf trivial)
  | error e => exact fun _ hr => ⟨e, rfl, .inl (hr e rfl)⟩

end RevertOnly

/-- `Reverting P` by the statements of `P`. -/
macro "reverting" : tactic => `(tactic| repeat' first
  | exact Reverting.nil
  | exact assign_reverting _ _
  | exact incDec_reverting _ _ _
  | exact fun σ => Stmt.run_revertOnly _ rfl σ
  | refine Reverting.cons ?_ ?_
  | refine ite_reverting _ ?_ ?_
  | refine call_reverting _ _ _ ?_)

/-! ## The specifications -/

def pausedCall : Fml OZPausable [] := dl!{ [ paused(); ] true }
def pauseCall : Fml OZPausable [] := dl!{ [ pause(); ] true }
def unpauseCall : Fml OZPausable [] := dl!{ [ unpause(); ] true }
def drasticMeasureCall : Fml OZPausable [] := dl!{ [ drasticMeasure(); ] true }
def normalProcessCall : Fml OZPausable [] := dl!{ [ normalProcess(); ] true }

/-- `requires true; ensures p == _paused; assignable \nothing;` of
`function paused() returns (bool p) { return _paused; }`. -/
theorem paused_total :
    TotalSpec (call_part% 1 pausedCall) (call_part% 2 pausedCall) cdlIn![]{ true }
      cdlIn![old, oldNet, bool p]{ p == _paused }
      cdlIn![old, oldNet, bool p]{
        find(storage, _paused) = find(old, _paused) ∧
          find(storage, drasticMeasureTaken) = find(old, drasticMeasureTaken) ∧
          find(storage, count) = find(old, count) } := by
  refine ofValidReverting (args := call_part% 0 pausedCall) (by reverting) ?_ ?_ <;>
    (sol_symex; sol_close)

/-- `requires !_paused; ensures _paused; assignable _paused;`, a revert
otherwise, of `function pause() { _pause(); }`, for a call in any context. -/
theorem pause_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 pauseCall) cdlIn![]{ _paused == false }
      cdlIn![old, oldNet]{ _paused == true }
      cdlIn![old, oldNet]{
        find(storage, drasticMeasureTaken) = find(old, drasticMeasureTaken) ∧
          find(storage, count) = find(old, count) } := by
  refine ofValidReverting (args := Args.nil (Γ := Γ)) (by reverting) ?_ ?_ <;>
    (sol_symex; sol_close)

/-- `requires _paused; ensures !_paused; assignable _paused;`, a revert
otherwise, of `function unpause() { _unpause(); }`. -/
theorem unpause_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 unpauseCall) cdlIn![]{ _paused == true }
      cdlIn![old, oldNet]{ _paused == false }
      cdlIn![old, oldNet]{
        find(storage, drasticMeasureTaken) = find(old, drasticMeasureTaken) ∧
          find(storage, count) = find(old, count) } := by
  refine ofValidReverting (args := Args.nil (Γ := Γ)) (by reverting) ?_ ?_ <;>
    (sol_symex; sol_close)

/-- `requires _paused; ensures drasticMeasureTaken; assignable
drasticMeasureTaken;`, a revert otherwise, of
`function drasticMeasure() whenPaused { drasticMeasureTaken = true; }`. -/
theorem drasticMeasure_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 drasticMeasureCall)
      cdlIn![]{ _paused == true }
      cdlIn![old, oldNet]{ drasticMeasureTaken == true }
      cdlIn![old, oldNet]{
        find(storage, _paused) = find(old, _paused) ∧
          find(storage, count) = find(old, count) } := by
  refine ofValidReverting (args := Args.nil (Γ := Γ)) (by reverting) ?_ ?_ <;>
    (sol_symex; sol_close)

/-- `requires !_paused && count < type(uint256).max; ensures count ==
\old(count) + 1; assignable count;`, a revert otherwise, of
`function normalProcess() whenNotPaused { count++; }`. -/
theorem normalProcess_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 normalProcessCall)
      cdlIn![]{ _paused == false ∧ count < 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![old, oldNet]{ find(storage, count) = find(old, count) + 1 }
      cdlIn![old, oldNet]{
        find(storage, _paused) = find(old, _paused) ∧
          find(storage, drasticMeasureTaken) = find(old, drasticMeasureTaken) } := by
  refine ofValidReverting (args := Args.nil (Γ := Γ)) (by reverting) ?_ ?_ <;>
    (sol_symex; sol_close)

/-! ## The next call

"post" of `total_contract` puts the rest of the program behind an empty
modality and a frame end, where the tactic does not see the next call. -/

/-- An empty modality before `φ`. -/
theorem valid_empty {C : Contract} {Γ : Ctx} {H : Hyps C [] Γ} {m : Modality} {φ : Fml C Γ}
    (h : Fml.Valid (H.wrap φ)) : Fml.Valid (H.wrap (.modal m .nil .nil φ)) :=
  fun σ => H.wrap_mono (fun τ (h : holds τ φ) => show holds τ (.modal m .nil .nil φ) from
    (holds_modal_iff ..).2 ⟨h, nofun⟩) σ (h σ)

/-- A frame end before `P`, as an update. -/
theorem valid_popped {C : Contract} {Γ Γ' Γ₁ Γ₀ : Ctx} {H : Hyps C [] Γ'} {m : Modality}
    {b : BlockKind} {e : Ext Γ Γ'} {P : Prog C Γ Γ₁} {κ : Frames C Γ₁ Γ₀} {φ : Fml C Γ₀}
    (h : Fml.Valid (H.wrap (.upd .box (.pop .nil e) (.modal m P κ φ)))) :
    Fml.Valid (H.wrap (.modal m .nil (.pop b e (.seq P κ)) φ)) := by
  refine fun σ => H.wrap_mono (fun τ h => ?_) σ (h σ)
  replace h : holds (τ.drop e) (.modal m P κ φ) := Upd.afterT.of_lands h (Upd.lands_pop_nil e τ)
  rw [holds_modal_iff] at h ⊢
  revert h
  show Modality.afterRunTR m _ _ → Modality.afterRunTR m _
    ((TRun.seq (fun τ => Prog.run τ P) (fun τ => Frames.run τ κ) (τ.drop e)).map (·.st))
  unfold TRun.seq Prog.runSt Frames.runSt
  dsimp only
  cases Prog.run (τ.drop e) P with
  | error => exact id
  | ok o =>
    dsimp only [Except.map, Except.bind]
    cases Frames.run o.st κ <;> exact id

/-- "post" of a call without parameters and results, `P` at the head of its
modality. -/
theorem valid_callPost {C : Contract} {Γ Γ₁ Γ₀ : Ctx} {H : Hyps C [] Γ} {m : Modality}
    {ens : Fml C ([] ++ (Olds ++ []))} {P : Prog C Γ Γ₁} {κ : Frames C Γ₁ Γ₀} {φ : Fml C Γ₀}
    (h : Fml.Valid (H.wrap (.upd .box snapOld (.havoc (.imp (ens.wkD (Thin.atop (Olds ++ []) Γ))
      (.upd .box (.pop .nil (Ext.append Γ (Olds ++ []))) (.modal m P κ φ))))))) :
    Fml.Valid (H.wrap (.callPost .nonpayable .nil .none ens P κ φ m)) :=
  valid_empty (valid_popped (H := .pre (.havoc (.upd H .box snapOld)) _) h)

/-! ## Uses -/

/-- `⟨ pause(); unpause(); ⟩` from an unpaused state returns with all three
variables as before, by `pause_total` and `unpause_total`. -/
theorem pause_unpause : ⊨ᶠ dl!{ ∀ bool d; ∀ uint c;
    _paused == false ∧ d == drasticMeasureTaken ∧ c == count →
      ⟨ pause(); unpause(); ⟩
        (_paused == false ∧ drasticMeasureTaken == d ∧ count == c) } := by
  total_contract .nonpayable pause_total
  case pre => sol_symex; sol_close
  case post =>
    refine valid_callPost ?_
    dsimp only [Hyps.wrap]
    total_contract .nonpayable unpause_total
    all_goals (sol_symex; sol_close)

/-- From an unpaused state `pause()` returns, by `pause_total`, and no run of
`normalProcess()` after it returns. -/
theorem pause_blocks : ⊨ᶠ dl!{ _paused == false →
    ⟨ pause(); ⟩ [ normalProcess(); ] false } := by
  total_contract .nonpayable pause_total
  all_goals (sol_symex; sol_close)

/-- `[ pause(); ] _paused == true` from every state, by `pause_total` at the
box: no `requires` owed. -/
theorem pause_box : ⊨ᶠ dl!{ [ pause(); ] _paused == true } := by
  total_contract .nonpayable pause_total
  all_goals (sol_symex; sol_close)

/-- The same of the runs: wherever `pause()` returns, the call of
`normalProcess()` reverts, by the exceptional half of `normalProcess_total`. -/
theorem pause_blocks_run (σ : State OZPausable []) (o : Out OZPausable σ.H [])
    (h : Stmt.run σ (.call "pause" .nil .none (call_part% 2 pauseCall)) = .ok o) :
    ∃ e, Stmt.run o.st (.call "normalProcess" .nil .none (call_part% 2 normalProcessCall)) =
      .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d) := by
  have hr : Prog.run σ (.cons (.call "pause" .nil .none (call_part% 2 pauseCall)) .nil) =
      .ok ⟨o.st, o.ext.trans (List.prefix_refl _)⟩ := by
    show TRun.seq (Stmt.runR (.call "pause" .nil .none (call_part% 2 pauseCall))) TRun.nil σ = _
    unfold TRun.seq
    rw [show Stmt.runR _ σ = _ from h]
    rfl
  have hp := pause_box σ
  rw [show dl!{ [ pause(); ] _paused == true } = .modal .box (.cons (.call "pause" .nil .none
    (call_part% 2 pauseCall)) .nil) .nil cdlIn![]{ _paused == true } from rfl, holds_modal_iff,
    Prog.runSt, hr] at hp
  exact normalProcess_total.revert.call_reverts "normalProcess" (args := .nil) rfl
    fun hq => nomatch hp.1.symm.trans hq.1

/-! ## Control: the counter bound is needed -/

/-- An unpaused state with `count` at the `uint` maximum is reached. -/
theorem reachMax : ⊨ᶠ dl!{ _paused == false → ⟨ count -= count; count += 115792089237316195423570985008687907853269984665640564039457584007913129639935; ⟩
    (_paused == false ∧ count == 115792089237316195423570985008687907853269984665640564039457584007913129639935) } := by
  sol_symex; sol_close

/-- A typed state at the maximum, reached from the initial one. -/
theorem max_state : ∃ τ : State OZPausable [],
    holds τ cdlIn![]{ _paused == false ∧ count == 115792089237316195423570985008687907853269984665640564039457584007913129639935 } :=
  Benchmarks.AlwaysReverts.exists_of_diamond rfl _ (reachMax (State.init _) rfl)

/-- `normalProcess_total` without `count < type(uint256).max` is false: at
`max_state` the unpaused call reverts. -/
theorem normalProcess_unbounded_not_total {Γ : Ctx} :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 normalProcessCall)
      cdlIn![]{ _paused == false }
      cdlIn![old, oldNet]{ find(storage, count) = find(old, count) + 1 }
      cdlIn![old, oldNet]{
        find(storage, _paused) = find(old, _paused) ∧
          find(storage, drasticMeasureTaken) = find(old, drasticMeasureTaken) } := by
  obtain ⟨τ, hτ⟩ := max_state
  have hlt : ⊨ᶠ (dl!{ count == 115792089237316195423570985008687907853269984665640564039457584007913129639935 → ¬ (_paused == false ∧ count < 115792089237316195423570985008687907853269984665640564039457584007913129639935) }) := by
    sol_symex; sol_close
  exact TotalSpec.not_of_reverts τ hτ.1 (normalProcess_total.revert τ (hlt τ hτ.2))

-- The standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``paused_total, ``pause_total, ``unpause_total, ``drasticMeasure_total,
      ``normalProcess_total, ``pause_unpause, ``pause_blocks, ``pause_blocks_run,
      ``normalProcess_unbounded_not_total] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.OZPausable
