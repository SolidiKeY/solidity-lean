import Solidity.Calculus.CallFrames.Stmts

/-!
# A checked callee writes its location set only

`Prog.flow_sound`: a program the check follows (`Prog.flow`) ends, if it
ends, in a storage framed by the locations `A` (`FramedBy`), the ledger, the
balance and the transaction as they were, and its locals hold what the check
says they do.  The locations are read where the callee is entered (`σ₀`), so
`assignable balances[to]` is the entry of the argument, whatever the body
assigns to `to` later.
-/

namespace Solidity.CallFrames

open Semantics (Selector lookupBy structDef)

variable {C : Contract} {ps : Ctx}

variable {σ₀ : State C ps}

section Loop

variable {A : List (Sym C ps)} {R : Option (List (Sym C ps))} {Γ : Ctx} {σ : State C Γ}
  {α : AbsEnv C ps Γ}

/-- A loop followed, given its body. -/
theorem loop_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {Γ₁ : Ctx} (a : LoopAnn C Γ)
    (c : Val C Γ .bool) (body : Prog C Γ Γ₁)
    (ih : ∀ {α : AbsEnv C ps Γ} {β : AbsEnv C ps Γ₁}, Prog.flow A R body α = some β →
      ∀ {τ : State C Γ} {o : Out C τ.H Γ₁}, Sync σ₀ τ → Agree σ₀ Γ α τ.env →
      Prog.run τ body = .ok o → Kept (shapesOf σ₀ A) τ o.st ∧ Agree σ₀ Γ₁ β o.st.env)
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow A R (.loop a c body) α = some β)
    {o : Out C σ.H (Γ)} (h : Stmt.run σ (.loop a c body) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (Γ) β o.st.env := by
  obtain ⟨hc, hf⟩ := check_some hf
  rw [Bool.and_eq_true] at hc
  obtain ⟨β', hb, hf⟩ := Option.bind_eq_some_iff.1 hf
  obtain ⟨hle, hf⟩ := check_some hf
  cases hf
  change TLoop.run (fun o : Out C σ.H _ => (body.runR o.st).map
      fun o' => ⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩) (fun o => c.evalT o.st)
      ⟨σ, List.prefix_refl _⟩ = .ok o at h
  refine TLoop.run_induct
    (P := fun a : Out C σ.H _ => Kept (shapesOf σ₀ A) σ a.st ∧ Agree σ₀ Γ _ a.st.env)
    (Q := fun r => ∀ o, r = .ok o → Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ _ o.st.env)
    ⟨.same rfl rfl rfl rfl, Agree.le Γ hc.1 ha⟩ (fun a hP => ?_) (fun _ h => by cases h) o h
  unfold TLoop.step
  dsimp only
  cases c.evalT a.st with
  | error => dsimp only; intro _ h; cases h
  | ok v =>
    cases v with
    | false => dsimp only; intro _ h; cases h; exact hP
    | true =>
      dsimp only
      cases hr : (body.runR a.st).map
          (fun o' => (⟨o'.st.drop body.ext, a.ext.trans o'.ext⟩ : Out C σ.H _)) with
      | error => dsimp only; intro _ h; cases h
      | ok a' =>
        dsimp only
        obtain ⟨o', hr', rfl⟩ := tmap_ok_inv hr
        obtain ⟨hk, hag⟩ := ih hb (hP.1.sync hs) hP.2 hr'
        exact ⟨hP.1.trans (hk.envR _), Agree.le Γ hle (hag.drop body.ext)⟩

end Loop

mutual

/-- **A followed statement is framed** by the locations `A`, and leaves the
locals as the check says. -/
theorem Stmt.flow_sound {A : List (Sym C ps)} {R : Option (List (Sym C ps))} :
    {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → {α : AbsEnv C ps Γ} → {β : AbsEnv C ps Γ'} →
    Stmt.flow A R s α = some β → {σ : State C Γ} → Sync σ₀ σ → Agree σ₀ Γ α σ.env →
    {o : Out C σ.H Γ'} → s.run σ = .ok o →
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ' β o.st.env
  | _, _, .assign l r, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    change TRun.assign l r σ = .ok o at h
    simp only [TRun.assign] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    obtain ⟨ref, href, h⟩ := tbind_ok_inv h
    obtain ⟨st, hst, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.withStorage (.write (inSet_sound hc (symL_sound hs ha l href)) (TRes.ofOpt_ok hst)), ha⟩
  | _, _, .delete l, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    change TRun.delete l σ = .ok o at h
    simp only [TRun.delete] at h
    obtain ⟨ref, href, h⟩ := tbind_ok_inv h
    obtain ⟨st, hst, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.withStorage (.delete (inSet_sound hc (symL_sound hs ha l href)) (TRes.ofOpt_ok hst)), ha⟩
  | _, _, .assignLocal i r, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨_, hf⟩ := check_some hf
    cases hf
    change TRun.assignLocal i r σ = .ok o at h
    simp only [TRun.assignLocal] at h
    obtain ⟨_, hv, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.same rfl rfl rfl rfl, ha.set i (valOf_sound hs ha r hv)⟩
  | _, _, .declLocal p _ init, α, β, hf, σ, hs, ha, o, h =>
    declLocal_sound hs ha p _ init hf h
  | _, _, .rebind i r, α, β, hf, σ, hs, ha, o, h =>
    rebind_sound hs ha i r hf h
  | _, _, .declStorage T _ init, α, β, hf, σ, hs, ha, o, h =>
    declStorage_sound hs ha T _ init hf h
  | _, _, .opAssign op _ _ l r, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨_, hf⟩ := check_some hf
    change TRun.opAssign op l r σ = .ok o at h
    simp only [TRun.opAssign] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    exact flowO_store hs ha op l hf h
  | _, _, .incDec op _ l, α, β, hf, σ, hs, ha, o, h => by
    change TRun.incDec op l σ = .ok o at h
    simp only [TRun.incDec] at h
    obtain ⟨⟨o', w⟩, hb, h⟩ := tbind_ok_inv h
    cases h
    exact flowO_bump hs ha op l hf hb
  | _, _, .assignIncDec i op _ l _, α, β, hf, σ, hs, ha, o, h =>
    assignIncDec_sound hs ha i op l hf h
  | _, _, .assignLocalPush i b, α, β, hf, σ, hs, ha, o, h =>
    assignLocalPush_sound hs ha i b hf h
  | _, _, .push b v _, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    exact push_sound hs ha b v hc h
  | _, _, .pop b, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    change TRun.pop b σ = .ok o at h
    simp only [TRun.pop] at h
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    obtain ⟨st, hst, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.withStorage (.pop (inSet_sound hc (symP_sound hs ha b hr)) (TRes.ofOpt_ok hst)), ha⟩
  | _, _, .pushOpAssign op _ _ b r, α, β, hf, σ, hs, ha, o, h =>
    pushOpAssign_sound hs ha op b r hf h
  | _, _, .pushIncDec op _ b, α, β, hf, σ, hs, ha, o, h =>
    pushIncDec_sound hs ha op b hf h
  | Γ, _, .ite c thn els, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨_, hf⟩ := check_some hf
    obtain ⟨β₁, h₁, hf⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨β₂, h₂, rfl⟩ := Option.map_eq_some_iff.1 hf
    change TRun.ite c thn.ext thn.runR els.ext els.runR σ = .ok o at h
    simp only [TRun.ite] at h
    obtain ⟨v, _, h⟩ := tbind_ok_inv h
    split at h
    · obtain ⟨o', h', rfl⟩ := tmap_ok_inv h
      obtain ⟨hk, hag⟩ := Prog.flow_sound thn h₁ hs ha h'
      exact ⟨hk.envR _, (hag.drop thn.ext).meetL Γ⟩
    · obtain ⟨o', h', rfl⟩ := tmap_ok_inv h
      obtain ⟨hk, hag⟩ := Prog.flow_sound els h₂ hs ha h'
      exact ⟨hk.envR _, (hag.drop els.ext).meetR Γ⟩
  | _, _, .require c, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨_, hf⟩ := check_some hf
    cases hf
    change TRun.require c σ = .ok o at h
    simp only [TRun.require] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    split at h
    · cases h; exact ⟨.same rfl rfl rfl rfl, ha⟩
    · cases h
  | _, _, .assert c, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨_, hf⟩ := check_some hf
    cases hf
    change TRun.assert c σ = .ok o at h
    simp only [TRun.assert] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    split at h
    · cases h; exact ⟨.same rfl rfl rfl rfl, ha⟩
    · cases h
  | _, _, .revert, _, _, _, _, _, _, _, h | _, _, .assumeFalse, _, _, _, _, _, _, _, h => by cases h
  | _, _, .call _ args ret body, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨hc, hf⟩ := check_some hf
    rw [Bool.and_eq_true] at hc
    obtain ⟨β', hb, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact call_sound hs ha args ret body hc.1 (Prog.flow_sound body hb) h
  | _, _, .callRec _ _ args ret body, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨hc, hf⟩ := check_some hf
    rw [Bool.and_eq_true] at hc
    obtain ⟨β', hb, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact call_sound hs ha args ret (body ()) hc.1 (Prog.flow_sound (body ()) hb) h
  | Γ, _, .loop _ c body, α, β, hf, σ, hs, ha, o, h =>
    loop_sound hs ha _ c body (Prog.flow_sound body) hf h
  | _, _, .block body, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨β', hb, rfl⟩ := Option.map_eq_some_iff.1 hf
    change (body.runR σ).map (fun o => ⟨o.st.drop body.ext, o.ext⟩) = .ok o at h
    obtain ⟨o', h', rfl⟩ := tmap_ok_inv h
    obtain ⟨hk, hag⟩ := Prog.flow_sound body hb hs ha h'
    exact ⟨hk.envR _, hag.drop body.ext⟩
  | _, _, .revertData ps, _, _, _, σ, _, _, o, h => by
    change TRun.revertData ps σ = .ok o at h
    unfold TRun.revertData at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
  | _, _, .transfer .., _, _, hf, _, _, _, _, _ | _, _, .send .., _, _, hf, _, _, _, _, _
  | _, _, .declMem .., _, _, hf, _, _, _, _, _ | _, _, .rebindMem .., _, _, hf, _, _, _, _, _
  | _, _, .assignFromMem .., _, _, hf, _, _, _, _, _
  | _, _, .assignMem .., _, _, hf, _, _, _, _, _
  | _, _, .deleteMem .., _, _, hf, _, _, _, _, _ | _, _, .assignNew .., _, _, hf, _, _, _, _, _
  | _, _, .tryCall .., _, _, hf, _, _, _, _, _ | _, _, .callReceiver .., _, _, hf, _, _, _, _, _
  | _, _, .callReceiverPush .., _, _, hf, _, _, _, _, _
  | _, _, .catchData .., _, _, hf, _, _, _, _, _ => by cases hf

/-- **A followed program is framed** by the locations `A`. -/
theorem Prog.flow_sound {A : List (Sym C ps)} {R : Option (List (Sym C ps))} :
    {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → {α : AbsEnv C ps Γ} → {β : AbsEnv C ps Γ'} →
    Prog.flow A R P α = some β → {σ : State C Γ} → {o : Out C σ.H Γ'} → Sync σ₀ σ →
    Agree σ₀ Γ α σ.env → Prog.run σ P = .ok o →
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ' β o.st.env
  | _, _, .nil, α, β, hf, σ, o, hs, ha, h => by
    cases hf; cases h; exact ⟨.same rfl rfl rfl rfl, ha⟩
  | _, _, .cons s P, α, β, hf, σ, o, hs, ha, h => by
    obtain ⟨γ, hg, hf⟩ := Option.bind_eq_some_iff.1 hf
    change TRun.seq s.runR P.runR σ = .ok o at h
    unfold TRun.seq at h
    split at h
    · rename_i o₁ h₁
      obtain ⟨o₂, h₂, rfl⟩ := tmap_ok_inv h
      obtain ⟨hk, hag⟩ := Stmt.flow_sound s hg hs ha h₁
      obtain ⟨hk', hag'⟩ := Prog.flow_sound P hf (hk.sync hs) hag h₂
      exact ⟨hk.trans hk', hag'⟩
    · cases h

end

/-- **A callee checked against `assignable A` leaves every other storage
location unchanged**: from any state `σ` of its parameters, entered as a call
enters it, a run that ends keeps every value apart from `A`, the length of
every array `A` does not cover, the ledger and the balance.  `function mint(…)
assignable balances[to], total;` keeps `balances[c]` for every `c != to`. -/
theorem assigns_sound {A : LocSet C ps} {rs Γf Γ Γ' : Ctx} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} (hc : assigns A body = true) (hm : ret.noMem = true)
    (σ : State C ps) {o : Out C (ret.enterT σ).st.H Γf}
    (h : Prog.run (ret.enterT σ).st body = .ok o) : Kept (A.shapes σ) σ o.st := by
  obtain ⟨β, hf⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨hk, hag⟩ := enterT_sound (σ₀ := σ) ret hm σ (A.shapes σ)
  exact hk.trans (Prog.flow_sound body hf (hk.sync ⟨rfl, rfl⟩) (hag (Agree.self σ)) h).1

end Solidity.CallFrames
