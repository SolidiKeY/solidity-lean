import Solidity.Site.Playground.GoalProof.Transport.Relation

/-! # Runs with callbacks carried to a contract with other functions

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-contract-transport`).
At the invariant `⊤` (`topInv`), which `PlaygroundDraft.Holds` reads:
`RelP.exec`, a run with callbacks of a program, carried over, is one of a
related program; `prog_exec`: the runs of a mapped program are those of the
original, carried over. -/

namespace Solidity.Site.Playground.GoalProof.Transport

open Solidity

variable {C : Contract} {fs : List (Name × FunDecl)} {Γ Γ' Δ : Ctx} {H H' : HTy} {pay : Bool}

/-! ## Outcomes -/

variable (fs) in
/-- An outcome with callbacks, carried over. -/
def cout : COut C H Γ → COut (withFuns C fs) H Γ
  | .ok o => .ok (out fs o)
  | .halt e => .halt e
  | .violated => .violated

theorem cout_ofRes (r : TRes (Out C H Γ)) : cout fs (.ofRes r) = .ofRes (r.map (out fs)) := by
  cases r <;> rfl

theorem cout_map {f : Out C H Γ → Out C H' Δ}
    {f' : Out (withFuns C fs) H Γ → Out (withFuns C fs) H' Δ}
    (h : ∀ o, f' (out fs o) = out fs (f o)) (o : COut C H Γ) :
    (cout fs o).map f' = cout fs (o.map f) := by
  cases o with
  | ok o => exact congrArg COut.ok (h o)
  | halt | violated => rfl

theorem out_drop (h : Ext Γ Δ) (o : Out C H Δ) : (out fs o).drop h = out fs (o.drop h) :=
  congrArg (fun e : TEnv (withFuns C fs) o.st.H Γ => (⟨⟨o.st.storage, o.st.H, o.st.heap, e, o.st.net,
    o.st.selfBalance, o.st.tx⟩, o.ext⟩ : Out (withFuns C fs) H Γ)) (drop_env fs h o.st.env)

theorem out_drop' (h : Ext Γ Δ) (e : H <+: H') (o : Out C H' Δ) :
    (⟨(out fs o).st.drop h, e.trans (out fs o).ext⟩ : Out (withFuns C fs) H Γ) =
      out fs ⟨o.st.drop h, e.trans o.ext⟩ :=
  congrArg (fun v : TEnv (withFuns C fs) o.st.H Γ => (⟨⟨o.st.storage, o.st.H, o.st.heap, v, o.st.net,
    o.st.selfBalance, o.st.tx⟩, e.trans o.ext⟩ : Out (withFuns C fs) H Γ)) (drop_env fs h o.st.env)

theorem cout_drop (h : Ext Γ Δ) (e : H <+: H') (o : COut C H' Δ) :
    (cout fs o).map (fun b => (⟨b.st.drop h, e.trans b.ext⟩ : Out (withFuns C fs) H Γ)) =
      cout fs (o.map fun b => ⟨b.st.drop h, e.trans b.ext⟩) :=
  cout_map (out_drop' h e) o

theorem out_back' (o : COut C H Γ) :
    (cout (C := withFuns C fs) C.funs (cout fs o) : COut C H Γ) = o := by
  cases o with
  | ok o => exact congrArg COut.ok (out_back fs o)
  | halt | violated => rfl

theorem callLeave_out {ps rs Γf : Ctx} (ret : CallRet Γ rs Γ') (hb : Ext (rs ++ ps) Γf)
    (σ : State C Γ) (o₁ : Out C σ.H (rs ++ ps)) (o : Out C o₁.st.H Γf) :
    TRun.callLeave ret hb (state fs σ) (out fs o₁) (out fs o) =
      out fs (TRun.callLeave ret hb σ o₁ o) :=
  congrArg (fun v : TEnv (withFuns C fs) o.st.H Γ' => (⟨⟨o.st.storage, o.st.H, o.st.heap, v, o.st.net,
    o.st.selfBalance, o.st.tx⟩, o₁.ext.trans o.ext⟩ : Out (withFuns C fs) σ.H Γ')) (by
    show ret.leaveT (TEnv.wk _ Γ (env fs σ.env)) (TEnv.take rs (TEnv.drop hb (env fs o.st.env))) = _
    rw [wk_env, drop_env, take_env, leaveT_env]; rfl)

theorem cout_receiverOp {E : Ty} {op : ReceiverOp C Γ E} {op' : ReceiverOp (withFuns C fs) Γ E}
    (h : Comm fs (atAlias op) (atAlias op')) (o : COut C H (.alias (.array E) :: Γ)) :
    (cout fs o).receiverOp op' = cout fs (o.receiverOp op) := by
  cases o with
  | ok a =>
    show COut.ofRes ((atAlias op' (state fs a.st)).map _) =
      cout fs (.ofRes ((atAlias op a.st).map _))
    rw [h a.st, cout_ofRes]
    cases atAlias op a.st <;> rfl
  | halt | violated => rfl

theorem cout_pushPrefix {E : Ty} (he : Ext Γ Δ) {v : Src C Δ E} {v' : Src (withFuns C fs) Δ E}
    (h : Same (v.valueT ·) (v'.valueT ·)) (ref : SRef C (.array E)) (o : COut C H Δ) :
    (cout fs o).pushPrefix he v' (sref fs ref) = cout fs (o.pushPrefix he v ref) := by
  cases o with
  | ok a =>
    show COut.ofRes (v'.valueT (state fs a.st) >>= _) = cout fs (.ofRes (v.valueT a.st >>= _))
    rw [cout_ofRes, show v'.valueT (state fs a.st) = v.valueT a.st from h a.st, TRes.map_bind]
    refine congrArg COut.ofRes (bindT_congr fun w => ?_)
    show (if a.st.storage.full ref then _ else _) =
      Except.map _ (if a.st.storage.full ref then _ else _)
    split
    · rfl
    · rw [TRes.map_bind]
      exact bindT_congr fun st => ok_out (drop_state fs he (a.st.withStorage st)) _ _
  | halt | violated => rfl

theorem cout_setLocal {t : LTy} (τ : State C Γ) (e : H <+: τ.H) (i : Idx Γ t)
    (v : t.TDenote C τ.H) :
    cout fs (.ok ⟨τ.setLocal i v, e⟩) = .ok ⟨(state fs τ).setLocal i (den fs t v), e⟩ :=
  congrArg (fun v : TEnv (withFuns C fs) τ.H Γ => COut.ok (⟨⟨τ.storage, τ.H, τ.heap, v, τ.net,
    τ.selfBalance, τ.tx⟩, e⟩ : Out (withFuns C fs) H Γ)) (set_env fs i v τ.env).symm

/-! ## One way -/

/-- The invariant `⊤`. -/
def topInv (C : Contract) (pay : Bool) : StateInv C := ⟨fun _ => True, pay⟩

theorem step_ok {F : TStep C Γ Γ'} {F' : TStep (withFuns C fs) Γ Γ'} (h : Comm fs F F')
    {σ : State C Γ} {o : Out C σ.H Γ'} (ho : F σ = .ok o) : F' (state fs σ) = .ok (out fs o) := by
  rw [h σ, ho]; rfl

theorem step_error {F : TStep C Γ Γ'} {F' : TStep (withFuns C fs) Γ Γ'} (h : Comm fs F F')
    {σ : State C Γ} {e : THalt} (ho : F σ = .error e) : F' (state fs σ) = .error e := by
  rw [h σ, ho]; rfl

theorem exec_det {σ : State C Γ} {s : Stmt C Γ Γ'} {t : Stmt (withFuns C fs) Γ Γ'} (h : Core s t)
    (hf : s.forksIn pay = false) :
    ExecS (topInv _ pay) (state fs σ) t (cout fs (.ofRes (s.run σ))) := by
  rw [cout_ofRes, ← h.run σ]
  exact .det ((h.forks pay).trans hf)

/-- What holds of a reading holds of the carried reading. -/
theorem Same.at {α : Type} {x : State C Γ → α} {x' : State (withFuns C fs) Γ → α}
    (h : Same x x') (p : α → Prop) {σ : State C Γ} (hp : p (x σ)) : p (x' (state fs σ)) :=
  (h σ).symm ▸ hp

theorem exec_drop (h : Ext Γ Δ) (τ : State C Δ) {s : Stmt (withFuns C fs) Γ Γ'}
    {o : COut (withFuns C fs) τ.H Γ'} (hs : ExecS (topInv _ pay) (state fs (τ.drop h)) s o) :
    ExecS (topInv _ pay) ((state fs τ).drop h) s o := by
  show ExecS _ (⟨τ.storage, τ.H, τ.heap, TEnv.drop h (env fs τ.env), τ.net, τ.selfBalance,
    τ.tx⟩ : State (withFuns C fs) Γ) s o
  rw [drop_env]
  exact hs

theorem exec_env {τ : State C Γ} {e : TEnv (withFuns C fs) τ.H Γ} {P : Prog (withFuns C fs) Γ Γ'}
    {o : COut (withFuns C fs) τ.H Γ'} (he : e = env fs τ.env)
    (h : ExecP (topInv _ pay) (state fs τ) P o) :
    ExecP (topInv _ pay) (⟨τ.storage, τ.H, τ.heap, e, τ.net, τ.selfBalance, τ.tx⟩ :
      State (withFuns C fs) Γ) P o := he ▸ h

theorem exec_env_eq {τ : State C Γ} {e : TEnv C τ.H Γ} {P : Prog C Γ Γ'} {o : COut C τ.H Γ'}
    (he : e = τ.env)
    (h : ExecP (topInv _ pay) (⟨τ.storage, τ.H, τ.heap, e, τ.net, τ.selfBalance, τ.tx⟩ :
      State C Γ) P o) : ExecP (topInv _ pay) τ P o := by subst he; exact h

/-- A call's body run from the entry of the carried frame, left. -/
theorem exec_callBody {ps rs Γf : Ctx} {f : Name} (ret : CallRet Γ rs Γ')
    {as' : Args (withFuns C fs) Γ ps} {P : Prog C (rs ++ ps) Γf}
    {P' : Prog (withFuns C fs) (rs ++ ps) Γf} {σ : State C Γ} {a : TEnv C σ.H ps}
    {o : COut C (ret.enterT (σ.withEnv a)).st.H Γf}
    (ha : as'.evalT (state fs σ) = .ok (env fs a)) (he : P'.ext = P.ext)
    (h : ExecP (topInv _ pay) (state fs (ret.enterT (σ.withEnv a)).st) P' (cout fs o)) :
    ExecS (topInv _ pay) (state fs σ) (.call f as' ret P')
      (cout fs (o.map (TRun.callLeave ret P.ext σ (ret.enterT (σ.withEnv a))))) := by
  have key : ∀ e : Out (withFuns C fs) σ.H (rs ++ ps),
      ret.enterT ((state fs σ).withEnv (env fs a)) = e →
      ∀ u : COut (withFuns C fs) e.st.H Γf, ExecP (topInv _ pay) e.st P' u →
        ExecS (topInv _ pay) (state fs σ) (.call f as' ret P')
          (u.map (TRun.callLeave ret P'.ext (state fs σ) e)) := by
    rintro _ rfl u hu
    exact .callBody ha hu
  have := key _ (enterT_state fs ret (σ.withEnv a)) (cout fs o) h
  rw [he] at this
  rw [← cout_map (fs := fs) (callLeave_out ret P.ext σ _) o]
  exact this

mutual

/-- A run with callbacks of a statement, carried over, is one of a related
statement. -/
theorem RelS.exec : {Γ Γ' : Ctx} → {σ : State C Γ} → {s : Stmt C Γ Γ'} → {o : COut C σ.H Γ'} →
    ExecS (topInv C pay) σ s o → ∀ {t : Stmt (withFuns C fs) Γ Γ'}, RelS fs s t →
      ExecS (topInv _ pay) (state fs σ) t (cout fs o)
  | _, _, _, _, _, .det h, _, r => exec_det r.core h
  | _, _, σ, _, _, .transferHalt hp h, _, r => by
    cases r with
    | leaf _ h => cases h
    | transfer hc => exact .transferHalt hp (step_error hc.run h)
  | _, _, _, _, _, .transferViolated _ _ h, _, _ => absurd trivial h
  | _, _, _, _, _, .transferResume (o₁ := o₁) (st := st) (nt := nt) (sb := sb) hp h _ _, _, r => by
    cases r with
    | leaf _ h => cases h
    | transfer hc => 
      exact ExecS.transferResume (J := topInv _ pay) (o₁ := out fs o₁) (st := st) (nt := nt)
        (sb := sb) hp (step_ok (F := TRun.transfer _ _) (F' := TRun.transfer _ _) hc.run h) trivial trivial
  | _, _, _, _, _, .sendHalt hp h, _, r => by
    cases r with
    | leaf _ h => cases h
    | send hc _ => exact .sendHalt hp (step_error hc.run h)
  | _, _, σ, _, _, .sendFailed (pv := pv) hp h, _, r => by
    cases r with
    | leaf _ h => cases h
    | send _ ht =>
      rw [cout_setLocal]
      exact ExecS.sendFailed (J := topInv _ pay) (pv := pv) hp
        (step_ok (F := TRun.transfer _ _) (F' := TRun.transfer _ _) ht h)
  | _, _, σ, _, _, .sendRefused (pv := pv) hp h, _, r => by
    cases r with
    | leaf _ h => cases h
    | send hc _ =>
      have h' := step_ok (F := TRun.send _ _ _) (F' := TRun.send _ _ _) hc.run h
      rw [cout_setLocal]
      exact ExecS.sendRefused (J := topInv _ pay) (pv := pv) hp
        (h'.trans (ok_out (setLocal_state fs σ pv false) _ _).symm)
  | _, _, _, _, _, .sendViolated _ _ h, _, _ => absurd trivial h
  | _, _, _, _, _, .sendResume (pv := pv) (o₁ := o₁) (st := st) (nt := nt) (sb := sb) hp h _ _,
      _, r => by
    cases r with
    | leaf _ h => cases h
    | send _ ht =>
      rw [cout_setLocal]
      exact ExecS.sendResume (J := topInv _ pay) (pv := pv) (o₁ := out fs o₁) (st := st) (nt := nt)
        (sb := sb) hp (step_ok (F := TRun.transfer _ _) (F' := TRun.transfer _ _) ht h) trivial trivial
  | _, _, σ, _, _, .iteHalt h, _, r => by
    cases r with
    | leaf _ h => cases h
    | ite _ hc _ _ => exact .iteHalt ((hc σ).trans h)
  | _, _, σ, _, _, .iteThen h hP, _, r => by
    cases r with
    | leaf _ h => cases h
    | ite _ hc r₁ _ =>
      rw [← cout_map (out_drop _), ← r₁.ext]
      exact .iteThen ((hc σ).trans h) (RelP.exec hP r₁)
  | _, _, σ, _, _, .iteElse h hP, _, r => by
    cases r with
    | leaf _ h => cases h
    | ite _ hc _ r₂ =>
      rw [← cout_map (out_drop _), ← r₂.ext]
      exact .iteElse ((hc σ).trans h) (RelP.exec hP r₂)
  | _, _, σ, _, _, .callArgs h, _, r => by
    cases r with
    | leaf _ h => cases h
    | call _ ha _ => exact .callArgs (by rw [ha σ, h]; rfl)
  | _, _, σ, _, _, .callBody (ret := ret) (a := a) (o := o) h hP, _, r => by
    cases r with
    | leaf _ h => cases h
    | call _ ha hr =>
      exact exec_callBody ret (by rw [ha σ, h]; rfl) hr.ext (RelP.exec hP hr)
  | _, _, _, _, _, .callRec h, _, r => by
    cases r with
    | leaf _ h => cases h
    | callRec _ hc => exact .callRec (RelS.exec h hc)
  | _, _, _, _, _, .callReceiver h, _, r => by
    cases r with
    | leaf _ h => cases h
    | callReceiver _ hc ho =>
      rw [← cout_receiverOp ho]
      exact .callReceiver (RelS.exec h hc)
  | _, _, σ, _, _, .callReceiverPush (a := a) (ref := ref) h hu hQ, _, r => by
    cases r with
    | leaf _ h => cases h
    | callReceiverPush _ hc hr hv =>
      rw [← cout_map (f' := fun b => ⟨b.st, a.ext.trans b.ext⟩) fun _ => rfl,
        ← cout_pushPrefix _ hv, ← hr.ext]
      have hu' : (out fs a).st.env.fst = some (sref fs ref) := congrArg (Option.map (sref fs)) hu
      have hQ' : ExecP (topInv _ pay) ((out fs a).st.drop (.push .refl)) _ _ :=
        exec_env (τ := a.st.drop (.push .refl)) (drop_env fs _ a.st.env) (RelP.exec hQ hr)
      exact ExecS.callReceiverPush (RelS.exec h hc) hu' hQ'
  | _, _, _, _, _, .callReceiverPushUnset h hu, _, r => by
    cases r with
    | leaf _ h => cases h
    | callReceiverPush _ hc _ _ =>
      exact .callReceiverPushUnset (RelS.exec h hc) (congrArg (Option.map (sref fs)) hu)
  | _, _, _, _, _, .callReceiverPushHalt h, _, r => by
    cases r with
    | leaf _ h => cases h
    | callReceiverPush _ hc _ _ => exact .callReceiverPushHalt (RelS.exec h hc)
  | _, _, _, _, _, .callReceiverPushViolated h, _, r => by
    cases r with
    | leaf _ h => cases h
    | callReceiverPush _ hc _ _ => exact .callReceiverPushViolated (RelS.exec h hc)
  | _, _, _, _, _, .tryRevert, _, r => by
    cases r with
    | leaf _ h => cases h
    | tryCall _ _ _ _ _ _ _ => exact .tryRevert
  | _, _, _, _, _, .tryDecode h, _, r => by
    cases r with
    | leaf _ h => cases h
    | tryCall _ _ _ _ _ _ _ => exact .tryDecode (by rw [decodeT_env, h]; rfl)
  | _, _, _, _, _, .tryViolated h, _, _ => absurd trivial h
  | _, _, σ, _, _, .tryOk (st := st) (nt := nt) (sb := sb) (r := v) _ _ hd hP hs, _, r => by
    cases r with
    | leaf _ h => cases h
    | tryCall _ ha _ r₁ _ _ _ =>
      rw [← cout_map (out_drop _), ← r₁.ext]
      exact ExecS.tryOk (C := withFuns C fs) (J := topInv _ pay) (st := st) (nt := nt) (sb := sb) (r := env fs v)
        trivial trivial (by rw [decodeT_env, hd]; rfl)
        (exec_env (τ := (σ.havoc st nt sb).withEnv (TEnv.append _ v σ.env))
          (append_env fs _ v σ.env) (RelP.exec hP r₁))
        fun h => ha.at (fun a => a.1 ≠ 0 ∧ a.1 ≠ σ.tx.selfAddress.1) (hs h)
  | _, _, σ, _, _, .tryError hs hP, _, r => by
    cases r with
    | leaf _ h => cases h
    | tryCall _ ha _ _ r₂ _ _ =>
      rw [← cout_map (out_drop _), ← r₂.ext]
      exact .tryError (fun h => ha.at (·.1 ≠ σ.tx.selfAddress.1) (hs h)) (RelP.exec hP r₂)
  | _, _, σ, _, _, .tryPanic (code := code) (v := v) hs hP, _, r => by
    cases r with
    | leaf _ h => cases h
    | tryCall _ ha _ _ _ r₃ _ =>
      rw [← cout_map (out_drop _), ← r₃.ext]
      exact .tryPanic (v := v) (fun h => ha.at (·.1 ≠ σ.tx.selfAddress.1) (hs h))
        (by rw [code_env]; exact exec_env (τ := σ.withEnv (TEnv.append _ _ σ.env)) (append_env fs _ _ σ.env) (RelP.exec hP r₃))
  | _, _, σ, _, _, .tryOther hs hP, _, r => by
    cases r with
    | leaf _ h => cases h
    | tryCall _ ha _ _ _ _ r₄ =>
      rw [← cout_map (out_drop _), ← r₄.ext]
      exact .tryOther (fun h => ha.at (·.1 ≠ σ.tx.selfAddress.1) (hs h)) (RelP.exec hP r₄)
  | _, _, σ, _, _, .trySelfOk (o₁ := o₁) h₀ hs h hP, _, r => by
    cases r with
    | leaf _ h => cases h
    | tryCall _ ha hc r₁ _ _ _ =>
      rw [← cout_drop _ o₁.ext, ← r₁.ext]
      exact .trySelfOk (ha.at (·.1 ≠ 0) h₀) (ha.at (·.1 = σ.tx.selfAddress.1) hs)
        (RelS.exec h hc) (RelP.exec hP r₁)
  | _, _, σ, _, _, .trySelfHalt h₀ hs h a b c, _, r => by
    cases r with
    | leaf _ h => cases h
    | tryCall _ ha hc _ _ _ _ =>
      exact .trySelfHalt (ha.at (·.1 ≠ 0) h₀)
        (ha.at (·.1 = σ.tx.selfAddress.1) hs) (RelS.exec h hc) a b c
  | _, _, σ, _, _, .trySelfError h₀ hs h hP, _, r => by
    cases r with
    | leaf _ h => cases h
    | tryCall _ ha hc _ r₂ _ _ =>
      rw [← cout_map (out_drop _), ← r₂.ext]
      exact .trySelfError (ha.at (·.1 ≠ 0) h₀)
        (ha.at (·.1 = σ.tx.selfAddress.1) hs) (RelS.exec h hc) (RelP.exec hP r₂)
  | _, _, σ, _, _, .trySelfOther h₀ hs h he hP, _, r => by
    cases r with
    | leaf _ h => cases h
    | tryCall _ ha hc _ _ _ r₄ =>
      rw [← cout_map (out_drop _), ← r₄.ext]
      exact .trySelfOther (ha.at (·.1 ≠ 0) h₀)
        (ha.at (·.1 = σ.tx.selfAddress.1) hs) (RelS.exec h hc) he (RelP.exec hP r₄)
  | _, _, σ, _, _, .trySelfPanic (code := code) (v := v) h₀ hs h he hP, _, r => by
    cases r with
    | leaf _ h => cases h
    | tryCall _ ha hc _ _ r₃ _ =>
      rw [← cout_map (out_drop _), ← r₃.ext]
      exact .trySelfPanic (v := v) (ha.at (·.1 ≠ 0) h₀)
        (ha.at (·.1 = σ.tx.selfAddress.1) hs) (RelS.exec h hc) he
        (by rw [code_env]; exact exec_env (τ := σ.withEnv (TEnv.append _ _ σ.env)) (append_env fs _ _ σ.env) (RelP.exec hP r₃))
  | _, _, σ, _, _, .trySelfViolated h₀ hs h, _, r => by
    cases r with
    | leaf _ h => cases h
    | tryCall _ ha hc _ _ _ _ =>
      exact .trySelfViolated (ha.at (·.1 ≠ 0) h₀)
        (ha.at (·.1 = σ.tx.selfAddress.1) hs) (RelS.exec h hc)
  | _, _, σ, _, _, .loopHalt hb h, _, r => by
    cases r with
    | leaf _ h => cases h
    | loop _ hc r => exact .loopHalt (r.back.trans hb) ((hc σ).trans h)
  | _, _, σ, _, _, .loopExit hb h, _, r => by
    cases r with
    | leaf _ h => cases h
    | loop _ hc r => exact .loopExit (r.back.trans hb) ((hc σ).trans h)
  | _, _, σ, _, _, .loopIter (υ := υ) (body := body) hb h hP ho, _, r => by
    have hL := RelS.exec ho r
    cases r with
    | leaf _ h => cases h
    | loop _ hc r =>
      rw [← cout_map (f' := fun b => ⟨b.st, υ.ext.trans b.ext⟩) fun _ => rfl]
      have hP' := RelP.exec hP r
      have hL' := exec_drop body.ext υ.st hL
      revert hP' hL'
      rw [← r.ext]
      exact fun hP' hL' => ExecS.loopIter (υ := out fs υ) (r.back.trans hb) ((hc σ).trans h) hP' hL'
  | _, _, σ, _, _, .loopStop (o := o) hb h hP hk, _, r => by
    cases r with
    | leaf _ h => cases h
    | loop _ hc r =>
      rw [← cout_map (out_drop _), ← r.ext]
      exact .loopStop (r.back.trans hb) ((hc σ).trans h) (RelP.exec hP r) (by
        cases o <;> exact hk)
  | _, _, _, _, _, .loopDiverge hb, _, r => by
    cases r with
    | leaf _ h => cases h
    | loop _ _ r => exact .loopDiverge (r.back.trans hb)
  | _, _, _, _, _, .block hb hP, _, r => by
    cases r with
    | leaf _ h => cases h
    | block _ r =>
      rw [← cout_map (out_drop _), ← r.ext]
      exact .block (r.back.trans hb) (RelP.exec hP r)
  | _, _, _, _, _, .catchDataHalt hb he, _, r => by
    cases r with
    | leaf _ h => cases h
    | catchData hc _ => exact .catchDataHalt ((hc.back pay).trans hb) he
  | _, _, _, _, _, .catchDataBody (o₁ := o₁) hb h hP, _, r => by
    cases r with
    | leaf _ h => cases h
    | catchData hc r =>
      rw [← cout_drop _ o₁.ext, ← r.ext]
      exact ExecS.catchDataBody (J := topInv _ pay) ((hc.back pay).trans hb)
        (step_ok (litBytes_run (F := TRun.nil) (F' := TRun.nil) (fun _ => rfl) _) h) (RelP.exec hP r)

/-- A run with callbacks of a program, carried over, is one of a related
program. -/
theorem RelP.exec : {Γ Γ' : Ctx} → {σ : State C Γ} → {P : Prog C Γ Γ'} → {o : COut C σ.H Γ'} →
    ExecP (topInv C pay) σ P o → ∀ {Q : Prog (withFuns C fs) Γ Γ'}, RelP fs P Q →
      ExecP (topInv _ pay) (state fs σ) Q (cout fs o)
  | _, _, _, _, _, .nil, _, r => by cases r; exact .nil
  | _, _, _, _, _, .cons (o₁ := o₁) h hP, _, r => by
    cases r with
    | cons hs hr =>
      rw [← cout_map (f' := Out.cat (out fs o₁)) fun _ => rfl]
      exact .cons (RelS.exec h hs) (RelP.exec hP hr)
  | _, _, _, _, _, .halt h, _, r => by
    cases r with
    | cons hs _ => exact .halt (RelS.exec h hs)
  | _, _, _, _, _, .violated h, _, r => by
    cases r with
    | cons hs _ => exact .violated (RelS.exec h hs)

end

/-! ## Both ways -/

/-- **The runs with callbacks of related programs are the same**, carried over. -/
theorem RelP.exec_iff {σ : State C Γ} {P : Prog C Γ Γ'} {Q : Prog (withFuns C fs) Γ Γ'}
    (r : RelP fs P Q) (o : COut C σ.H Γ') :
    ExecP (topInv _ pay) (state fs σ) Q (cout fs o) ↔ ExecP (topInv C pay) σ P o := by
  refine ⟨fun h => ?_, fun h => RelP.exec h r⟩
  have := RelP.exec (C := withFuns C fs) (fs := C.funs) h r.symm
  rw [out_back'] at this
  exact exec_env_eq (unenv_env fs σ.env) this

theorem prog_exec (P : Prog C Γ Γ') {σ : State C Γ} (o : COut C σ.H Γ') :
    ExecP (topInv _ pay) (state fs σ) (prog fs P) (cout fs o) ↔ ExecP (topInv C pay) σ P o :=
  (relP_prog fs P).exec_iff o

end Solidity.Site.Playground.GoalProof.Transport
