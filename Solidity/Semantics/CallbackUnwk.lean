import Solidity.Semantics.CallbackWk

/-!
# Callback execution reflects local weakening

Every callback execution of a weakened statement or program projects to an
execution of the original syntax. Together with `Semantics/CallbackWk.lean`,
the public `Stmt.exec_wk_iff` and `Prog.exec_wk_iff` give exact correspondence
through any typed local thinning. `Prog.exec_withoutAlias` recovers the original
execution after a fresh storage alias and the program's scope are removed.

The proofs cover the full current syntax, including paying loops, closed call
frames and all try branches. A proof-only loop view fixes the loop's indices
for induction; both directions relate it to the existing callback judgement.
No execution clause, interpreter representation or source syntax changes.
`Semantics/DeferredCorrespondence.lean` applies these laws to direct/captured
deferred operands. `Semantics/NativeDeferredCallback.lean` connects that result
to native receiver syntax and the callback calculus.
-/

namespace Solidity.CallbackUnwk

open Solidity.CallbackWk

variable {C : Contract}

def UWkS (J : StateInv C) {Γ Γ' : Ctx} (s : Stmt C Γ Γ') : Prop :=
  ∀ {Δ : Ctx} (h : Thin Γ Δ) (τ : State C Δ) {o' : COut C τ.H (s.wk h).1},
    ExecS J τ (s.wk h).2.2 o' →
      ∃ o, ExecS J (τ.thin h) s o ∧ CWkRel (s.wk h).2.1 (TEnv.off h τ.env) o o'

def UWkP (J : StateInv C) {Γ Γ' : Ctx} (P : Prog C Γ Γ') : Prop :=
  ∀ {Δ : Ctx} (h : Thin Γ Δ) (τ : State C Δ) {o' : COut C τ.H (P.wk h).1},
    ExecP J τ (P.wk h).2.2 o' →
      ∃ o, ExecP J (τ.thin h) P o ∧ CWkRel (P.wk h).2.1 (TEnv.off h τ.env) o o'

/-- A run related to one that ends ends too, the other's state being its state lifted. -/
theorem _root_.Solidity.CallbackWk.CWkRel.of_ok {Γ Δ : Ctx} {H : HTy} {h : Thin Γ Δ}
    {off : List ((t : LTy) × t.TDenote C H)} {o : COut C H Γ} {b : Out C H Δ}
    (hr : CWkRel h off o (.ok b)) :
    ∃ (a : Out C H Γ) (d' : TEnv C a.st.H Δ), o = .ok a ∧ TEnv.off h d' = offWk a.ext off ∧
      b = ⟨a.st.lift h d', a.ext⟩ := by
  cases o with
  | ok a => obtain ⟨d', hd, e⟩ := hr; exact ⟨a, d', rfl, hd, e⟩
  | halt _ => cases hr
  | violated => cases hr

/-- A run related to one that halts halts alike. -/
theorem _root_.Solidity.CallbackWk.CWkRel.of_halt {Γ Δ : Ctx} {H : HTy} {h : Thin Γ Δ}
    {off : List ((t : LTy) × t.TDenote C H)} {o : COut C H Γ} {e : THalt}
    (hr : CWkRel h off o (.halt e)) : o = .halt e := by
  cases o with
  | halt _ => cases hr; rfl
  | ok _ => cases hr
  | violated => cases hr

/-- A run related to one that breaks the invariant breaks it. -/
theorem _root_.Solidity.CallbackWk.CWkRel.of_violated {Γ Δ : Ctx} {H : HTy} {h : Thin Γ Δ}
    {off : List ((t : LTy) × t.TDenote C H)} {o : COut C H Γ}
    (hr : CWkRel h off o .violated) : o = .violated := by
  cases o with
  | violated => rfl
  | ok _ => cases hr
  | halt _ => cases hr

theorem at_thin {Γ Δ : Ctx} (J : StateInv C) (h : Thin Γ Δ) (τ : State C Δ) :
    J.at (τ.thin h) ↔ J.at τ := Iff.rfl

theorem val_thin {Γ Δ : Ctx} (h : Thin Γ Δ) (τ : State C Δ) {p : PrimTy} (v : Val C Γ p) :
    (v.wk h).evalT τ = v.evalT (τ.thin h) := by
  simpa only [State.lift_thin] using Val.evalT_wk h (τ.thin h) τ.env v

theorem det_unwk {Γ Γ' Δ : Ctx} (J : StateInv C) (s : Stmt C Γ Γ')
    (h : Thin Γ Δ) (τ : State C Δ) (hf : (s.wk h).2.2.forksIn J.pay = false) :
    ∃ o, ExecS J (τ.thin h) s o ∧
      CWkRel (s.wk h).2.1 (TEnv.off h τ.env) o (.ofRes ((s.wk h).2.2.run τ)) := by
  refine ⟨_, ExecS.det ((forksIn_stmt s h).symm.trans hf), ?_⟩
  have hr := CWkRel.of_res (Stmt.run_wk s h (τ.thin h) τ.env)
  dsimp only [State.lift, State.thin, State.withEnv] at hr
  rw [TEnv.put_thin h τ.env] at hr
  exact hr

/-- A proof-only view of the callback loop clauses, with the loop fixed as a parameter. -/
inductive LoopExec (J : StateInv C) {Γ Γ₁ : Ctx} (a : LoopAnn C Γ) (c : Val C Γ .bool)
    (body : Prog C Γ Γ₁) : (σ : State C Γ) → COut C σ.H Γ → Prop where
  | det {σ : State C Γ} : body.callsBack J.pay = false →
      LoopExec J a c body σ (.ofRes ((Stmt.loop a c body).run σ))
  | halt {σ : State C Γ} {e : THalt} : body.callsBack J.pay = true → c.evalT σ = .error e →
      LoopExec J a c body σ (.halt e)
  | exit {σ : State C Γ} : body.callsBack J.pay = true → c.evalT σ = .ok false →
      LoopExec J a c body σ (.ok ⟨σ, List.prefix_refl _⟩)
  | iter {σ : State C Γ} {v : Out C σ.H Γ₁} {o : COut C (v.st.drop body.ext).H Γ} :
      body.callsBack J.pay = true → c.evalT σ = .ok true → ExecP J σ body (.ok v) →
      LoopExec J a c body (v.st.drop body.ext) o →
        LoopExec J a c body σ (o.map (Out.cat (Out.drop body.ext v)))
  | stop {σ : State C Γ} {o : COut C σ.H Γ₁} :
      body.callsBack J.pay = true → c.evalT σ = .ok true → ExecP J σ body o → o.isOk = false →
        LoopExec J a c body σ (o.map (Out.drop body.ext))
  | diverge {σ : State C Γ} : body.callsBack J.pay = true → LoopExec J a c body σ (.halt .diverge)

def AsLoop (J : StateInv C) {Γ Γ' : Ctx} (σ : State C Γ) (s : Stmt C Γ Γ')
    (o : COut C σ.H Γ') : Prop :=
  match s with
  | .loop a c body => LoopExec J a c body σ o
  | _ => True

theorem asLoop {J : StateInv C} {Γ Γ' : Ctx} {σ : State C Γ} {s : Stmt C Γ Γ'}
    {o : COut C σ.H Γ'} (he : ExecS J σ s o) : AsLoop J σ s o := by
  induction he using ExecS.rec (motive_2 := fun _ _ _ _ => True) with
  | @det Γ₀ Γ₁ τ s₀ hf =>
    cases s₀ <;> try trivial
    case loop a c body => exact .det hf
  | loopHalt ht hc => exact .halt ht hc
  | loopExit ht hc => exact .exit ht hc
  | loopIter ht hc hp hl _ ih => exact .iter ht hc hp ih
  | loopStop ht hc hp hn _ => exact .stop ht hc hp hn
  | loopDiverge ht => exact .diverge ht
  | _ => trivial

/-- **What a statement's callback run is, read off the statement**: one arm per statement
that runs others or hands control out. The `.call` and `.loop` arms are `True` and say
nothing: use `ExecS.call_cases` and `asLoop` there. Every other statement has only its
typed run (`False` here). `forks` proves it once, so that a proof about one statement need
not refute the constructors of all the others. -/
def Forks (J : StateInv C) {Γ Γ' : Ctx} (σ : State C Γ) (s : Stmt C Γ Γ')
    (o : COut C σ.H Γ') : Prop :=
  match s with
  | .transfer r a => J.pay = true ∧
    ((∃ e, TRun.transfer r a σ = .error e ∧ o = .halt e) ∨
      ∃ b, TRun.transfer r a σ = .ok b ∧ ((¬ J.at b.st ∧ o = .violated) ∨
        ∃ st nt sb, J.at b.st ∧ J.at (b.st.havoc st nt sb) ∧
          o = .ok ⟨b.st.havoc st nt sb, b.ext⟩))
  | .send pv r a full => (J.pay || full) = true ∧
    ((∃ e, TRun.send pv r a σ = .error e ∧ o = .halt e) ∨
      (o = .ok ⟨σ.setLocal pv (false : Bool), List.prefix_refl _⟩ ∧
        (TRun.send pv r a σ = .ok ⟨σ.setLocal pv (false : Bool), List.prefix_refl _⟩ ∨
          ∃ b, TRun.transfer r a σ = .ok b)) ∨
      ∃ b, TRun.transfer r a σ = .ok b ∧ ((¬ J.at b.st ∧ o = .violated) ∨
        ∃ st nt sb, J.at b.st ∧ J.at (b.st.havoc st nt sb) ∧
          o = .ok ⟨(b.st.havoc st nt sb).setLocal pv (true : Bool), b.ext⟩))
  | .ite c thn els => (∃ e, c.evalT σ = .error e ∧ o = .halt e) ∨
    (c.evalT σ = .ok true ∧ ∃ u, ExecP J σ thn u ∧ o = u.map (Out.drop thn.ext)) ∨
    (c.evalT σ = .ok false ∧ ∃ u, ExecP J σ els u ∧ o = u.map (Out.drop els.ext))
  | .block body => body.callsBack J.pay = true ∧
    ∃ u, ExecP J σ body u ∧ o = u.map (Out.drop body.ext)
  | .call .. | .loop .. => True
  | .callRec f _ args ret body => ExecS J σ (.call f args ret (body ())) o
  | .callReceiver f args r body op =>
    ∃ u, ExecS J σ (.call f args (.storage _ r) body) u ∧ o = u.receiverOp op
  | .callReceiverPush f args r body code value =>
    ∃ v, ExecS J σ (.call f args (.storage _ r) body) v ∧
      ((∃ a ref u, v = .ok a ∧ a.st.env.1 = some ref ∧
          ExecP J (a.st.drop (.push .refl)) code u ∧
          o = (u.pushPrefix code.ext value ref).map (fun b => ⟨b.st, a.ext.trans b.ext⟩)) ∨
        (∃ a, v = .ok a ∧ a.st.env.1 = none ∧ o = .halt .revert) ∨
        (∃ e, v = .halt e ∧ o = .halt e) ∨ (v = .violated ∧ o = .violated))
  | .catchData _ _ _ sbody _ _ _ body =>
    (Prog.callsBack J.pay sbody || Prog.callsBack J.pay body) = true ∧
      ((∃ e, e ≠ .panic ∧ o = .halt e) ∨
        ∃ bs a u, TRun.litBytesT bs TRun.nil σ = .ok a ∧ ExecP J a.st body u ∧
          o = u.map fun o' => ⟨o'.st.drop ((Ext.push .refl).trans body.ext), a.ext.trans o'.ext⟩)
  | .tryCall (ρ := ρ) (κ := κ) call rets ok err code pnc other sargs sbody self =>
    let mine := self = true ∧ (call.addr.evalT σ).1 ≠ 0 ∧
      (call.addr.evalT σ).1 = σ.tx.selfAddress.1
    let theirs := self = true → (call.addr.evalT σ).1 ≠ σ.tx.selfAddress.1
    let run := ExecS J σ (.call call.fn sargs (.rets rets.toRet) sbody)
    o = .halt .revert ∨
    (∃ vs e, rets.decodeT (C := C) (H := σ.H) vs = .error e ∧ o = .halt e) ∨
    (¬ J.at σ ∧ o = .violated) ∨
    (∃ st nt sb vs rest r u, J.at σ ∧ J.at (σ.havoc st nt sb) ∧
      rets.decodeT vs = .ok (r, rest) ∧
      ExecP J ((σ.havoc st nt sb).withEnv (TEnv.append ρ r σ.env)) ok u ∧
      (self = true → (call.addr.evalT σ).1 ≠ 0 ∧
        (call.addr.evalT σ).1 ≠ σ.tx.selfAddress.1) ∧
      o = u.map (Out.drop ((Ext.append Γ ρ).trans ok.ext))) ∨
    (∃ u, ExecP J σ err u ∧ o = u.map (Out.drop err.ext) ∧
      (theirs ∨ mine ∧ ∃ d, run (.halt (.revertWith d)))) ∨
    (∃ v u, ExecP J (σ.withEnv (TEnv.append κ (code.decodeT v) σ.env)) pnc u ∧
      o = u.map (Out.drop ((Ext.append Γ κ).trans pnc.ext)) ∧
      (theirs ∨ mine ∧ ∃ e, run (.halt e) ∧
        (e = .panic ∨ ∃ d, e = .revertWith d ∧ Semantics.decodePanic d = some v))) ∨
    (∃ u, ExecP J σ other u ∧ o = u.map (Out.drop other.ext) ∧
      (theirs ∨ mine ∧ ∃ e, run (.halt e) ∧ (e = .revert ∨ ∃ d, e = .revertWith d))) ∨
    (mine ∧ ((∃ a u, run (.ok a) ∧ ExecP J a.st ok u ∧
        o = u.map fun o' => ⟨o'.st.drop ((Ext.append Γ ρ).trans ok.ext), a.ext.trans o'.ext⟩) ∨
      (∃ e, run (.halt e) ∧ e ≠ .revert ∧ e ≠ .panic ∧ (∀ d, e ≠ .revertWith d) ∧ o = .halt e) ∨
      (run .violated ∧ o = .violated)))
  | _ => False

/-- A callback run is the typed run of a statement that does not fork, or its arm of `Forks`. -/
theorem forks {J : StateInv C} {Γ Γ' : Ctx} {σ : State C Γ} {s : Stmt C Γ Γ'}
    {o : COut C σ.H Γ'} (he : ExecS J σ s o) :
    (s.forksIn J.pay = false ∧ o = .ofRes (s.run σ)) ∨ Forks J σ s o :=
  ExecS.casesOn
    (motive_1 := fun σ s o _ => (s.forksIn J.pay = false ∧ o = .ofRes (s.run σ)) ∨ Forks J σ s o) he
    (det := fun h => .inl ⟨h, rfl⟩)
    (transferHalt := fun hp h => .inr ⟨hp, .inl ⟨_, h, rfl⟩⟩)
    (transferViolated := fun hp h hj => .inr ⟨hp, .inr ⟨_, h, .inl ⟨hj, rfl⟩⟩⟩)
    (transferResume := fun hp h hj hk => .inr ⟨hp, .inr ⟨_, h, .inr ⟨_, _, _, hj, hk, rfl⟩⟩⟩)
    (sendHalt := fun hp h => .inr ⟨hp, .inl ⟨_, h, rfl⟩⟩)
    (sendFailed := fun hp h => .inr ⟨hp, .inr (.inl ⟨rfl, .inr ⟨_, h⟩⟩)⟩)
    (sendRefused := fun hp h => .inr ⟨hp, .inr (.inl ⟨rfl, .inl h⟩)⟩)
    (sendViolated := fun hp h hj => .inr ⟨hp, .inr (.inr ⟨_, h, .inl ⟨hj, rfl⟩⟩)⟩)
    (sendResume := fun hp h hj hk =>
      .inr ⟨hp, .inr (.inr ⟨_, h, .inr ⟨_, _, _, hj, hk, rfl⟩⟩)⟩)
    (iteHalt := fun h => .inr (.inl ⟨_, h, rfl⟩))
    (iteThen := fun h hu => .inr (.inr (.inl ⟨h, _, hu, rfl⟩)))
    (iteElse := fun h hu => .inr (.inr (.inr ⟨h, _, hu, rfl⟩)))
    (callArgs := fun _ => .inr trivial)
    (callBody := fun _ _ => .inr trivial)
    (callRec := fun h => .inr h)
    (callReceiver := fun h => .inr ⟨_, h, rfl⟩)
    (callReceiverPush := fun h hr hu => .inr ⟨_, h, .inl ⟨_, _, _, rfl, hr, hu, rfl⟩⟩)
    (callReceiverPushUnset := fun h hr => .inr ⟨_, h, .inr (.inl ⟨_, rfl, hr, rfl⟩)⟩)
    (callReceiverPushHalt := fun h => .inr ⟨_, h, .inr (.inr (.inl ⟨_, rfl, rfl⟩))⟩)
    (callReceiverPushViolated := fun h => .inr ⟨_, h, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩)
    (tryRevert := .inr (.inl rfl))
    (tryDecode := fun h => .inr (.inr (.inl ⟨_, _, h, rfl⟩)))
    (tryViolated := fun h => .inr (.inr (.inr (.inl ⟨h, rfl⟩))))
    (tryOk := fun hj hk hd hu hg =>
      .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, hj, hk, hd, hu, hg, rfl⟩)))))
    (tryError := fun h hu => .inr (.inr (.inr (.inr (.inr (.inl ⟨_, hu, rfl, .inl h⟩))))))
    (tryPanic := fun h hu =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hu, rfl, .inl h⟩)))))))
    (tryOther := fun h hu =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, hu, rfl, .inl h⟩))))))))
    (trySelfOk := fun hz hs hc hu => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨⟨rfl, hz, hs⟩, .inl ⟨_, _, hc, hu, rfl⟩⟩))))))))
    (trySelfHalt := fun hz hs hc h1 h2 h3 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨⟨rfl, hz, hs⟩, .inr (.inl ⟨_, hc, h1, h2, h3, rfl⟩)⟩))))))))
    (trySelfError := fun hz hs hc hu =>
      .inr (.inr (.inr (.inr (.inr (.inl ⟨_, hu, rfl, .inr ⟨⟨rfl, hz, hs⟩, _, hc⟩⟩))))))
    (trySelfOther := fun hz hs hc h hu => .inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨_, hu, rfl, .inr ⟨⟨rfl, hz, hs⟩, _, hc, h⟩⟩))))))))
    (trySelfPanic := fun hz hs hc h hu => .inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨_, _, hu, rfl, .inr ⟨⟨rfl, hz, hs⟩, _, hc, h⟩⟩)))))))
    (trySelfViolated := fun hz hs hc => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨⟨rfl, hz, hs⟩, .inr (.inr ⟨hc, rfl⟩)⟩))))))))
    (loopHalt := fun _ _ => .inr trivial)
    (loopExit := fun _ _ => .inr trivial)
    (loopIter := fun _ _ _ _ => .inr trivial)
    (loopStop := fun _ _ _ _ => .inr trivial)
    (loopDiverge := fun _ => .inr trivial)
    (block := fun h hu => .inr ⟨h, _, hu, rfl⟩)
    (catchDataHalt := fun h he => .inr ⟨h, .inl ⟨_, he, rfl⟩⟩)
    (catchDataBody := fun h hl hu => .inr ⟨h, .inr ⟨_, _, _, hl, hu, rfl⟩⟩)

/-- The run of a statement that does not fork, as `forks` gives it, projects. -/
theorem det_run {Γ Γ' Δ : Ctx} {J : StateInv C} {s : Stmt C Γ Γ'} {h : Thin Γ Δ} {τ : State C Δ}
    {o' : COut C τ.H (s.wk h).1}
    (hd : (s.wk h).2.2.forksIn J.pay = false ∧ o' = .ofRes ((s.wk h).2.2.run τ)) :
    ∃ o, ExecS J (τ.thin h) s o ∧ CWkRel (s.wk h).2.1 (TEnv.off h τ.env) o o' :=
  hd.2 ▸ det_unwk J s h τ hd.1

/-- A statement that never forks projects. -/
theorem leaf_unwk {Γ Γ' : Ctx} (J : StateInv C) (s : Stmt C Γ Γ')
    (hs : s.forksIn J.pay = false) : UWkS J s := fun h _ _ he =>
  have hf := (forksIn_stmt s h).trans hs
  det_run ⟨hf, he.eq_run_of_forksIn hf⟩

theorem loop_unwk {Γ Γ₁ : Ctx} (J : StateInv C) (a : LoopAnn C Γ) (c : Val C Γ .bool)
    (body : Prog C Γ Γ₁) (hb : UWkP J body) : UWkS J (.loop a c body) := by
  intro Δ h τ o' he
  have hl : LoopExec J (a.wk h) (c.wk h) (body.wk h).2.2 τ o' := asLoop he
  clear he
  induction hl with
  | @det τ ht => exact det_unwk J _ h τ ht
  | @halt τ err ht hc =>
    exact ⟨_, .loopHalt ((callsBack_prog body h).symm.trans ht)
      ((val_thin h τ c).symm.trans hc), rfl⟩
  | @exit τ ht hc =>
    refine ⟨_, ExecS.loopExit ((callsBack_prog body h).symm.trans ht)
      ((val_thin h τ c).symm.trans hc), ?_⟩
    have hr := CWkRel.lift_ok h τ.env (⟨τ.thin h, List.prefix_refl _⟩ : Out C τ.H Γ)
    simp only [Out.lift, TEnv.wk_self] at hr
    dsimp only [State.lift, State.thin, State.withEnv] at hr
    rw [TEnv.put_thin h τ.env] at hr
    exact hr
  | @iter τ v o ht hc hp hl ih =>
    obtain ⟨u, hu, hr⟩ := hb h τ hp
    cases u with
    | halt _ => cases hr
    | violated => cases hr
    | ok b =>
      obtain ⟨d', hd, rfl⟩ := hr
      have ho := Prog.wk_over body h
      obtain ⟨u', hu', hr'⟩ := ih
      dsimp only [State.thin, State.drop, State.lift, State.withEnv] at hu' hr'
      rw [(ho.tenv b.st.env d').1,
        TEnv.thin_put h (TEnv.drop body.ext b.st.env) (TEnv.drop (body.wk h).2.2.ext d')] at hu'
      rw [(ho.tenv b.st.env d').1,
        TEnv.off_put h (TEnv.drop body.ext b.st.env) (TEnv.drop (body.wk h).2.2.ext d')] at hr'
      exact ⟨_, ExecS.loopIter ((callsBack_prog body h).symm.trans ht)
        ((val_thin h τ c).symm.trans hc) hu hu',
        CWkRel.cat (Out.drop body.ext b) (TEnv.drop (body.wk h).2.2.ext d')
          ((ho.tenv b.st.env d').2.trans hd) hr'⟩
  | @stop τ o ht hc hp hn =>
    obtain ⟨u, hu, hr⟩ := hb h τ hp
    exact ⟨_, ExecS.loopStop ((callsBack_prog body h).symm.trans ht)
      ((val_thin h τ c).symm.trans hc) hu ((CWkRel.isOk hr).symm.trans hn),
      CWkRel.drop (Prog.wk_over body h) hr⟩
  | @diverge τ ht => exact ⟨_, .loopDiverge ((callsBack_prog body h).symm.trans ht), rfl⟩

theorem args_thin {Γ Δ ps : Ctx} (h : Thin Γ Δ) (τ : State C Δ) (args : Args C Γ ps) :
    (args.wk h).evalT τ = args.evalT (τ.thin h) := by
  have hr := Args.evalT_wk h (τ.thin h) τ.env args
  dsimp only [State.lift, State.thin, State.withEnv] at hr
  rw [TEnv.put_thin h τ.env] at hr
  exact hr

theorem call_cases {Γ Γ' ps rs Γf : Ctx} (J : StateInv C) (σ : State C Γ)
    (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf)
    {o : COut C σ.H Γ'} (he : ExecS J σ (.call f args ret body) o) :
    (∃ err, args.evalT σ = .error err ∧ o = .halt err) ∨
    (∃ a u, args.evalT σ = .ok a ∧ ExecP J (ret.enterT (σ.withEnv a)).st body u ∧
      o = u.map (TRun.callLeave ret body.ext σ (ret.enterT (σ.withEnv a)))) :=
  ExecS.call_cases he

/-- What a call's body leaves the weakened caller projects, `ret` still a variable. -/
theorem call_leave {Γ Γ' Δ ps rs Γf : Ctx} (J : StateInv C) (h : Thin Γ Δ) (τ : State C Δ)
    (f : Name) {args : Args C Γ ps} (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf)
    {a : TEnv C τ.H ps} (ha : args.evalT (τ.thin h) = .ok a)
    {u : COut C (ret.enterT ((τ.thin h).withEnv a)).st.H Γf}
    (hs : ExecP J (ret.enterT ((τ.thin h).withEnv a)).st body u) :
    ∃ o, ExecS J (τ.thin h) (.call f args ret body) o ∧ CWkRel (ret.wk h).2.1 (TEnv.off h τ.env) o
      (u.map (TRun.callLeave (ret.wk h).2.2 body.ext τ (ret.enterT ((τ.thin h).withEnv a)))) := by
  have hr := callLeave_wk h (τ.thin h) τ.env ret body.ext (ret.enterT ((τ.thin h).withEnv a)) u
  dsimp only [State.lift, State.thin, State.withEnv] at hr
  rw [TEnv.put_thin h τ.env] at hr
  exact ⟨_, ExecS.callBody ha hs, hr⟩

theorem call_unwk {Γ Γ' ps rs Γf : Ctx} (J : StateInv C) (f : Name) (args : Args C Γ ps)
    (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf) : UWkS J (.call f args ret body) := by
  intro Δ h τ o' he
  change ExecS J τ (.call f (args.wk h) (ret.wk h).2.2 body) o' at he
  rcases call_cases J τ f (args.wk h) (ret.wk h).2.2 body he with
    ⟨err, ha, rfl⟩ | ⟨a, u, ha, hp, rfl⟩
  · exact ⟨_, ExecS.callArgs (f := f) (ret := ret) (body := body)
      ((args_thin h τ args).symm.trans ha), rfl⟩
  · replace ha := (args_thin h τ args).symm.trans ha
    cases ret <;> exact call_leave J h τ f _ body ha hp

theorem callRec_cases {Γ Γ' ps rs : Ctx} (J : StateInv C) (σ : State C Γ) (f : Name) (dd : Nat)
    (args : Args C Γ ps) (ret : CallRet Γ rs Γ') (body : Unit → Prog C (rs ++ ps) (rs ++ ps))
    {o : COut C σ.H Γ'} (he : ExecS J σ (.callRec f dd args ret body) o) :
    ExecS J σ (.call f args ret (body ())) o :=
  (forks he).elim (fun h => nomatch h.1) id

theorem callRec_unwk {Γ Γ' ps rs : Ctx} (J : StateInv C) (f : Name) (dd : Nat)
    (args : Args C Γ ps) (ret : CallRet Γ rs Γ') (body : Unit → Prog C (rs ++ ps) (rs ++ ps)) :
    UWkS J (.callRec f dd args ret body) := by
  intro Δ h τ o' he
  change ExecS J τ (.callRec f dd (args.wk h) (ret.wk h).2.2 body) o' at he
  obtain ⟨u, hu, hr⟩ := call_unwk J f args ret (body ()) h τ (callRec_cases J τ f dd _ _ body he)
  exact ⟨_, ExecS.callRec hu, hr⟩

theorem thin_self {Γ Δ : Ctx} (h : Thin Γ Δ) (τ : State C Δ) :
    CWkRel h (TEnv.off h τ.env) (.ok ⟨τ.thin h, List.prefix_refl _⟩) (.ok ⟨τ, List.prefix_refl _⟩) := by
  refine ⟨τ.env, (offWk_self _ _).symm, ?_⟩
  dsimp only [State.thin, State.lift, State.withEnv]
  rw [TEnv.put_thin h τ.env]

theorem havoc_rel {Γ Δ : Ctx} {H : HTy} {h : Thin Γ Δ}
    {off : List ((t : LTy) × t.TDenote C H)} {a : Out C H Γ} {b : Out C H Δ}
    (hr : CWkRel h off (.ok a) (.ok b)) (st : Storage C) (nt : Ledger) (sb : PrimTy.uint.Denote) :
    CWkRel h off (.ok ⟨a.st.havoc st nt sb, a.ext⟩) (.ok ⟨b.st.havoc st nt sb, b.ext⟩) := by
  obtain ⟨d', hd, rfl⟩ := hr
  exact ⟨d', hd, rfl⟩

theorem local_rel {Γ Δ : Ctx} {H : HTy} {h : Thin Γ Δ}
    {off : List ((t : LTy) × t.TDenote C H)} {a : Out C H Γ} {b : Out C H Δ}
    (hr : CWkRel h off (.ok a) (.ok b)) (i : Idx Γ (.val .bool)) (v : Bool) :
    CWkRel h off (.ok ⟨a.st.setLocal i v, a.ext⟩) (.ok ⟨b.st.setLocal (i.wk h) v, b.ext⟩) := by
  obtain ⟨d', hd, rfl⟩ := hr
  refine ⟨d', hd, ?_⟩
  dsimp only [State.setLocal, State.lift, State.withEnv]
  rw [TEnv.set_put h i v a.st.env d']

theorem inv_rel {Γ Δ : Ctx} {H : HTy} {h : Thin Γ Δ}
    {off : List ((t : LTy) × t.TDenote C H)} {a : Out C H Γ} {b : Out C H Δ}
    (hr : CWkRel h off (.ok a) (.ok b)) (J : StateInv C) : J.at a.st ↔ J.at b.st := by
  obtain ⟨d', hd, rfl⟩ := hr
  exact Iff.rfl

theorem transfer_run {Γ Δ : Ctx} (h : Thin Γ Δ) (τ : State C Δ) (r amt : Val C Γ .uint) :
    TWkRel h (TEnv.off h τ.env) (TRun.transfer r amt (τ.thin h))
      (TRun.transfer (r.wk h) (amt.wk h) τ) := by
  have hr := TWkRel.of_eq (TRun.transfer_wk h (τ.thin h) τ.env r amt)
  dsimp only [State.lift, State.thin, State.withEnv] at hr
  rw [TEnv.put_thin h τ.env] at hr
  exact hr

theorem transfer_error {Γ Δ : Ctx} (h : Thin Γ Δ) (τ : State C Δ) (r amt : Val C Γ .uint)
    {err : THalt} (hp : TRun.transfer (r.wk h) (amt.wk h) τ = .error err) :
    TRun.transfer r amt (τ.thin h) = .error err := by
  have hr := transfer_run h τ r amt
  rw [hp] at hr
  cases ha : TRun.transfer r amt (τ.thin h) with
  | error e => rw [ha] at hr; cases hr; rfl
  | ok a => rw [ha] at hr; cases hr

theorem transfer_ok {Γ Δ : Ctx} (h : Thin Γ Δ) (τ : State C Δ) (r amt : Val C Γ .uint)
    {b : Out C τ.H Δ} (hp : TRun.transfer (r.wk h) (amt.wk h) τ = .ok b) :
    ∃ a, TRun.transfer r amt (τ.thin h) = .ok a ∧
      CWkRel h (TEnv.off h τ.env) (.ok a) (.ok b) := by
  have hr := transfer_run h τ r amt
  rw [hp] at hr
  cases ha : TRun.transfer r amt (τ.thin h) with
  | error e => rw [ha] at hr; cases hr
  | ok a => rw [ha] at hr; exact ⟨a, rfl, hr⟩

theorem transfer_unwk {Γ : Ctx} (J : StateInv C) (r amt : Val C Γ .uint) :
    UWkS J (.transfer r amt) := by
  intro Δ h τ o' he
  rcases forks he with hd | ⟨hpay, ⟨e, hp, rfl⟩ | ⟨b, hp, hb⟩⟩
  · exact det_run hd
  · exact ⟨_, .transferHalt hpay (transfer_error h τ r amt hp), rfl⟩
  · obtain ⟨a, ha, hr⟩ := transfer_ok h τ r amt hp
    rcases hb with ⟨hj, rfl⟩ | ⟨st, nt, sb, hj, hk, rfl⟩
    · exact ⟨_, .transferViolated hpay ha (fun hk => hj ((inv_rel hr J).mp hk)), trivial⟩
    · have hr' := havoc_rel hr st nt sb
      exact ⟨_, .transferResume hpay ha ((inv_rel hr J).mpr hj) ((inv_rel hr' J).mpr hk), hr'⟩

theorem send_unwk {Γ : Ctx} (J : StateInv C) (pv : Idx Γ (.val .bool))
    (r amt : Val C Γ .uint) (full : Bool) : UWkS J (.send pv r amt full) := by
  intro Δ h τ o' he
  rcases forks he with hd | ⟨hpay, ⟨e, hp, rfl⟩ | ⟨rfl, hp | ⟨b, hp⟩⟩ | ⟨b, hp, hb⟩⟩
  · exact det_run hd
  · have hs := TRun.send_wk h (τ.thin h) τ.env pv r amt
    dsimp only [State.lift, State.thin, State.withEnv] at hs
    rw [TEnv.put_thin h τ.env, hp] at hs
    change Except.error _ = liftedT h τ.env (TRun.send pv r amt (τ.thin h)) at hs
    cases ha : TRun.send pv r amt (τ.thin h) with
    | error e => rw [ha] at hs; cases hs; exact ⟨_, .sendHalt hpay ha, rfl⟩
    | ok o => rw [ha] at hs; cases hs
  · have hp' := hp
    simp only [TRun.send, val_thin, bind, Except.bind] at hp'
    cases hr : r.evalT (τ.thin h) with
    | error e => rw [hr] at hp'; cases hp'
    | ok addr =>
      rw [hr] at hp'
      cases ha : amt.evalT (τ.thin h) with
      | error e => rw [ha] at hp'; cases hp'
      | ok amount =>
        rw [ha] at hp'
        have hb := congrArg (fun o : Out C τ.H Δ => TEnv.get (C := C) (H := o.st.H) (pv.wk h) o.st.env)
          (Except.ok.inj hp')
        have hc : (τ.thin h).canPay addr amount = false := by
          simpa only [sendT, State.setLocal, State.withEnv, TEnv.get_set] using hb
        refine ⟨_, ExecS.sendRefused hpay ?_, local_rel (thin_self h τ) pv false⟩
        simp only [TRun.send, hr, ha, bind, Except.bind, pure, Except.pure]
        unfold sendT
        rw [hc]
        rfl
  · obtain ⟨a, ha, -⟩ := transfer_ok h τ r amt hp
    exact ⟨_, .sendFailed hpay ha, local_rel (thin_self h τ) pv false⟩
  · obtain ⟨a, ha, hr⟩ := transfer_ok h τ r amt hp
    rcases hb with ⟨hj, rfl⟩ | ⟨st, nt, sb, hj, hk, rfl⟩
    · exact ⟨_, .sendViolated hpay ha (fun hk => hj ((inv_rel hr J).mp hk)), trivial⟩
    · have hr' := havoc_rel hr st nt sb
      exact ⟨_, .sendResume hpay ha ((inv_rel hr J).mpr hj) ((inv_rel hr' J).mpr hk),
        local_rel hr' pv true⟩

theorem ite_unwk {Γ Γ₁ Γ₂ : Ctx} (J : StateInv C) (c : Val C Γ .bool)
    (thn : Prog C Γ Γ₁) (els : Prog C Γ Γ₂) (ht : UWkP J thn) (hels : UWkP J els) :
    UWkS J (.ite c thn els) := by
  intro Δ h τ o' he
  rcases forks he with hd | ⟨e, hc, rfl⟩ | ⟨hc, u', hp, rfl⟩ | ⟨hc, u', hp, rfl⟩
  · exact det_run hd
  · exact ⟨_, .iteHalt ((val_thin h τ c).symm.trans hc), rfl⟩
  · obtain ⟨u, hu, hr⟩ := ht h τ hp
    exact ⟨_, .iteThen ((val_thin h τ c).symm.trans hc) hu, CWkRel.drop (Prog.wk_over thn h) hr⟩
  · obtain ⟨u, hu, hr⟩ := hels h τ hp
    exact ⟨_, .iteElse ((val_thin h τ c).symm.trans hc) hu, CWkRel.drop (Prog.wk_over els h) hr⟩

theorem block_unwk {Γ Γ₁ : Ctx} (J : StateInv C) (body : Prog C Γ Γ₁) (hb : UWkP J body) :
    UWkS J (.block body) := by
  intro Δ h τ o' he
  rcases forks he with hd | ⟨ht, u', hp, rfl⟩
  · exact det_run hd
  · obtain ⟨u, hu, hr⟩ := hb h τ hp
    exact ⟨_, .block ((callsBack_prog body h).symm.trans ht) hu,
      CWkRel.drop (Prog.wk_over body h) hr⟩

theorem callReceiver_unwk {Γ ps Γf : Ctx} {E : Ty} (J : StateInv C) (f : Name)
    (args : Args C Γ ps) (r : Var) (body : Prog C ([.alias (.array E)] ++ ps) Γf)
    (op : ReceiverOp C Γ E) : UWkS J (.callReceiver f args r body op) := by
  intro Δ h τ o' he
  rcases forks he with hd | ⟨u', hc, rfl⟩
  · exact det_run hd
  · obtain ⟨u, hu, hr⟩ := call_unwk J f args (.storage _ r) body h τ hc
    exact ⟨_, .callReceiver hu, receiverOp_wk h op hr⟩

/-- Every weakened callback run of `f().push(i++)` projects to the original caller. -/
theorem callReceiverPush_unwk {Γ ps Γf Γv : Ctx} {E : Ty} (J : StateInv C) (f : Name)
    (args : Args C Γ ps) (r : Var) (body : Prog C ([.alias (.array E)] ++ ps) Γf)
    (code : Prog C Γ Γv) (value : Src C Γv E) (hb : UWkP J code) :
    UWkS J (.callReceiverPush f args r body code value) := by
  intro Δ h τ o' he
  rcases forks he with hd | ⟨v', hc, hv'⟩
  · exact det_run hd
  obtain ⟨v, hv, hr⟩ := call_unwk J f args (.storage _ r) body h τ hc
  rcases hv' with ⟨a, ref, u, rfl, hp, hu, rfl⟩ | ⟨a, rfl, hp, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨b, d', rfl, hd, rfl⟩ := CWkRel.of_ok hr
    obtain ⟨u', hu', hr'⟩ := hb h _ hu
    dsimp only [State.drop, State.thin, State.lift, State.withEnv, Stmt.wk, CallRet.wk,
      TEnv.drop, TEnv.put] at hu' hr'
    rw [TEnv.thin_put h b.st.env.2 d'.2] at hu'
    rw [TEnv.off_put h b.st.env.2 d'.2] at hr'
    exact ⟨_, .callReceiverPush hv hp hu', CWkRel.cat b d' hd (pushPrefix_wk code value ref h hr')⟩
  · obtain ⟨b, d', rfl, hd, rfl⟩ := CWkRel.of_ok hr
    exact ⟨_, .callReceiverPushUnset hv hp, rfl⟩
  · exact ⟨_, .callReceiverPushHalt (CWkRel.of_halt hr ▸ hv), rfl⟩
  · exact ⟨_, .callReceiverPushViolated (CWkRel.of_violated hr ▸ hv), trivial⟩

theorem thin_keepAll {Γ Δ : Ctx} {H : HTy} (h : Thin Γ Δ) :
    (ρ : Ctx) → (r : TEnv C H ρ) → (d : TEnv C H Δ) →
      TEnv.thin (Thin.keepAll ρ h) (TEnv.append ρ r d) = TEnv.append ρ r (TEnv.thin h d)
  | [], r, d => rfl
  | t :: ρ, r, d => by
    change (r.1, TEnv.thin (Thin.keepAll ρ h) (TEnv.append ρ r.2 d)) =
      (r.1, TEnv.append ρ r.2 (TEnv.thin h d))
    rw [thin_keepAll h ρ r.2 d]

theorem tryCall_unwk {Γ ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} (J : StateInv C) (call : ExtCall C Γ)
    (rets : Binders ρ) (ok : Prog C (ρ ++ Γ) Γ₁) (err : Prog C Γ Γ₂) (code : CodeBinder κ)
    (pnc : Prog C (κ ++ Γ) Γ₃) (other : Prog C Γ Γ₄) (sargs : Args C Γ ps)
    (sbody : Prog C (ρ ++ ps) Γf) (self : Bool)
    (hok : UWkP J ok) (herr : UWkP J err) (hpnc : UWkP J pnc) (hoth : UWkP J other) :
    UWkS J (.tryCall call rets ok err code pnc other sargs sbody self) := by
  intro Δ h τ o' he
  have ha : (call.wk h).addr.evalT τ = call.addr.evalT (τ.thin h) := by
    simpa only [State.lift_thin] using Simple.evalT_wk h (τ.thin h) τ.env call.addr
  have hrun {e : THalt} (hc : ExecS J τ (.call call.fn (sargs.wk h) (.rets rets.toRet) sbody)
      (.halt e)) : ExecS J (τ.thin h) (.call call.fn sargs (.rets rets.toRet) sbody) (.halt e) :=
    let ⟨_, hv, hr⟩ := call_unwk J call.fn sargs (.rets rets.toRet) sbody h τ hc
    CWkRel.of_halt hr ▸ hv
  rcases forks he with hd | rfl | ⟨vs, e, hd, rfl⟩ | ⟨hj, rfl⟩ |
    ⟨st, nt, sb, vs, rest, r, u', hj, hk, hd, hp, hg, rfl⟩ | ⟨u', hp, rfl, hs⟩ |
    ⟨v, u', hp, rfl, hs⟩ | ⟨u', hp, rfl, hs⟩ | ⟨⟨rfl, hz, hs⟩, hr⟩
  · exact det_run hd
  · exact ⟨_, .tryRevert, rfl⟩
  · exact ⟨_, .tryDecode hd, rfl⟩
  · exact ⟨_, .tryViolated (fun hk => hj ((at_thin J h τ).mp hk)), trivial⟩
  · obtain ⟨u, hu, hr⟩ := hok (Thin.keepAll ρ h)
      ((τ.havoc st nt sb).withEnv (TEnv.append ρ r τ.env)) hp
    dsimp only [State.thin, State.withEnv, State.havoc] at hu
    rw [thin_keepAll h ρ r τ.env] at hu
    exact ⟨_, .tryOk (J := J) (st := st) (nt := nt) (sb := sb) (vs := vs) (rest := rest)
      ((at_thin J h τ).mpr hj) ((at_thin J h (τ.havoc st nt sb)).mpr hk) hd hu (ha ▸ hg),
      CWkRel.drop ((Thin.Over.append h ρ).trans (Prog.wk_over ok (Thin.keepAll ρ h)))
        (TEnv.off_keepAll h ρ r τ.env ▸ hr)⟩
  · obtain ⟨u, hu, hr⟩ := herr h τ hp
    refine ⟨_, ?_, CWkRel.drop (Prog.wk_over err h) hr⟩
    rcases hs with hs | ⟨⟨rfl, hz, hs⟩, d, hc⟩
    · exact .tryError (ha ▸ hs) hu
    · exact .trySelfError (ha ▸ hz) (ha ▸ hs) (hrun hc) hu
  · obtain ⟨u, hu, hr⟩ := hpnc (Thin.keepAll κ h)
      (τ.withEnv (TEnv.append κ (code.decodeT v) τ.env)) hp
    dsimp only [State.thin, State.withEnv] at hu
    rw [thin_keepAll h κ (code.decodeT v) τ.env] at hu
    refine ⟨_, ?_, CWkRel.drop ((Thin.Over.append h κ).trans
      (Prog.wk_over pnc (Thin.keepAll κ h))) (TEnv.off_keepAll h κ (code.decodeT v) τ.env ▸ hr)⟩
    rcases hs with hs | ⟨⟨rfl, hz, hs⟩, e, hc, he⟩
    · exact .tryPanic (v := v) (ha ▸ hs) hu
    · exact .trySelfPanic (v := v) (ha ▸ hz) (ha ▸ hs) (hrun hc) he hu
  · obtain ⟨u, hu, hr⟩ := hoth h τ hp
    refine ⟨_, ?_, CWkRel.drop (Prog.wk_over other h) hr⟩
    rcases hs with hs | ⟨⟨rfl, hz, hs⟩, e, hc, he⟩
    · exact .tryOther (ha ▸ hs) hu
    · exact .trySelfOther (ha ▸ hz) (ha ▸ hs) (hrun hc) he hu
  · rw [ha] at hz hs
    rcases hr with ⟨b, u', hc, hp, rfl⟩ | ⟨e, hc, h1, h2, h3, rfl⟩ | ⟨hc, rfl⟩
    · obtain ⟨v, hv, hr⟩ := call_unwk J call.fn sargs (.rets rets.toRet) sbody h τ hc
      obtain ⟨a, d', rfl, hd, rfl⟩ := CWkRel.of_ok (h := Thin.keepAll ρ h) hr
      obtain ⟨u, hu, hr'⟩ := hok (Thin.keepAll ρ h) _ hp
      dsimp only [State.thin, State.lift, State.withEnv] at hu hr'
      rw [TEnv.thin_put] at hu
      rw [TEnv.off_put] at hr'
      refine ⟨_, .trySelfOk hz hs hv hu, ?_⟩
      rw [COut.map_dropCat, COut.map_dropCat]
      exact CWkRel.cat a d' hd (CWkRel.drop ((Thin.Over.append h ρ).trans
        (Prog.wk_over ok (Thin.keepAll ρ h))) hr')
    · exact ⟨_, .trySelfHalt hz hs (hrun hc) h1 h2 h3, rfl⟩
    · obtain ⟨v, hv, hr⟩ := call_unwk J call.fn sargs (.rets rets.toRet) sbody h τ hc
      exact ⟨_, .trySelfViolated hz hs (CWkRel.of_violated hr ▸ hv), trivial⟩

/-- A `catch` clause binding the data, unweakened: the same bytes allocated
(`TRun.litBytesT_wk`), its body unweakened under the bound local. -/
theorem catchData_unwk {Γ ρ ps Γf Γ₁ : Ctx} (J : StateInv C) (call : ExtCall C Γ)
    (rets : Binders ρ) (sargs : Args C Γ ps) (sbody : Prog C (ρ ++ ps) Γf) (self : Bool)
    (kind : CatchKind) (x : Var) (body : Prog C (.mem bytesR :: Γ) Γ₁) (hb : UWkP J body) :
    UWkS J (.catchData call rets sargs sbody self kind x body) := by
  intro Δ h τ o' he
  rcases forks he with hd | ⟨hc, hb'⟩
  · exact det_run hd
  replace hc : (Prog.callsBack J.pay sbody || (body.wk (.keep h)).2.2.callsBack J.pay) = true := hc
  rw [callsBack_prog body (.keep h)] at hc
  rcases hb' with ⟨e, hne, rfl⟩ | ⟨bs, b, u', hl, hp, rfl⟩
  · exact ⟨_, .catchDataHalt hc hne, rfl⟩
  · have hw := TRun.litBytesT_wk (k := TRun.nil) (k' := TRun.nil) (h₁ := .keep h) h
      (fun a d' => ⟨d', (offWk_self _ _).symm, rfl⟩) (τ.thin h) τ.env bs
    dsimp only [State.lift, State.thin, State.withEnv] at hw
    rw [TEnv.put_thin h τ.env] at hw
    change TWkRel _ _ (TRun.litBytesT bs TRun.nil (τ.thin h)) (TRun.litBytesT bs TRun.nil τ) at hw
    rw [hl] at hw
    revert hw
    cases hl' : TRun.litBytesT bs TRun.nil (τ.thin h) with
    | error => exact False.elim
    | ok a =>
      rintro ⟨d', hd, he1⟩
      cases he1
      obtain ⟨u, hu, hr⟩ := hb (.keep h) _ hp
      dsimp only [State.thin, State.lift, State.withEnv] at hu hr
      rw [TEnv.thin_put] at hu
      rw [TEnv.off_put] at hr
      refine ⟨_, .catchDataBody hc hl' hu, ?_⟩
      rw [COut.map_dropCat, COut.map_dropCat]
      exact CWkRel.cat a d' hd (CWkRel.drop (Thin.Over.trans (.push (.refl h))
        (Prog.wk_over body (.keep h))) hr)

theorem cons_cases {Γ Γ₁ Γ₂ : Ctx} (J : StateInv C) (σ : State C Γ)
    (s : Stmt C Γ Γ₁) (P : Prog C Γ₁ Γ₂) {o : COut C σ.H Γ₂}
    (he : ExecP J σ (.cons s P) o) :
    (∃ a b, ExecS J σ s (.ok a) ∧ ExecP J a.st P b ∧ o = b.map (Out.cat a)) ∨
      (∃ err, ExecS J σ s (.halt err) ∧ o = .halt err) ∨
        (ExecS J σ s .violated ∧ o = .violated) := by
  cases he with
  | cons hs hp => exact .inl ⟨_, _, hs, hp, rfl⟩
  | halt hs => exact .inr (.inl ⟨_, hs, rfl⟩)
  | violated hs => exact .inr (.inr ⟨hs, rfl⟩)

mutual

theorem stmt_unwk (J : StateInv C) : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → UWkS J s
  | _, _, .ite c thn els => ite_unwk J c thn els (prog_unwk J thn) (prog_unwk J els)
  | _, _, .block body => block_unwk J body (prog_unwk J body)
  | _, _, .loop a c body => loop_unwk J a c body (prog_unwk J body)
  | _, _, .transfer r a => transfer_unwk J r a
  | _, _, .send pv r a g => send_unwk J pv r a g
  | _, _, .call f args ret body => call_unwk J f args ret body
  | _, _, .callRec f dd args ret body => callRec_unwk J f dd args ret body
  | _, _, .callReceiver f args r body op => callReceiver_unwk J f args r body op
  | _, _, .callReceiverPush f args r body code value =>
    callReceiverPush_unwk J f args r body code value (prog_unwk J code)
  | _, _, .tryCall call rets ok err code pnc other sargs sbody self =>
    tryCall_unwk J call rets ok err code pnc other sargs sbody self
      (prog_unwk J ok) (prog_unwk J err) (prog_unwk J pnc) (prog_unwk J other)
  | _, _, .catchData call rets sargs sbody self kind x body =>
    catchData_unwk J call rets sargs sbody self kind x body (prog_unwk J body)
  | _, _, .assign .. | _, _, .rebind .. | _, _, .assignLocal ..
  | _, _, .declLocal .. | _, _, .declStorage ..
  | _, _, .opAssign .. | _, _, .incDec ..
  | _, _, .assignIncDec .. | _, _, .assignLocalPush ..
  | _, _, .pushOpAssign .. | _, _, .pushIncDec ..
  | _, _, .push .. | _, _, .pop ..
  | _, _, .declMem .. | _, _, .rebindMem ..
  | _, _, .assignFromMem .. | _, _, .assignMem ..
  | _, _, .delete .. | _, _, .deleteMem .. | _, _, .assignNew ..
  | _, _, .require .. | _, _, .assert .. | _, _, .revert | _, _, .assumeFalse
  | _, _, .revertData .. => leaf_unwk J _ rfl

theorem prog_unwk (J : StateInv C) : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → UWkP J P
  | _, _, .nil => by
    intro h τ o' he
    cases he
    exact ⟨_, .nil, thin_self h τ⟩
  | _, _, .cons s P => by
    intro h τ o' he
    change ExecP J τ (.cons (s.wk h).2.2 (P.wk (s.wk h).2.1).2.2) o' at he
    rcases cons_cases J τ _ _ he with ⟨a', b', hs, hp, rfl⟩ | ⟨err, hs, rfl⟩ | ⟨hs, rfl⟩
    · obtain ⟨a, ha, hra⟩ := stmt_unwk J s h τ hs
      cases a with
      | halt _ => cases hra
      | violated => cases hra
      | ok a =>
        obtain ⟨d', hd, rfl⟩ := hra
        obtain ⟨u, hu, hr⟩ := prog_unwk J P (s.wk h).2.1 (a.st.lift (s.wk h).2.1 d') hp
        dsimp only [State.thin, State.lift, State.withEnv] at hu hr
        rw [TEnv.thin_put (s.wk h).2.1 a.st.env d'] at hu
        rw [TEnv.off_put (s.wk h).2.1 a.st.env d'] at hr
        exact ⟨_, ExecP.cons ha hu, CWkRel.cat a d' hd hr⟩
    · obtain ⟨u, hu, hr⟩ := stmt_unwk J s h τ hs
      cases u with
      | ok _ => cases hr
      | violated => cases hr
      | halt e => cases hr; exact ⟨_, .halt hu, rfl⟩
    · obtain ⟨u, hu, hr⟩ := stmt_unwk J s h τ hs
      cases u with
      | ok _ => cases hr
      | halt _ => cases hr
      | violated => exact ⟨_, .violated hu, trivial⟩

end

theorem _root_.Solidity.CallbackWk.CWkRel.right_unique {Γ Δ : Ctx} {H : HTy}
    {h : Thin Γ Δ} {off : List ((t : LTy) × t.TDenote C H)}
    {o : COut C H Γ} {u v : COut C H Δ}
    (hu : CWkRel h off o u) (hv : CWkRel h off o v) : u = v := by
  cases o <;> cases u <;> cases v
  all_goals first | exact False.elim hu | exact False.elim hv | skip
  case halt.halt.halt => exact congrArg COut.halt (hu.symm.trans hv)
  case violated.violated.violated => rfl
  case ok.ok.ok a b c =>
    obtain ⟨d, hd, rfl⟩ := hu
    obtain ⟨d', hd', rfl⟩ := hv
    congr 2
    exact State.lift_congr h a.st (hd.trans hd'.symm)

theorem _root_.Solidity.Stmt.exec_unwk {Γ Γ' Δ : Ctx} (J : StateInv C) (s : Stmt C Γ Γ')
    (h : Thin Γ Δ) (σ : State C Γ) (d : TEnv C σ.H Δ)
    {o' : COut C σ.H (s.wk h).1} (he : ExecS J (σ.lift h d) (s.wk h).2.2 o') :
    ∃ o, ExecS J σ s o ∧ CWkRel (s.wk h).2.1 (TEnv.off h d) o o' := by
  obtain ⟨o, ho, hr⟩ := stmt_unwk J s h (σ.lift h d) he
  dsimp only [State.thin, State.lift, State.withEnv] at ho hr
  rw [TEnv.thin_put h σ.env d] at ho
  exact ⟨o, ho, (TEnv.off_put h σ.env d) ▸ hr⟩

theorem _root_.Solidity.Prog.exec_unwk {Γ Γ' Δ : Ctx} (J : StateInv C) (P : Prog C Γ Γ')
    (h : Thin Γ Δ) (σ : State C Γ) (d : TEnv C σ.H Δ)
    {o' : COut C σ.H (P.wk h).1} (he : ExecP J (σ.lift h d) (P.wk h).2.2 o') :
    ∃ o, ExecP J σ P o ∧ CWkRel (P.wk h).2.1 (TEnv.off h d) o o' := by
  obtain ⟨o, ho, hr⟩ := prog_unwk J P h (σ.lift h d) he
  dsimp only [State.thin, State.lift, State.withEnv] at ho hr
  rw [TEnv.thin_put h σ.env d] at ho
  exact ⟨o, ho, (TEnv.off_put h σ.env d) ▸ hr⟩

theorem _root_.Solidity.Stmt.exec_wk_iff {Γ Γ' Δ : Ctx} (J : StateInv C) (s : Stmt C Γ Γ')
    (h : Thin Γ Δ) (σ : State C Γ) (d : TEnv C σ.H Δ)
    {o' : COut C σ.H (s.wk h).1} :
    ExecS J (σ.lift h d) (s.wk h).2.2 o' ↔
      ∃ o, ExecS J σ s o ∧ CWkRel (s.wk h).2.1 (TEnv.off h d) o o' :=
  ⟨Stmt.exec_unwk J s h σ d, fun ⟨_, ho, hr⟩ =>
    let ⟨_, hu, hru⟩ := Stmt.exec_wk J s h σ d ho
    (hr.right_unique hru).symm ▸ hu⟩

theorem _root_.Solidity.Prog.exec_wk_iff {Γ Γ' Δ : Ctx} (J : StateInv C) (P : Prog C Γ Γ')
    (h : Thin Γ Δ) (σ : State C Γ) (d : TEnv C σ.H Δ)
    {o' : COut C σ.H (P.wk h).1} :
    ExecP J (σ.lift h d) (P.wk h).2.2 o' ↔
      ∃ o, ExecP J σ P o ∧ CWkRel (P.wk h).2.1 (TEnv.off h d) o o' :=
  ⟨Prog.exec_unwk J P h σ d, fun ⟨_, ho, hr⟩ =>
    let ⟨_, hu, hru⟩ := Prog.exec_wk J P h σ d ho
    (hr.right_unique hru).symm ▸ hu⟩

/-- Recover a callback execution after removing a fresh storage alias. -/
theorem _root_.Solidity.Prog.exec_withoutAlias {Γ Γ' : Ctx} {R : RefTy} (J : StateInv C)
    (P : Prog C Γ Γ') (σ : State C Γ) (p : Option (SRef C (.ref R)))
    {o' : COut C σ.H (P.wk (.drop (t := .alias R) .refl)).1}
    (he : ExecP J (σ.push (t := .alias R) p) (P.wk (.drop .refl)).2.2 o') :
    ∃ o, ExecP J σ P o ∧
      o'.map (Out.drop (P.wk (.drop .refl)).2.2.ext) =
        (o.map (Out.drop P.ext)).map (fun x => ⟨x.st.push (t := .alias R) p, x.ext⟩) := by
  obtain ⟨o, ho, hr⟩ := Prog.exec_unwk J P (.drop (t := .alias R) .refl) σ (p, σ.env) he
  refine ⟨o, ho, ?_⟩
  simpa only [Out.lift, State.lift, State.push, TEnv.put, TEnv.wk, LTy.TDenote.wk] using
    (CWkRel.drop (Prog.wk_over P (.drop .refl)) hr).eq_lifted

end Solidity.CallbackUnwk
