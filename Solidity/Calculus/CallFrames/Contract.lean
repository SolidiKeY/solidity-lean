import Solidity.Calculus.CallFrames.Sound
import Solidity.Calculus.FunContract

/-!
# A call by its callee's contract and frame

`useContract` (`Calculus/FunContract.lean`) forgets the whole storage past a
`nonpayable` callee (`{havoc}`).  `useContractFrame` keeps what the callee's
`assignable` set leaves alone: the callee is checked against it (`assigns`,
by `rfl`), and "post" assumes, beside `ensures`, any frame fact `F`.

```
  "pre":   Γ ⟹ [ params := args ] requires
  "post":  Γ ⟹ [ params := args ] {old := storage ‖ oldNet := net} {havoc}
             (F → ∀ T r. (ensures → [ res = r; ..ω ] φ))
  ───────────────────────────────────────────────────────────────────────────
           Γ ⟹ [ f(args); ..ω ] φ            f assignable A
```

KeY's `useOperationContract` anonymises the heap at the assignable set only
(`heap := anon(heap, A, anonHeap)`) and reads it by `selectOfAnon`: a
location outside `A` is where it was.  `F` is that reading, stated at the
locations the caller names, `find(storage, balances[c]) = find(old,
balances[c])` with `c` not a key of `A` (`Calculus/CallFrames/Keep.lean`).

**A frame fact** (`FrameFact`) is a formula of the caller's locals, the
parameters and the snapshots, true in every state where the storage is framed
by `A` and the ledger and the balance are the ones the call was entered with.
The rule takes any of them, so it keeps every fact outside the frame:
`useContractKeep` is the instance that carries a formula `ψ` of the caller
over the call.

The callee is `nonpayable` (a `pure` or `view` one keeps the storage by
`useContract`), and returns no memory: the check refuses memory statements.
The cases by what the call leaves repeat those of `FunContract.lean`, which
have no frame fact to assume.
-/

namespace Solidity.CallFrames

variable {C : Contract}

section Rule

variable {Γ ps rs Γ' Γf Γ₂ Γ₀ : Ctx}

/-- `F` is true past a call from `σ` framed by `A`: the storage framed, the
ledger and the balance the same, the parameters at the arguments' values and
the snapshots taken. -/
def FrameFactAt (A : LocSet C ps) (args : Args C Γ ps) (F : Fml C (Olds ++ (ps ++ Γ)))
    (σ : State C Γ) : Prop :=
  ∀ (a : TEnv C σ.H ps), args.evalT σ = .ok a → ∀ st : Storage C,
    FramedBy (A.shapes (σ.withEnv a)) σ.storage st →
    holds ((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st σ.net σ.selfBalance) F

/-- `F` is true past every call framed by `A`. -/
def FrameFact (A : LocSet C ps) (args : Args C Γ ps) (F : Fml C (Olds ++ (ps ++ Γ))) : Prop :=
  ∀ σ : State C Γ, FrameFactAt A args F σ

/-- **"post" with a frame**: `Fml.callPost` of a `nonpayable` callee, the
frame fact `F` assumed past `{havoc}`. -/
def Fml.callPostF (F : Fml C (Olds ++ (ps ++ Γ))) (args : Args C Γ ps) {rs Γ' : Ctx}
    (ret : CallRet Γ rs Γ') (ens : Fml C (rs ++ (Olds ++ ps))) (ω : Prog C Γ' Γ₂)
    (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀) (m : Modality := .box) : Fml C Γ :=
  .modal m (args.declsThen .nil) .nil
    (.upd .box snapOld (.havoc (.imp F (Fml.callResult ret ens ω κ φ m))))

end Rule

section Sound

variable {Γ ps rs Γ' Γf Γ₂ Γ₀ : Ctx} {m : Modality}

/-- A call by its contract and frame, up to what it leaves (`holds_call_of`):
the frame fact holds of the callee's last storage, the callee being checked
against `A` (`assigns_sound`). -/
theorem holds_callFrame_of {f : Name} {args : Args C Γ ps}
    {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {ω : Prog C Γ' Γ₂}
    {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps} {ens : Fml C (rs ++ (Olds ++ ps))}
    (hc : FunContract ret body req ens m) (hμ : Prog.within .nonpayable body = true)
    {σ : State C Γ} {A : LocSet C ps} {F : Fml C (Olds ++ (ps ++ Γ))}
    (hA : assigns A body = true) (hm : ret.noMem = true) (hF : FrameFactAt A args F σ)
    (hpre : holds σ (Fml.callPre args req m))
    (hpost : holds σ (Fml.callPostF F args ret ens ω κ φ m))
    (k : ∀ (a : TEnv C σ.H ps), args.evalT σ = .ok a →
      ∀ (o : Out C (ret.enterT (σ.withEnv a)).st.H Γf),
      holds (State.withOlds rs (σ.withEnv a).net (σ.withEnv a).storage
        (State.drop body.ext o.st)) ens →
      TGFrame .nonpayable (ret.enterT (σ.withEnv a)).st o.st →
      TLocAgree 0 (Prog.writesAt 0 body) (ret.enterT (σ.withEnv a)).st.env
        (TEnv.drop body.ext o.st.env) →
      holds ((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc o.st.storage o.st.net o.st.selfBalance)
        (Fml.callResult ret ens ω κ φ m) →
      m.afterRunTR (fun x => holds x φ)
        ((Prog.runSt (o.st.withEnv (ret.leaveT
          (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans o.ext) Γ σ.env)
          (TEnv.take rs (TEnv.drop body.ext o.st.env)))) ω).bind
            fun x => Frames.runSt x κ)) :
    holds σ (.modal m (.cons (.call f args ret body) ω) κ φ) := by
  obtain ⟨hpe, hpa⟩ := holds_callPre hpre
  rw [holds_modal_iff, Prog.runSt_cons]
  show m.afterRunTR _ ((((TRun.call args ret body.ext body.runR σ).map
    (·.st)).bind _).bind _)
  rw [TRun.call_eq]
  cases hE : args.evalT σ with
  | error e => exact ⟨(hpe e hE).1, fun hp => (hpe e hE).2 (by cases hp; rfl)⟩
  | ok a =>
    have hct := hc _ (hpa a hE)
    show m.afterRunTR _ (((Except.map (·.st) (TRun.callFrom ret body.ext
      body.runR σ (ret.enterT (σ.withEnv a)))).bind _).bind _)
    unfold TRun.callFrom
    cases hB : body.runR (ret.enterT (σ.withEnv a)).st with
    | error e =>
      rw [show Prog.run _ body = body.runR _ from rfl, hB] at hct
      exact ⟨hct.1, fun hp => hct.2 (by cases hp; rfl)⟩
    | ok o =>
      rw [show Prog.run _ body = body.runR _ from rfl, hB] at hct
      obtain ⟨hg, hag⟩ := Prog.run_frame body hμ 0 hB
      have hk := assigns_sound hA hm (σ.withEnv a) hB
      have hX := holds_snapOld ((holds_declsThen hpost).2 a hE) o.st.storage o.st.net
        o.st.selfBalance
      refine k a hE o hct.1 hg hag (hX ?_)
      rw [show o.st.net = σ.net from hk.net, show o.st.selfBalance = σ.selfBalance from
        hk.selfBalance]
      exact hF a hE _ hk.storage

/-- A call by its contract and frame, no result. -/
theorem holds_callFrameNone {f : Name} {args : Args C Γ ps}
    {body : Prog C ([] ++ ps) Γf} {ω : Prog C Γ Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀}
    {req : Fml C ps} {ens : Fml C ([] ++ (Olds ++ ps))}
    (hc : FunContract (CallRet.none (Γ := Γ)) body req ens m) (hμ : Prog.within .nonpayable body = true)
    (hw : writesRets 0 body = true) {σ : State C Γ} {A : LocSet C ps}
    {F : Fml C (Olds ++ (ps ++ Γ))} (hA : assigns A body = true) (hF : FrameFactAt A args F σ)
    (hpre : holds σ (Fml.callPre args req m))
    (hpost : holds σ (Fml.callPostF F args .none ens ω κ φ m)) :
    holds σ (.modal m (.cons (.call f args .none body) ω) κ φ) := by
  refine holds_callFrame_of hc hμ hA rfl hF hpre hpost fun a hA o hens hg hag hX => ?_
  obtain ⟨⟨st, H', heap, env, net, sb, tx⟩, ext⟩ := o
  obtain ⟨hH, hheap, hsb, htx, -⟩ := hg
  dsimp only [CallRet.enterT, State.withEnv] at hH hheap hsb htx hag hens
  dsimp only at hX
  subst hH
  cases hheap
  -- the parameters keep the arguments' values
  have hps : TEnv.drop body.ext env = a :=
    TLocAgree.drop_eq (ρ := []) hag hw
  have hens' : holds ((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb)
      (ens.wkD (Thin.atop (Olds ++ ps) Γ)) := by
    apply holds_wkD
    have hst : (State.drop body.ext ⟨st, σ.H, σ.heap, env, net, sb, tx⟩).withOlds []
        σ.net σ.storage = State.thin (Thin.atop (Olds ++ ps) Γ)
          ((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb) := by
      refine State.ext' rfl rfl HEq.rfl (heq_of_eq ?_) rfl rfl htx
      show TEnv.olds σ.net σ.storage (TEnv.drop body.ext env) =
        TEnv.olds σ.net σ.storage (TEnv.thin (Thin.atop ps Γ) (TEnv.append ps a σ.env))
      rw [TEnv.thin_atop_append, hps]
    exact hst ▸ hens
  have hM := hX hens'
  rw [holds_modal_iff] at hM
  dsimp only [bind, Except.bind, Except.map, pure, Except.pure]
  rw [TEnv.wk_self]
  have hT : State.drop (Ext.append Γ (Olds ++ ps))
      ((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb) =
      (⟨st, σ.H, σ.heap, env, net, sb, tx⟩ : State C Γf).withEnv
        (CallRet.leaveT σ.env (CallRet.none (Γ := Γ))
          (TEnv.take [] (TEnv.drop body.ext env))) :=
    State.ext' rfl rfl HEq.rfl (heq_of_eq (TEnv.drop_append ps a σ.env)) rfl rfl
      htx.symm
  simp only [Prog.runSt_nil, Except.bind, Frames.runSt_pop, Frames.runSt_seq, hT] at hM
  exact hM

/-- A call by its contract and frame, one result. -/
theorem holds_callFrameVal {f : Name} {args : Args C Γ ps} {p : PrimTy} {r : Var}
    {res : Option (Idx Γ (.val p))} {body : Prog C ([.val p] ++ ps) Γf} {ω : Prog C Γ Γ₂}
    {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps} {ens : Fml C ([.val p] ++ (Olds ++ ps))}
    (hc : FunContract (.val p r res) body req ens m) (hμ : Prog.within .nonpayable body = true)
    (hw : writesRets 1 body = true) {σ : State C Γ} {A : LocSet C ps}
    {F : Fml C (Olds ++ (ps ++ Γ))} (hA : assigns A body = true) (hF : FrameFactAt A args F σ)
    (hpre : holds σ (Fml.callPre args req m))
    (hpost : holds σ (Fml.callPostF F args (.val p r res) ens ω κ φ m)) :
    holds σ (.modal m (.cons (.call f args (.val p r res) body) ω) κ φ) := by
  refine holds_callFrame_of hc hμ hA rfl hF hpre hpost fun a hA o hens hg hag hX => ?_
  obtain ⟨⟨st, H', heap, env, net, sb, tx⟩, ext⟩ := o
  obtain ⟨hH, hheap, hsb, htx, -⟩ := hg
  dsimp only [CallRet.enterT, State.push, State.withEnv] at hH hheap hsb htx hag hens
  dsimp only at hX
  subst hH
  cases hheap
  -- the parameters keep the arguments' values
  have hps : (TEnv.drop body.ext env).2 = a :=
    TLocAgree.drop_eq (ρ := [.val p]) (e := (PrimTy.dflt p, a)) hag hw
  have hens' : holds (((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).push
      (t := .val p) (TEnv.drop body.ext env).1)
      (ens.wkD (Thin.atop (.val p :: (Olds ++ ps)) Γ)) := by
    apply holds_wkD
    have hst : (State.drop body.ext ⟨st, σ.H, σ.heap, env, net, sb, tx⟩).withOlds [.val p]
        σ.net σ.storage = State.thin (Thin.atop (.val p :: (Olds ++ ps)) Γ)
          (((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).push (t := .val p)
            (TEnv.drop body.ext env).1) := by
      refine State.ext' rfl rfl HEq.rfl (heq_of_eq ?_) rfl rfl htx
      show ((TEnv.drop body.ext env).1, TEnv.olds σ.net σ.storage (TEnv.drop body.ext env).2) =
        ((TEnv.drop body.ext env).1, TEnv.olds σ.net σ.storage
          (TEnv.thin (Thin.atop ps Γ) (TEnv.append ps a σ.env)))
      rw [TEnv.thin_atop_append, hps]
    exact hst ▸ hens
  have hM := hX (TEnv.drop body.ext env).1 hens'
  rw [holds_modal_iff] at hM
  dsimp only [bind, Except.bind, Except.map, pure, Except.pure]
  rw [TEnv.wk_self]
  cases res with
  | none =>
    have hT : State.drop (Ext.append Γ (.val p :: (Olds ++ ps)))
        (((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).push (t := .val p)
          (TEnv.drop body.ext env).1) =
        (⟨st, σ.H, σ.heap, env, net, sb, tx⟩ : State C Γf).withEnv
          (CallRet.leaveT σ.env (CallRet.val p r Option.none)
            (TEnv.take [LTy.val p] (TEnv.drop body.ext env))) :=
      State.ext' rfl rfl HEq.rfl (heq_of_eq (TEnv.drop_append ps a σ.env)) rfl rfl
        htx.symm
    simp only [CallRet.resultC, Prog.runSt_nil, Except.bind, Frames.runSt_pop,
      Frames.runSt_seq, hT] at hM
    exact hM
  | some j =>
    have hT : State.drop (Ext.append Γ (.val p :: (Olds ++ ps)))
        ((((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).push (t := .val p)
          (TEnv.drop body.ext env).1).setLocal (j.under (Olds ++ ps)).there
            (TEnv.drop body.ext env).1) =
        (⟨st, σ.H, σ.heap, env, net, sb, tx⟩ : State C Γf).withEnv
          (CallRet.leaveT σ.env (CallRet.val p r (some j))
            (TEnv.take [LTy.val p] (TEnv.drop body.ext env))) := by
      refine State.ext' rfl rfl HEq.rfl (heq_of_eq ?_) rfl rfl htx.symm
      show TEnv.drop (Ext.append Γ (.val p :: (Olds ++ ps)))
        (TEnv.set (j.under (.val p :: (Olds ++ ps))) _ _) = _
      rw [TEnv.drop_set_under]
      show TEnv.set j _ (TEnv.drop (Ext.append Γ ps) (TEnv.append ps a σ.env)) = _
      rw [TEnv.drop_append]
      rfl
    have hs : Prog.runSt (((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).push
        (t := .val p) (TEnv.drop body.ext env).1) (CallRet.resultC (Olds ++ ps) (some j)) =
        .ok ((((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).push (t := .val p)
          (TEnv.drop body.ext env).1).setLocal (j.under (Olds ++ ps)).there
            (TEnv.drop body.ext env).1) := rfl
    simp only [hs, Except.bind, Frames.runSt_pop, Frames.runSt_seq, hT] at hM
    exact hM

/-- A call by its contract and frame, several results. -/
theorem holds_callFrameRets {f : Name} {args : Args C Γ ps} {bs : RetBinders rs}
    {body : Prog C (rs ++ ps) Γf} {ω : Prog C (rs ++ Γ) Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀}
    {req : Fml C ps} {ens : Fml C (rs ++ (Olds ++ ps))}
    (hc : FunContract (CallRet.rets (Γ := Γ) bs) body req ens m) (hμ : Prog.within .nonpayable body = true)
    (hw : writesRets rs.length body = true) (hb : bs.noMem = true) {σ : State C Γ} {A : LocSet C ps}
    {F : Fml C (Olds ++ (ps ++ Γ))} (hA : assigns A body = true) (hF : FrameFactAt A args F σ)
    (hpre : holds σ (Fml.callPre args req m))
    (hpost : holds σ (Fml.callPostF F args (.rets bs) ens ω κ φ m)) :
    holds σ (.modal m (.cons (.call f args (.rets bs) body) ω) κ φ) := by
  obtain ⟨b, rfl⟩ := RetBinders.exists_toRet bs hb
  refine holds_callFrame_of hc hμ hA hb hF hpre hpost fun a hA => ?_
  have hE : (CallRet.rets (Γ := Γ) b.toRet).enterT (σ.withEnv a) =
      ⟨(σ.withEnv a).withEnv (TEnv.append rs b.defaultsT a), List.prefix_refl _⟩ :=
    Binders.enterT_toRet b _
  rw [hE]
  intro o hens hg hag hX
  obtain ⟨⟨st, H', heap, env, net, sb, tx⟩, ext⟩ := o
  obtain ⟨hH, hheap, hsb, htx, -⟩ := hg
  dsimp only [State.withEnv] at hH hheap hsb htx hag hens
  dsimp only at hX
  subst hH
  cases hheap
  have hps : TEnv.drop (Ext.append ps rs) (TEnv.drop body.ext env) = a := by
    rw [TLocAgree.drop_eq hag hw, TEnv.drop_append]
  have hX0 := hX
  simp only [Fml.callResult, Binders.toRet_all] at hX0
  have hX' := holds_binders_all b _ (.imp (ens.wkD (Thin.keepAll rs (Thin.atop (Olds ++ ps) Γ)))
    (.modal m .nil (.drop (Thin.keepAll rs (Thin.ofExt (Ext.append Γ (Olds ++ ps))))
      (.seq ω κ)) φ)) (TEnv.take rs (TEnv.drop body.ext env)) hX0
  have hens' : holds (((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).withEnv
      (TEnv.append rs (TEnv.take rs (TEnv.drop body.ext env))
        ((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).env))
      (ens.wkD (Thin.keepAll rs (Thin.atop (Olds ++ ps) Γ))) := by
    apply holds_wkD
    have hst : (State.drop body.ext ⟨st, σ.H, σ.heap, env, net, sb, tx⟩).withOlds rs
        σ.net σ.storage = State.thin (Thin.keepAll rs (Thin.atop (Olds ++ ps) Γ))
          (((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).withEnv
            (TEnv.append rs (TEnv.take rs (TEnv.drop body.ext env))
              ((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).env)) := by
      refine State.ext' rfl rfl HEq.rfl (heq_of_eq ?_) rfl rfl htx
      show TEnv.append rs (TEnv.take rs (TEnv.drop body.ext env))
          (TEnv.olds σ.net σ.storage (TEnv.drop (Ext.append ps rs) (TEnv.drop body.ext env))) =
        TEnv.thin (Thin.keepAll rs (Thin.atop (Olds ++ ps) Γ))
          (TEnv.append rs (TEnv.take rs (TEnv.drop body.ext env))
            (TEnv.olds σ.net σ.storage (TEnv.append ps a σ.env)))
      rw [TEnv.thin_keepAll, hps]
      show _ = TEnv.append rs _ (TEnv.olds σ.net σ.storage (TEnv.thin (Thin.atop ps Γ)
        (TEnv.append ps a σ.env)))
      rw [TEnv.thin_atop_append]
    exact hst ▸ hens
  have hM := hX' hens'
  rw [holds_modal_iff] at hM
  dsimp only [bind, Except.bind, Except.map, pure, Except.pure]
  rw [TEnv.wk_self]
  have hT : State.thin (Thin.keepAll rs (Thin.ofExt (Ext.append Γ (Olds ++ ps))))
      (((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).withEnv
        (TEnv.append rs (TEnv.take rs (TEnv.drop body.ext env))
          ((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).env)) =
      (⟨st, σ.H, σ.heap, env, net, sb, tx⟩ : State C Γf).withEnv
        (CallRet.leaveT σ.env (CallRet.rets b.toRet)
          (TEnv.take rs (TEnv.drop body.ext env))) := by
    refine State.ext' rfl rfl HEq.rfl (heq_of_eq ?_) rfl rfl htx.symm
    show TEnv.thin (Thin.keepAll rs (Thin.ofExt (Ext.append Γ (Olds ++ ps))))
        (TEnv.append rs _ (TEnv.olds σ.net σ.storage (TEnv.append ps a σ.env))) =
          TEnv.append rs _ σ.env
    rw [TEnv.thin_keepAll, TEnv.thin_ofExt]
    show TEnv.append rs _ (TEnv.drop (Ext.append Γ ps) (TEnv.append ps a σ.env)) = _
    rw [TEnv.drop_append]
  simp only [Prog.runSt_nil, Except.bind, Frames.runSt_drop, Frames.runSt_seq, hT] at hM
  exact hM

/-- A call by its contract and frame, a storage return. -/
theorem holds_callFrameStorage {f : Name} {args : Args C Γ ps}
    {R : RefTy} {r : Var} {body : Prog C ([.alias R] ++ ps) Γf}
    {ω : Prog C (.alias R :: Γ) Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀}
    {req : Fml C ps} {ens : Fml C ([.alias R] ++ (Olds ++ ps))}
    (hc : FunContract (CallRet.storage (Γ := Γ) R r) body req ens m)
    (hμ : Prog.within .nonpayable body = true) (hw : writesRets 1 body = true) {σ : State C Γ} {A : LocSet C ps}
    {F : Fml C (Olds ++ (ps ++ Γ))} (hA : assigns A body = true) (hF : FrameFactAt A args F σ)
    (hpre : holds σ (Fml.callPre args req m))
    (hpost : holds σ (Fml.callPostF F args (.storage R r) ens ω κ φ m)) :
    holds σ (.modal m (.cons (.call f args (.storage R r) body) ω) κ φ) := by
  refine holds_callFrame_of hc hμ hA rfl hF hpre hpost fun a hA o hens hg hag hX => ?_
  obtain ⟨⟨st, H', heap, env, net, sb, tx⟩, ext⟩ := o
  obtain ⟨hH, hheap, hsb, htx, -⟩ := hg
  dsimp only [CallRet.enterT, State.push, State.withEnv] at hH hheap hsb htx hag hens
  dsimp only at hX
  subst hH
  cases hheap
  have hps : (TEnv.drop body.ext env).2 = a :=
    TLocAgree.drop_eq (ρ := [.alias R]) (e := (none, a)) hag hw
  have hst : (State.drop body.ext ⟨st, σ.H, σ.heap, env, net, sb, tx⟩).withOlds [.alias R]
      σ.net σ.storage = State.thin (Thin.atop (.alias R :: (Olds ++ ps)) Γ)
        (((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).push (t := .alias R)
          (TEnv.drop body.ext env).1) := by
    refine State.ext' rfl rfl HEq.rfl (heq_of_eq ?_) rfl rfl htx
    change ((TEnv.drop body.ext env).1, TEnv.olds σ.net σ.storage (TEnv.drop body.ext env).2) =
      ((TEnv.drop body.ext env).1, TEnv.olds σ.net σ.storage
        (TEnv.thin (Thin.atop ps Γ) (TEnv.append ps a σ.env)))
    rw [TEnv.thin_atop_append, hps]
  have hens' : holds (((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).push
      (t := .alias R) (TEnv.drop body.ext env).1)
      (ens.wkD (Thin.atop (.alias R :: (Olds ++ ps)) Γ)) :=
    holds_wkD (Thin.atop (.alias R :: (Olds ++ ps)) Γ) ens _ (hst ▸ hens)
  have hM := hX (TEnv.drop body.ext env).1 hens'
  rw [holds_modal_iff] at hM
  dsimp only [bind, Except.bind, Except.map, pure, Except.pure]
  rw [TEnv.wk_self]
  have hT : State.thin (.keep (Thin.ofExt (Ext.append Γ (Olds ++ ps))))
      (((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st net sb).push (t := .alias R)
        (TEnv.drop body.ext env).1) =
      (⟨st, σ.H, σ.heap, env, net, sb, tx⟩ : State C Γf).withEnv
        (CallRet.leaveT σ.env (CallRet.storage R r)
          (TEnv.take [.alias R] (TEnv.drop body.ext env))) := by
    refine State.ext' rfl rfl HEq.rfl (heq_of_eq ?_) rfl rfl htx.symm
    change ((TEnv.drop body.ext env).1,
      TEnv.thin (Thin.ofExt (Ext.append Γ (Olds ++ ps)))
        (TEnv.olds σ.net σ.storage (TEnv.append ps a σ.env))) =
      ((TEnv.drop body.ext env).1, σ.env)
    rw [TEnv.thin_ofExt]
    change ((TEnv.drop body.ext env).1,
      TEnv.drop (Ext.append Γ ps) (TEnv.append ps a σ.env)) =
      ((TEnv.drop body.ext env).1, σ.env)
    rw [TEnv.drop_append]
  simp only [Prog.runSt_nil, Except.bind, Frames.runSt_drop, Frames.runSt_seq, hT] at hM
  exact hM

/-- **A call by its callee's contract and frame is sound**, at the state:
"pre" and "post", which assumes the frame fact `F`, give the call and the
rest. -/
theorem holds_callContractFrame {f : Name} {args : Args C Γ ps}
    {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {ω : Prog C Γ' Γ₂}
    {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps} {ens : Fml C (rs ++ (Olds ++ ps))}
    (hc : FunContract ret body req ens m) (hμ : Prog.within .nonpayable body = true)
    (hw : writesRets ret.nVals body = true) (hm : ret.noMem = true) {σ : State C Γ}
    {A : LocSet C ps} {F : Fml C (Olds ++ (ps ++ Γ))} (hA : assigns A body = true)
    (hF : FrameFactAt A args F σ) (hpre : holds σ (Fml.callPre args req m))
    (hpost : holds σ (Fml.callPostF F args ret ens ω κ φ m)) :
    holds σ (.modal m (.cons (.call f args ret body) ω) κ φ) := by
  cases ret with
  | none => exact holds_callFrameNone hc hμ hw hA hF hpre hpost
  | val p r res => exact holds_callFrameVal hc hμ hw hA hF hpre hpost
  | rets => exact holds_callFrameRets hc hμ hw hm hA hF hpre hpost
  | mem => cases hm
  | storage => exact holds_callFrameStorage hc hμ hw hA hF hpre hpost

/-- **A fact `ψ` of the caller outside the frame `A`** at `σ`: true of `σ`,
it stays true in every storage framed by `A`. -/
def OutsideAt (A : LocSet C ps) (args : Args C Γ ps) (ψ : Fml C Γ) (σ : State C Γ) : Prop :=
  ∀ (a : TEnv C σ.H ps), args.evalT σ = .ok a → ∀ st : Storage C,
    FramedBy (A.shapes (σ.withEnv a)) σ.storage st → holds σ ψ → holds (σ.withStorage st) ψ

/-- `ψ`, read past the call: the parameters and the snapshots above the
caller's locals. -/
def Fml.past (ps : Ctx) (ψ : Fml C Γ) : Fml C (Olds ++ (ps ++ Γ)) :=
  ψ.wkD (Thin.ofExt (Ext.append Γ (Olds ++ ps)))

/-- A fact of the caller outside the frame is a frame fact where it holds. -/
theorem FrameFactAt.past {A : LocSet C ps} {args : Args C Γ ps} {ψ : Fml C Γ} {σ : State C Γ}
    (hψ : holds σ ψ) (h : OutsideAt A args ψ σ) : FrameFactAt A args (Fml.past ps ψ) σ := by
  intro a ha st hst
  refine holds_wkD _ ψ _ ?_
  have e : ((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st σ.net σ.selfBalance).thin
      (Thin.ofExt (Ext.append Γ (Olds ++ ps))) = σ.withStorage st := by
    refine State.ext' rfl rfl HEq.rfl (heq_of_eq ?_) rfl rfl rfl
    show TEnv.thin (Thin.ofExt (Ext.append Γ (Olds ++ ps)))
      (TEnv.olds σ.net σ.storage (TEnv.append ps a σ.env)) = σ.env
    rw [TEnv.thin_ofExt]
    exact TEnv.drop_append ps a σ.env
  exact e ▸ h a ha st hst hψ

end Sound

/-! ## The rule on sequents -/

section RuleSeq

variable {Γ ps rs Γ' Γf Γ₂ Γ₀ : Ctx} {m : Modality}

/-- **`useContractFrame`** of a contract, its goals proved valid. -/
theorem useContractFrameC_of_valid {H : Hyps C [] Γ} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
    {ens : Fml C (rs ++ (Olds ++ ps))} {A : LocSet C ps} {F : Fml C (Olds ++ (ps ++ Γ))}
    (hc : FunContract ret body req ens m) (hF : FrameFact A args F)
    («pre» : Fml.Valid (H.wrap (Fml.callPre args req m)))
    («post» : Fml.Valid (H.wrap (Fml.callPostF F args ret ens ω κ φ m)))
    (hA : assigns A body = true := by rfl)
    (hμ : Prog.within .nonpayable body = true := by rfl)
    (hw : writesRets ret.nVals body = true := by rfl) (hm : ret.noMem = true := by rfl) :
    Fml.Valid (H.wrap (.modal m (.cons (.call f args ret body) ω) κ φ)) :=
  fun σ => H.wrap_and (fun τ h₁ h₂ => holds_callContractFrame hc hμ hw hm hA (hF τ) h₁ h₂) σ
    («pre» σ) («post» σ)

/-- **`useContractFrame`** with its goals proved valid, the contract by its
obligation: what goals closed by `sol_symex; sol_close` give. -/
theorem useContractFrame_of_valid {H : Hyps C [] Γ} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
    {ens : Fml C (rs ++ (Olds ++ ps))} {A : LocSet C ps} {F : Fml C (Olds ++ (ps ++ Γ))}
    (hF : FrameFact A args F)
    (hc : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body req ens m)))
    («pre» : Fml.Valid (H.wrap (Fml.callPre args req m)))
    («post» : Fml.Valid (H.wrap (Fml.callPostF F args ret ens ω κ φ m)))
    (hA : assigns A body = true := by rfl)
    (hμ : Prog.within .nonpayable body = true := by rfl)
    (hw : writesRets ret.nVals body = true := by rfl) (hm : ret.noMem = true := by rfl) :
    Fml.Valid (H.wrap (.modal m (.cons (.call f args ret body) ω) κ φ)) :=
  useContractFrameC_of_valid (FunContract.ofValid' hc) hF «pre» «post» hA hμ hw hm

/-- **`useContractFrame`**: a call proved by its callee's contract and
frame, the goals `"pre"` and `"post"` derived (`⊢`). -/
theorem useContractFrame {R : RuleSet} {H : Hyps C [] Γ} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
    {ens : Fml C (rs ++ (Olds ++ ps))} {A : LocSet C ps} {F : Fml C (Olds ++ (ps ++ Γ))}
    (hF : FrameFact A args F)
    (hc : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body req ens m)))
    («pre» : Proves C R [] H (Fml.callPre args req m))
    («post» : Proves C R [] H (Fml.callPostF F args ret ens ω κ φ m))
    (hA : assigns A body = true := by rfl)
    (hμ : Prog.within .nonpayable body = true := by rfl)
    (hw : writesRets ret.nVals body = true := by rfl) (hm : ret.noMem = true := by rfl) :
    Fml.Valid (H.wrap (.modal m (.cons (.call f args ret body) ω) κ φ)) :=
  useContractFrameC_of_valid (FunContract.ofValid' hc) hF «pre».sound «post».sound hA hμ hw hm

/-- **`useContractKeep`**: a call proved by its callee's contract and frame,
a fact `ψ` of the caller carried over it.  The goal "keep" is `ψ` before the
call; `ψ` must be outside the frame (`OutsideAt`) wherever it holds:
`c != a && balances[c] == 5` past `deposit(a, v);`, `assignable
balances[to]`. -/
theorem useContractKeep {H : Hyps C [] Γ} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
    {ens : Fml C (rs ++ (Olds ++ ps))} {A : LocSet C ps} {ψ : Fml C Γ}
    (hψ : ∀ σ : State C Γ, OutsideAt A args ψ σ) (hc : FunContract ret body req ens m)
    («pre» : Fml.Valid (H.wrap (Fml.callPre args req m)))
    («keep» : Fml.Valid (H.wrap ψ))
    («post» : Fml.Valid (H.wrap (Fml.callPostF (Fml.past ps ψ) args ret ens ω κ φ m)))
    (hA : assigns A body = true := by rfl)
    (hμ : Prog.within .nonpayable body = true := by rfl)
    (hw : writesRets ret.nVals body = true := by rfl) (hm : ret.noMem = true := by rfl) :
    Fml.Valid (H.wrap (.modal m (.cons (.call f args ret body) ω) κ φ)) := fun σ =>
  H.wrap_and (φ := .and (Fml.callPre args req m) ψ)
    (fun τ h₁ h₂ => holds_callContractFrame hc hμ hw hm hA (.past h₁.2 (hψ τ)) h₁.1 h₂) σ
    (H.wrap_and (χ := .and (Fml.callPre args req m) ψ) (fun _ h₁ h₂ => ⟨h₁, h₂⟩) σ
      («pre» σ) («keep» σ)) («post» σ)

end RuleSeq

end Solidity.CallFrames
