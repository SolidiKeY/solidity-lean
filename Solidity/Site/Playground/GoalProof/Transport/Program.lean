import Solidity.Site.Playground.GoalProof.Transport.Run

/-! # Programs run alike in a contract with other functions

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-contract-transport`).
`stmt_run`, `prog_run`: from the mapped state, the mapped program halts as the
original does, or ends in the original's outcome mapped. The mapped loops carry
`.auto`, which a run does not read (`Stmt.run_loop`). -/

namespace Solidity.Site.Playground.GoalProof.Transport

open Solidity

variable {C : Contract} {fs : List (Name × FunDecl)} {Γ Γ' : Ctx} {H : HTy}

/-! ## Calls -/

variable (fs) in
theorem retBinders_enterT {ps : Ctx} (τ : State C ps) : {ρ : Ctx} → (bs : RetBinders ρ) →
    bs.enterT (state fs τ) = out fs (bs.enterT τ)
  | _, .nil => rfl
  | _, .snoc bs p _ => congrArg
      (fun o : Out (withFuns C fs) τ.H _ =>
        (⟨o.st.push (t := .val p) (PrimTy.dflt p), o.ext⟩ : Out _ τ.H _))
      (retBinders_enterT τ bs)
  | _, .snocMem bs R _ _ hm => (congrArg
      (fun o : Out (withFuns C fs) τ.H _ =>
        (⟨(o.st.allocDefaultG R hm).st.push (t := .mem R) (some (o.st.allocDefaultG R hm).val),
          o.ext.trans (o.st.allocDefaultG R hm).ext⟩ : Out _ τ.H _))
      (retBinders_enterT τ bs)).trans (congrArg
      (fun g : Grew (withFuns C fs) _ (bs.enterT τ).st.H (HRef · R) =>
        (⟨g.st.push (t := .mem R) (some g.val), (bs.enterT τ).ext.trans g.ext⟩ : Out _ τ.H _))
      (allocG_state fs (bs.enterT τ).st R hm))

variable (fs) in
theorem enterT_state {rs ps : Ctx} (ret : CallRet Γ rs Γ') (τ : State C ps) :
    ret.enterT (state fs τ) = out fs (ret.enterT τ) := by
  cases ret with
  | rets bs => exact retBinders_enterT fs τ bs
  | mem R x hd hm => exact congrArg (fun g : Grew (withFuns C fs) _ τ.H (HRef · R) =>
      (⟨g.st.push (t := .mem R) (some g.val), g.ext⟩ : Out _ τ.H _)) (allocG_state fs τ R hm)
  | _ => rfl

variable (fs) in
theorem leaveT_env {rs : Ctx} (ret : CallRet Γ rs Γ') (e : TEnv C H Γ) (r : TEnv C H rs) :
    ret.leaveT (env fs e) (env fs r) = env fs (ret.leaveT e r) := by
  cases ret with
  | rets bs => exact append_env fs _ r e
  | val p x res =>
    cases res with
    | none => rfl
    | some i => exact set_env fs i r.1 e
  | _ => rfl

theorem callFrom_state {ps rs Γf : Ctx} (ret : CallRet Γ rs Γ') (hb : Ext (rs ++ ps) Γf)
    {F : TStep C (rs ++ ps) Γf} {F' : TStep (withFuns C fs) (rs ++ ps) Γf} (hF : Comm fs F F')
    (σ : State C Γ) (o : Out C σ.H (rs ++ ps)) :
    TRun.callFrom ret hb F' (state fs σ) (out fs o) =
      (TRun.callFrom ret hb F σ o).map (out fs) := by
  unfold TRun.callFrom
  rw [show F' (out fs o).st = _ from hF o.st, map_bindT, TRes.map_bind]
  refine bindT_congr fun o' => ok_out (τ := o'.st.withEnv _) ?_ _ _
  exact congrArg (State.withEnv (state fs o'.st)) (by
    show ret.leaveT (TEnv.wk _ Γ (env fs σ.env)) (TEnv.take rs (TEnv.drop hb (env fs o'.st.env))) = _
    rw [wk_env, drop_env, take_env, leaveT_env]; rfl)

theorem call_run {ps rs Γf : Ctx} (as : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (hb : Ext (rs ++ ps) Γf) {F : TStep C (rs ++ ps) Γf}
    {F' : TStep (withFuns C fs) (rs ++ ps) Γf} (hF : Comm fs F F') :
    Comm fs (TRun.call as ret hb F) (TRun.call (args fs as) ret hb F') := fun σ => by
  rw [TRun.call_eq, TRun.call_eq, args_evalT, map_bindT, TRes.map_bind]
  refine bindT_congr fun a => ?_
  exact (congrArg (TRun.callFrom ret hb F' (state fs σ))
    (enterT_state fs ret (σ.withEnv a))).trans (callFrom_state ret hb hF σ _)

/-- A step whose last locals are dropped, carried over. -/
theorem comm_drop {Δ : Ctx} (h : Ext Γ' Δ) {F : TStep C Γ Δ} {F' : TStep (withFuns C fs) Γ Δ}
    (hF : Comm fs F F') :
    Comm fs (fun σ => (F σ).map fun o => ⟨o.st.drop h, o.ext⟩)
      (fun σ => (F' σ).map fun o => ⟨o.st.drop h, o.ext⟩) := fun σ => map_scope h id (hF σ)

theorem callReceiver_run {ps Γf : Ctx} {E : Ty} (as : Args C Γ ps) (r : Var)
    (hb : Ext ([.alias (.array E)] ++ ps) Γf) {F : TStep C ([.alias (.array E)] ++ ps) Γf}
    {F' : TStep (withFuns C fs) ([.alias (.array E)] ++ ps) Γf} (hF : Comm fs F F')
    (op : ReceiverOp C Γ E) :
    Comm fs (TRun.callReceiver as r hb F op)
      (TRun.callReceiver (args fs as) r hb F' (receiverOp fs op)) := fun σ => by
  rw [TRun.callReceiver_eq_seq, TRun.callReceiver_eq_seq, ← receiverOp_wk]
  exact comm_seq (call_run as (.storage _ r) hb hF)
    (comm_drop (.push .refl) (receiverOp_run fs (op.wk (.drop .refl)) (.alias .here))) σ

theorem afterReceiverPrefix_run {Γv : Ctx} {E : Ty} (he : Ext Γ Γv) {F : TStep C Γ Γv}
    {F' : TStep (withFuns C fs) Γ Γv} (hF : Comm fs F F') (value : Src C Γv E) :
    Comm fs (TRun.afterReceiverPrefix he F value)
      (TRun.afterReceiverPrefix he F' (src fs value)) := fun σ => by
  unfold TRun.afterReceiverPrefix TRun.pushAfterPrefix
  rw [show SPath.resolveT (state fs σ) (.alias .here) = _ from
    spath_resolveT fs σ (.alias (.here : Idx _ (.alias (.array E)))), map_bindT, TRes.map_bind]
  refine bindT_congr fun ref => ?_
  rw [show F' ((state fs σ).drop (.push .refl)) = _ from hF (σ.drop (.push .refl)),
    map_bindT, TRes.map_bind]
  refine bindT_congr fun a => ?_
  rw [show (src fs value).valueT (out fs a).st = _ from src_valueT fs a.st value, TRes.map_bind]
  refine bindT_congr fun v => ?_
  show (if a.st.storage.full ref then _ else _) = Except.map _ (if a.st.storage.full ref then _ else _)
  split
  · rfl
  · rw [TRes.map_bind]
    exact bindT_congr fun st => ok_out (drop_state fs he (a.st.withStorage st)) _ _

theorem callReceiverPush_run {ps Γf Γv : Ctx} {E : Ty} (as : Args C Γ ps) (r : Var)
    (hb : Ext ([.alias (.array E)] ++ ps) Γf) {F : TStep C ([.alias (.array E)] ++ ps) Γf}
    {F' : TStep (withFuns C fs) ([.alias (.array E)] ++ ps) Γf} (hF : Comm fs F F')
    (he : Ext Γ Γv) {G : TStep C Γ Γv} {G' : TStep (withFuns C fs) Γ Γv} (hG : Comm fs G G')
    (value : Src C Γv E) :
    Comm fs (TRun.callReceiverPush as r hb F he G value)
      (TRun.callReceiverPush (args fs as) r hb F' he G' (src fs value)) := fun σ => by
  rw [TRun.callReceiverPush_eq_seq, TRun.callReceiverPush_eq_seq]
  exact comm_seq (call_run as (.storage _ r) hb hF) (afterReceiverPrefix_run he hG value) σ

/-! ## Branches and loops -/

theorem ite_run {Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) {F : TStep C Γ Γ₁}
    {F' : TStep (withFuns C fs) Γ Γ₁} (hF : Comm fs F F') (h₂ : Ext Γ Γ₂) {G : TStep C Γ Γ₂}
    {G' : TStep (withFuns C fs) Γ Γ₂} (hG : Comm fs G G') :
    Comm fs (TRun.ite c h₁ F h₂ G) (TRun.ite (val fs c) h₁ F' h₂ G') := fun σ => by
  unfold TRun.ite
  rw [val_evalT, TRes.map_bind]
  refine bindT_congr fun v => ?_
  cases boolT v
  · exact comm_drop h₂ hG σ
  · exact comm_drop h₁ hF σ

theorem loop_run {Γ₁ : Ctx} (c : Val C Γ .bool) (h : Ext Γ Γ₁) {F : TStep C Γ Γ₁}
    {F' : TStep (withFuns C fs) Γ Γ₁} (hF : Comm fs F F') :
    Comm fs (TRun.loop c h F) (TRun.loop (val fs c) h F') := fun σ =>
  TLoop.run_map (out fs) (fun a => val_evalT fs a.st c)
    (fun a => map_scope h a.ext.trans (hF a.st)) ⟨σ, List.prefix_refl _⟩

/-! ## `try` -/

theorem decodeT_env : {ρ : Ctx} → (bs : Binders ρ) → (vs : List Semantics.Word) →
    (bs.decodeT vs : TRes (TEnv (withFuns C fs) H ρ × _)) =
      (bs.decodeT vs : TRes (TEnv C H ρ × _)).map fun x => (env fs x.1, x.2)
  | _, .nil, _ => rfl
  | _, .snoc bs p _, vs => by
    show (bs.decodeT vs >>= _ : TRes (TEnv (withFuns C fs) H _ × _)) =
      Except.map _ (bs.decodeT vs >>= _ : TRes (TEnv C H _ × _))
    rw [decodeT_env bs vs, map_bindT, TRes.map_bind]
    refine bindT_congr fun x => ?_
    obtain ⟨e, _ | ⟨v, rest⟩⟩ := x
    · rfl
    · dsimp only
      cases PrimTy.ofWord? p v <;> rfl

theorem code_env {κ : Ctx} (code : CodeBinder κ) (c : Semantics.Word) :
    (code.decodeT c : TEnv (withFuns C fs) H κ) = env fs (code.decodeT c : TEnv C H κ) := by
  cases code <;> rfl

/-- A step from a state with more locals on top, carried over. -/
theorem comm_append {ρ : Ctx} {F : TStep C (ρ ++ Γ) Γ'} {F' : TStep (withFuns C fs) (ρ ++ Γ) Γ'}
    (hF : Comm fs F F') (σ : State C Γ) (r : TEnv C σ.H ρ) :
    F' ((state fs σ).withEnv (TEnv.append ρ (env fs r) (env fs σ.env))) =
      (F (σ.withEnv (TEnv.append ρ r σ.env))).map (out fs) := by
  rw [append_env]; exact hF (σ.withEnv _)

theorem selfPanicCode_state (c : ExtCall C Γ) (σ : State C Γ) :
    TRun.selfPanicCode (extCall fs c) (state fs σ) = TRun.selfPanicCode c σ := by
  unfold TRun.selfPanicCode
  rw [extCall_keyT]; rfl

theorem addr_state (c : ExtCall C Γ) (σ : State C Γ) :
    (extCall fs c).addr.evalT (state fs σ) = c.addr.evalT σ := simple_evalT fs σ c.addr

theorem tryCall_run {ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} (c : ExtCall C Γ) (rets : Binders ρ)
    (h₁ : Ext (ρ ++ Γ) Γ₁) {ok : TStep C (ρ ++ Γ) Γ₁} {ok' : TStep (withFuns C fs) (ρ ++ Γ) Γ₁}
    (hok : Comm fs ok ok') (h₂ : Ext Γ Γ₂) {err : TStep C Γ Γ₂}
    {err' : TStep (withFuns C fs) Γ Γ₂} (herr : Comm fs err err') (code : CodeBinder κ)
    (h₃ : Ext (κ ++ Γ) Γ₃) {pnc : TStep C (κ ++ Γ) Γ₃} {pnc' : TStep (withFuns C fs) (κ ++ Γ) Γ₃}
    (hpnc : Comm fs pnc pnc') (h₄ : Ext Γ Γ₄) {other : TStep C Γ Γ₄}
    {other' : TStep (withFuns C fs) Γ Γ₄} (hoth : Comm fs other other') (sargs : Args C Γ ps)
    (hs : Ext (ρ ++ ps) Γf) {sb : TStep C (ρ ++ ps) Γf} {sb' : TStep (withFuns C fs) (ρ ++ ps) Γf}
    (hsb : Comm fs sb sb') (self : Bool) :
    Comm fs (TRun.tryCall c rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sb self)
      (TRun.tryCall (extCall fs c) rets h₁ ok' h₂ err' code h₃ pnc' h₄ other' (args fs sargs) hs
        sb' self) := fun σ => by
  unfold TRun.tryCall
  rw [addr_state, extCall_keyT, selfPanicCode_state,
    show TRun.call (args fs sargs) (.rets rets.toRet) hs sb' (state fs σ) = _ from
      call_run sargs (.rets rets.toRet) hs hsb σ, show (state fs σ).tx = σ.tx from rfl]
  have hp : ∀ w, ((pnc' ((state fs σ).withEnv (TEnv.append κ
        (code.decodeT (H := (state fs σ).H) w) (state fs σ).env))).map fun o =>
          (⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩ : Out (withFuns C fs) σ.H Γ)) =
      ((pnc (σ.withEnv (TEnv.append κ (code.decodeT (H := σ.H) w) σ.env))).map fun o =>
          (⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩ : Out C σ.H Γ)).map (out fs) := fun w => by
    refine map_scope _ id ?_
    rw [code_env]; exact comm_append hpnc σ _
  have he := comm_drop h₂ herr σ
  have ho := comm_drop h₄ hoth σ
  split
  · rfl
  split
  · cases TRun.call sargs (.rets rets.toRet) hs sb σ with
    | ok a => exact map_scope _ a.ext.trans (hok a.st)
    | error e =>
      cases e with
      | revert => exact ho
      | revertWith d =>
        dsimp only [Except.map]
        split
        · exact he
        · split
          · exact hp _
          · exact ho
      | panic => exact hp _
      | _ => rfl
  · split
    · rfl
    · rw [decodeT_env, map_bindT, TRes.map_bind]
      exact bindT_congr fun x => map_scope _ id (comm_append hok σ x.1)
    · exact he
    · exact hp _
    · exact ho

theorem catchBytes_state {ρ ps Γf : Ctx} (c : ExtCall C Γ) (rets : Binders ρ)
    (sargs : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf) {sb : TStep C (ρ ++ ps) Γf}
    {sb' : TStep (withFuns C fs) (ρ ++ ps) Γf} (hsb : Comm fs sb sb') (self : Bool)
    (σ : State C Γ) :
    TRun.catchBytes (extCall fs c) rets (args fs sargs) hs sb' self (state fs σ) =
      TRun.catchBytes c rets sargs hs sb self σ := by
  unfold TRun.catchBytes
  rw [addr_state, extCall_keyT, selfPanicCode_state,
    show TRun.call (args fs sargs) (.rets rets.toRet) hs sb' (state fs σ) = _ from
      call_run sargs (.rets rets.toRet) hs hsb σ, show (state fs σ).tx = σ.tx from rfl]
  cases TRun.call sargs (.rets rets.toRet) hs sb σ with
  | ok => rfl
  | error e => cases e <;> rfl

theorem litWrites_run {F : TStep C (.mem bytesR :: Γ) Γ'}
    {F' : TStep (withFuns C fs) (.mem bytesR :: Γ) Γ'} (hF : Comm fs F F') :
    (bs : List UInt8) → (i : Nat) → Comm fs (TRun.litWritesT bs i F) (TRun.litWritesT bs i F')
  | [], _ => hF
  | b :: bs, i => by
    unfold TRun.litWritesT
    split
    · exact comm_seq (assignMem_run fs (litLoc i ‹_›) (litSrc b)) (litWrites_run hF bs (i + 1))
    · exact hF

theorem litBytes_run {F : TStep C (.mem bytesR :: Γ) Γ'}
    {F' : TStep (withFuns C fs) (.mem bytesR :: Γ) Γ'} (hF : Comm fs F F') (bs : List UInt8) :
    Comm fs (TRun.litBytesT bs F) (TRun.litBytesT bs F') := by
  unfold TRun.litBytesT
  split
  · rename_i hn
    exact comm_seq (declMem_run fs bytesR (some (.newArr
      (.lit (bs.length : Int) (PrimTy.inRange_uint_of_lt hn)) rfl)) rfl) (litWrites_run hF bs 0)
  · exact comm_seq (declMem_run fs bytesR none rfl) hF

theorem catchData_run {ρ ps Γf Γ₁ : Ctx} (c : ExtCall C Γ) (rets : Binders ρ)
    (sargs : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf) {sb : TStep C (ρ ++ ps) Γf}
    {sb' : TStep (withFuns C fs) (ρ ++ ps) Γf} (hsb : Comm fs sb sb') (self : Bool)
    (kind : CatchKind) (h₁ : Ext (.mem bytesR :: Γ) Γ₁) {F : TStep C (.mem bytesR :: Γ) Γ₁}
    {F' : TStep (withFuns C fs) (.mem bytesR :: Γ) Γ₁} (hF : Comm fs F F') :
    Comm fs (TRun.catchData c rets sargs hs sb self kind h₁ F)
      (TRun.catchData (extCall fs c) rets (args fs sargs) hs sb' self kind h₁ F') := fun σ => by
  unfold TRun.catchData
  rw [catchBytes_state c rets sargs hs hsb, TRes.map_bind]
  refine bindT_congr fun d => ?_
  cases kind.decode d with
  | none => rfl
  | some bs => exact comm_drop _ (litBytes_run hF bs) σ

/-! ## Programs -/

variable (fs)

theorem stmt_ext (s : Stmt C Γ Γ') : (stmt fs s).ext = s.ext := by cases s <;> rfl

theorem prog_ext : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → (prog fs P).ext = P.ext
  | _, _, .nil => rfl
  | _, _, .cons s P => by
    show (stmt fs s).ext.trans (prog fs P).ext = s.ext.trans P.ext
    rw [stmt_ext, prog_ext P]

mutual

/-- **The mapped statement runs as the statement**, from the mapped state. -/
theorem stmt_run : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → Comm fs s.runR (stmt fs s).runR
  | _, _, .assign l r => assign_run fs l r
  | _, _, .rebind i r => rebind_run fs i r
  | _, _, .assignLocal i r => assignLocal_run fs i r
  | _, _, .declLocal p _ init => declLocal_run fs p init
  | _, _, .declStorage R _ init => declStorage_run fs R init
  | _, _, .opAssign op _ _ l r => opAssign_run fs op l r
  | _, _, .incDec op _ l => incDec_run fs op l
  | _, _, .assignIncDec i op _ l _ => assignIncDec_run fs i op l
  | _, _, .assignLocalPush i b => assignLocalPush_run fs i b
  | _, _, .push b v _ => push_run fs b v
  | _, _, .pop b => pop_run fs b
  | _, _, .transfer r a => transfer_run fs r a
  | _, _, .send pv r a _ => send_run fs pv r a
  | _, _, .declMem R _ init _ hm => declMem_run fs R init hm
  | _, _, .rebindMem i r => rebindMem_run fs i r
  | _, _, .assignFromMem l p => assignFromMem_run fs l p
  | _, _, .assignMem l r => assignMem_run fs l r
  | _, _, .delete l => delete_run fs l
  | _, _, .deleteMem p _ => deleteMem_run fs p
  | _, _, .assignNew l n h => assignNew_run fs l n h
  | _, _, .require c => require_run fs c
  | _, _, .assert c => assert_run fs c
  | _, _, .revert => fun _ => rfl
  | _, _, .assumeFalse => fun _ => rfl
  | _, _, .pushOpAssign op _ _ b r => pushOpAssign_run fs op b r
  | _, _, .pushIncDec op _ b => pushIncDec_run fs op b
  | _, _, .revertData d => revertData_run fs d
  | _, _, .ite c thn els => by
    show Comm fs _ (TRun.ite (val fs c) (prog fs thn).ext _ (prog fs els).ext _)
    rw [prog_ext, prog_ext]
    exact ite_run c thn.ext (prog_run thn) els.ext (prog_run els)
  | _, _, .call _ as ret body => by
    show Comm fs _ (TRun.call (args fs as) ret (prog fs body).ext _)
    rw [prog_ext]
    exact call_run as ret body.ext (prog_run body)
  | _, _, .callRec _ _ as ret body => by
    show Comm fs _ (TRun.call (args fs as) ret (prog fs (body ())).ext _)
    rw [prog_ext]
    exact call_run as ret (body ()).ext (prog_run (body ()))
  | _, _, .callReceiver _ as r body op => by
    show Comm fs _ (TRun.callReceiver (args fs as) r (prog fs body).ext _ (receiverOp fs op))
    rw [prog_ext]
    exact callReceiver_run as r body.ext (prog_run body) op
  | _, _, .callReceiverPush _ as r body code value => by
    show Comm fs _ (TRun.callReceiverPush (args fs as) r (prog fs body).ext _ (prog fs code).ext _
      (src fs value))
    rw [prog_ext, prog_ext]
    exact callReceiverPush_run as r body.ext (prog_run body) code.ext (prog_run code) value
  | _, _, .loop _ c body => by
    show Comm fs _ (TRun.loop (val fs c) (prog fs body).ext _)
    rw [prog_ext]
    exact loop_run c body.ext (prog_run body)
  | _, _, .block body => by
    show Comm fs _ (TRun.block (prog fs body).ext _)
    rw [prog_ext]
    exact comm_drop body.ext (prog_run body)
  | _, _, .tryCall c rets ok err code pnc other sargs sbody self => by
    show Comm fs _ (TRun.tryCall (extCall fs c) rets (prog fs ok).ext _ (prog fs err).ext _ code
      (prog fs pnc).ext _ (prog fs other).ext _ (args fs sargs) (prog fs sbody).ext _ self)
    rw [prog_ext, prog_ext, prog_ext, prog_ext, prog_ext]
    exact tryCall_run c rets ok.ext (prog_run ok) err.ext (prog_run err) code pnc.ext
      (prog_run pnc) other.ext (prog_run other) sargs sbody.ext (prog_run sbody) self
  | _, _, .catchData c rets sargs sbody self kind _ body => by
    show Comm fs _ (TRun.catchData (extCall fs c) rets (args fs sargs) (prog fs sbody).ext _ self
      kind (prog fs body).ext _)
    rw [prog_ext, prog_ext]
    exact catchData_run c rets sargs sbody.ext (prog_run sbody) self kind body.ext (prog_run body)

/-- **The mapped program runs as the program**, from the mapped state. -/
theorem prog_run : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → Comm fs P.runR (prog fs P).runR
  | _, _, .nil => fun _ => rfl
  | _, _, .cons s P => comm_seq (stmt_run s) (prog_run P)

end

end Solidity.Site.Playground.GoalProof.Transport
