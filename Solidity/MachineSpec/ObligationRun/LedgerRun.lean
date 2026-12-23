import Solidity.MachineSpec.ObligationRun.Ledger

/-!
# A run reads the ledger through its entries

`run_sameNet`: from two ledgers with the same entries (`SameNet`) a program halts
alike, or ends in the same state but for two ledgers with the same entries. So a
sender listed at `0` and a sender that is not listed run alike.
-/

namespace Solidity.MachineSpec

open Semantics TRun

variable {C : Contract} {Γ Γ' : Ctx} {H : HTy}

/-! ## Memory -/

/-- The same allocation, in a state with the ledger `n`. -/
def NearG {α : HTy → Type} (n : Ledger) (g g' : Grew C Γ H α) : Prop := g' = ⟨g.st.setNet n, g.ext, g.val⟩

theorem mrhs_net {σ : State C Γ} (n : Ledger) {R : RefTy} (r : MRhs C Γ R) :
    Both (fun g g' => SameNet n σ.net → SameNet n g.st.net ∧ NearG n g g') (r.evalT σ) (r.evalT (σ.setNet n)) := by
  cases r <;> simp only [MRhs.evalT, mpath_net σ n, spath_net σ n, simple_net σ n]
  · exact .same _ fun _ => .ok fun h => ⟨h, rfl⟩
  · exact .same _ fun _ => .same _ fun _ => .ok fun h => ⟨h, rfl⟩
  · exact .ok fun h => ⟨h, rfl⟩

theorem declMem_net (R : RefTy) (init : Option (MRhs C Γ R)) (hm : (Ty.ref R).mapFree = true) :
    ByEntry (declMem R init hm) := fun σ n h => by
  cases init with
  | none => exact .ok ⟨n, h, rfl⟩
  | some r =>
    refine (mrhs_net n r).bind fun g _ k => ?_
    obtain ⟨hn, rfl⟩ := k h
    exact .ok ⟨n, hn, rfl⟩

theorem rebindMem_net {R : RefTy} (i : Idx Γ (.mem R)) (r : MRhs C Γ R) : ByEntry (rebindMem i r) :=
  fun σ n h => (mrhs_net n r).bind fun g _ k => by
    obtain ⟨hn, rfl⟩ := k h
    exact .ok ⟨n, hn, rfl⟩

theorem assignFromMem_net {R : RefTy} (l : Loc C Γ (.ref R)) (p : MPath C Γ (.ref R)) :
    ByEntry (assignFromMem l p) := fun σ n h => by
  unfold assignFromMem; rw [mpath_net σ n, loc_net σ n]
  exact .same _ fun _ => .same _ fun _ => .same _ fun _ => .ok ⟨n, h, rfl⟩

theorem assignMem_net {T : Ty} (l : MLoc C Γ T) (r : MSrc C Γ T) : ByEntry (assignMem l r) :=
  fun σ n h => by
    unfold assignMem; rw [msrc_net σ n, mloc_net σ n]
    exact .same _ fun _ => .same _ fun _ => .same _ fun _ => .ok ⟨n, h, rfl⟩

theorem delete_net {T : Ty} (l : Loc C Γ T) : ByEntry (delete l) := fun σ n h => by
  unfold delete; rw [loc_net σ n]
  exact .same _ fun _ => .same _ fun _ => .ok ⟨n, h, rfl⟩

theorem clear_net {σ : State C Γ} {n : Ledger} (h : SameNet n σ.net) {T : Ty} (a : MAddr σ.H T)
    (hm : T.mapFree = true) : Both Near (clearT σ a hm) (clearT (σ.setNet n) a hm) := by
  cases T with
  | prim p => exact .same _ fun _ => .ok ⟨n, h, rfl⟩
  | ref R =>
    simp only [clearT]
    cases hx : (σ.allocDefaultG R hm).st.heap.writeAddr (a.wk (σ.allocDefaultG R hm).ext)
        (σ.allocDefaultG R hm).val with
    | none =>
      have hy : ((σ.setNet n).allocDefaultG R hm).st.heap.writeAddr
        (a.wk ((σ.setNet n).allocDefaultG R hm).ext) ((σ.setNet n).allocDefaultG R hm).val = none := hx
      rw [hy]; exact .error _
    | some hp =>
      have hy : ((σ.setNet n).allocDefaultG R hm).st.heap.writeAddr
        (a.wk ((σ.setNet n).allocDefaultG R hm).ext) ((σ.setNet n).allocDefaultG R hm).val = some hp := hx
      rw [hy]; exact .ok ⟨n, h, rfl⟩

theorem deleteMem_net {T : Ty} (p : MPath C Γ T) : ByEntry (deleteMem p) := fun σ n h => by
  cases p with
  | var i hm => exact .ok ⟨n, h, rfl⟩
  | loc l => simp only [deleteMem, mloc_net σ n]; exact .same _ fun a => clear_net h a _

theorem assignNew_net {R : RefTy} (l : NewLhs C Γ R) (k : Simple C Γ .uint) (hk : R.newArrOk = true) :
    ByEntry (assignNew l k hk) := fun σ n h => by
  unfold assignNew
  simp only [simple_net σ n]
  cases l with
  | store l =>
    dsimp only
    rw [show l.resolveT (State.copyStToMG (σ.setNet n) _ _).st = _ from loc_net (State.copyStToMG σ _ _).st n l]
    exact .same _ fun _ => .same _ fun _ => .ok ⟨n, h, rfl⟩
  | mem l =>
    dsimp only
    rw [show l.addrT (State.copyStToMG (σ.setNet n) _ _).st = _ from mloc_net (State.copyStToMG σ _ _).st n l]
    exact .same _ fun _ => .same _ fun _ => .ok ⟨n, h, rfl⟩

/-! ## Control -/

theorem ByEntry.near {f : TStep C Γ Γ'} (hf : ByEntry f) {σ : State C Γ} {n : Ledger}
    (h : SameNet n σ.net) {Δ : Ctx} {F : Out C σ.H Γ' → Out C H Δ}
    (k : ∀ o m, SameNet m o.st.net → Near (F o) (F ⟨o.st.setNet m, o.ext⟩)) :
    Both Near ((f σ).map F) ((f (σ.setNet n)).map F) :=
  (hf σ n h).map fun o _ e => by obtain ⟨m, hm, rfl⟩ := e; exact k o m hm

theorem ite_net {Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) {thn : TStep C Γ Γ₁}
    (h₂ : Ext Γ Γ₂) {els : TStep C Γ Γ₂} (ht : ByEntry thn) (he : ByEntry els) :
    ByEntry (TRun.ite c h₁ thn h₂ els) := fun σ n h => by
  unfold TRun.ite; rw [val_net σ n]
  refine .same _ fun v => ?_
  dsimp only
  split
  · exact ht.near h fun _ m hm => ⟨m, hm, rfl⟩
  · exact he.near h fun _ m hm => ⟨m, hm, rfl⟩

theorem require_net (c : Val C Γ .bool) : ByEntry (require c) := fun σ n h => by
  unfold require; rw [val_net σ n]
  refine .same _ fun v => ?_
  dsimp only
  split
  · exact .ok ⟨n, h, rfl⟩
  · exact .error _

theorem assert_net (c : Val C Γ .bool) : ByEntry (assert c) := fun σ n h => by
  unfold assert; rw [val_net σ n]
  refine .same _ fun v => ?_
  dsimp only
  split
  · exact .ok ⟨n, h, rfl⟩
  · exact .error _

theorem enterRets_net {ps : Ctx} (n : Ledger) : ∀ {ρ : Ctx} (bs : RetBinders ρ) (τ : State C ps),
    bs.enterT (τ.setNet n) = ⟨(bs.enterT τ).st.setNet n, (bs.enterT τ).ext⟩ ∧ (bs.enterT τ).st.net = τ.net
  | _, .nil, _ => ⟨rfl, rfl⟩
  | _, .snoc bs p _, τ => by
    obtain ⟨e, k⟩ := enterRets_net n bs τ
    refine ⟨?_, k⟩
    exact congrArg (fun o : Out C τ.H _ =>
      (⟨o.st.push (t := .val p) (PrimTy.dflt p), o.ext⟩ : Out C τ.H _)) e
  | _, .snocMem bs R _ _ hm, τ => by
    obtain ⟨e, k⟩ := enterRets_net n bs τ
    refine ⟨?_, k⟩
    exact congrArg (fun o : Out C τ.H _ =>
      let g := o.st.allocDefaultG R hm
      (⟨g.st.push (t := .mem R) (some g.val), o.ext.trans g.ext⟩ : Out C τ.H _)) e

theorem enter_net {rs ps : Ctx} (n : Ledger) (ret : CallRet Γ rs Γ') (τ : State C ps) :
    ret.enterT (τ.setNet n) = ⟨(ret.enterT τ).st.setNet n, (ret.enterT τ).ext⟩ ∧
      (ret.enterT τ).st.net = τ.net := by
  cases ret with
  | rets bs => exact enterRets_net n bs τ
  | _ => exact ⟨rfl, rfl⟩

theorem call_net {ps rs Γf : Ctx} (args : Args C Γ ps) (ret : CallRet Γ rs Γ') (hb : Ext (rs ++ ps) Γf)
    {body : TStep C (rs ++ ps) Γf} (k : ByEntry body) : ByEntry (call args ret hb body) := fun σ n h => by
  unfold call; rw [args_net σ n]
  refine .same _ fun a => ?_
  obtain ⟨e, hn⟩ := enter_net n ret (σ.withEnv a)
  let run (o₁ : Out C σ.H (rs ++ ps)) : TRes (Out C σ.H Γ') := body o₁.st >>= fun o =>
    pure ⟨o.st.withEnv (ret.leaveT (TEnv.wk (o₁.ext.trans o.ext) Γ σ.env)
      (TEnv.take rs (TEnv.drop hb o.st.env))), o₁.ext.trans o.ext⟩
  show Both Near (run _) (run (ret.enterT ((σ.withEnv a).setNet n)))
  rw [e]
  exact (k _ n (hn.symm ▸ h)).bind fun o _ e => by
    obtain ⟨m, hm, rfl⟩ := e; exact .ok ⟨m, hm, rfl⟩

theorem receiverOp_net {E : Ty} (op : ReceiverOp C Γ E) (b : SPath C Γ (.array E)) :
    ByEntry (receiverOp op b) := by
  cases op with
  | push v _ => exact push_net b v
  | pop => exact pop_net b

theorem callReceiver_net {ps Γf : Ctx} {E : Ty} (args : Args C Γ ps) (r : Var)
    (h : Ext ([.alias (.array E)] ++ ps) Γf) {body : TStep C ([.alias (.array E)] ++ ps) Γf}
    (op : ReceiverOp C Γ E) (k : ByEntry body) : ByEntry (callReceiver args r h body op) := fun σ n hn =>
  (call_net args (.storage (.array E) r) h k σ n hn).bind fun o _ e => by
    obtain ⟨m, hm, rfl⟩ := e
    exact (receiverOp_net _ _ o.st m hm).bind fun o' _ e => by
      obtain ⟨m, hm, rfl⟩ := e; exact .ok ⟨m, hm, rfl⟩

theorem pushAfterPrefix_net {Γv : Ctx} {E : Ty} (h : Ext Γ Γv) {code : TStep C Γ Γv}
    (value : Src C Γv E) (ref : SRef C (.ref (.array E))) (k : ByEntry code) :
    ByEntry (pushAfterPrefix h code value ref) := fun σ n hn =>
  (k σ n hn).bind fun a _ e => by
    obtain ⟨m, hm, rfl⟩ := e
    dsimp only
    rw [src_net a.st m]
    refine .same _ fun v => ?_
    split
    · exact .error _
    · exact .same _ fun _ => .ok ⟨m, hm, rfl⟩

theorem callReceiverPush_net {ps Γf Γv : Ctx} {E : Ty} (args : Args C Γ ps) (r : Var)
    (hb : Ext ([.alias (.array E)] ++ ps) Γf) {body : TStep C ([.alias (.array E)] ++ ps) Γf}
    (he : Ext Γ Γv) {code : TStep C Γ Γv} (value : Src C Γv E) (k : ByEntry body) (kc : ByEntry code) :
    ByEntry (callReceiverPush args r hb body he code value) := fun σ n hn =>
  (call_net args (.storage (.array E) r) hb k σ n hn).bind fun a _ e => by
    obtain ⟨m, hm, rfl⟩ := e
    refine Both.map (R := Near) ?_ fun o _ e => by obtain ⟨m, hm, rfl⟩ := e; exact ⟨m, hm, rfl⟩
    unfold afterReceiverPrefix
    rw [spath_net a.st m]
    exact .same _ fun ref => pushAfterPrefix_net he value ref kc (a.st.drop (.push .refl)) m hm

theorem seq_net {Γ₁ Γ₂ : Ctx} {s : TStep C Γ Γ₁} {P : TStep C Γ₁ Γ₂} (hs : ByEntry s) (hP : ByEntry P) :
    ByEntry (seq s P) := fun σ n h => by
  unfold seq
  have k := hs σ n h
  generalize s σ = a at k
  generalize s (σ.setNet n) = b at k
  cases k with
  | error e => exact .error e
  | ok e =>
    obtain ⟨m, hm, rfl⟩ := e
    exact hP.near hm fun _ m hm => ⟨m, hm, rfl⟩

theorem block_net {Γ₁ : Ctx} (h : Ext Γ Γ₁) {body : TStep C Γ Γ₁} (k : ByEntry body) :
    ByEntry (block h body) := fun _ _ hn => k.near hn fun _ m hm => ⟨m, hm, rfl⟩

/-! ## Loops -/

theorem loop_both {α β : Type} {R : α → β → Prop} {body : α → TRes α} {c : α → TRes Bool}
    {body' : β → TRes β} {c' : β → TRes Bool} (hc : ∀ a b, R a b → c a = c' b)
    (hb : ∀ a b, R a b → Both R (body a) (body' b)) {a : α} {b : β} (h : R a b) :
    Both R (TLoop.run body c a) (TLoop.run body' c' b) := by
  have go : ∀ k a b, R a b → (∃ a' b', TLoop.iterN body c k a = .inl a' ∧ TLoop.iterN body' c' k b = .inl b') ∨
      ∃ r r', TLoop.iterN body c k a = .inr r ∧ TLoop.iterN body' c' k b = .inr r' ∧ Both R r r' := by
    intro k
    induction k with
    | zero => exact fun a b _ => .inl ⟨a, b, rfl, rfl⟩
    | succ k ih =>
      intro a b h
      simp only [TLoop.iterN, TLoop.step, ← hc a b h]
      cases c a with
      | error e => exact .inr ⟨_, _, rfl, rfl, .error e⟩
      | ok v => cases v with
        | false => exact .inr ⟨_, _, rfl, rfl, .ok h⟩
        | true =>
          have k := hb a b h
          generalize body a = x at k
          generalize body' b = y at k
          cases k with
          | error e => exact .inr ⟨_, _, rfl, rfl, .error e⟩
          | ok h => exact ih _ _ h
  by_cases hd : ∃ r k, TLoop.iterN body c k a = .inr r
  · obtain ⟨r, k, hk⟩ := hd
    rcases go k a b h with ⟨_, _, e, -⟩ | ⟨r₁, r', e, e', hr⟩
    · rw [e] at hk; cases hk
    · rw [TLoop.run_of_iterN e, TLoop.run_of_iterN e']; exact hr
  · have hd' : ¬ ∃ r k, TLoop.iterN body' c' k b = .inr r := fun ⟨r, k, hk⟩ => by
      rcases go k a b h with ⟨_, _, -, e⟩ | ⟨r₁, r', e, -, -⟩
      · rw [e] at hk; cases hk
      · exact hd ⟨r₁, k, e⟩
    unfold TLoop.run
    rw [dif_neg hd, dif_neg hd']; exact .error _

theorem loop_net {Γ₁ : Ctx} (c : Val C Γ .bool) (h : Ext Γ Γ₁) {body : TStep C Γ Γ₁} (k : ByEntry body) :
    ByEntry (loop c h body) := fun σ n hn =>
  loop_both (R := Near) (fun a _ e => by obtain ⟨m, -, rfl⟩ := e; exact (val_net a.st m c).symm)
    (fun a _ e => by
      obtain ⟨m, hm, rfl⟩ := e
      exact k.near hm fun _ m hm => ⟨m, hm, rfl⟩) ⟨n, hn, rfl⟩

/-! ## `try`, `catch` and revert data -/

theorem self_net (c : ExtCall C Γ) (σ : State C Γ) (n : Ledger) :
    selfPanicCode c (σ.setNet n) = selfPanicCode c σ := by
  unfold selfPanicCode; rw [key_net σ n]

theorem tryCall_net {ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} (call : ExtCall C Γ) (rets : Binders ρ)
    (h₁ : Ext (ρ ++ Γ) Γ₁) {ok : TStep C (ρ ++ Γ) Γ₁} (h₂ : Ext Γ Γ₂) {err : TStep C Γ Γ₂}
    (code : CodeBinder κ) (h₃ : Ext (κ ++ Γ) Γ₃) {pnc : TStep C (κ ++ Γ) Γ₃} (h₄ : Ext Γ Γ₄)
    {other : TStep C Γ Γ₄} (sargs : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf) {sbody : TStep C (ρ ++ ps) Γf}
    (self : Bool) (kok : ByEntry ok) (kerr : ByEntry err) (kpnc : ByEntry pnc) (koth : ByEntry other)
    (ks : ByEntry sbody) :
    ByEntry (tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self) := fun σ n h => by
  have kp : ∀ c, Both Near
      ((pnc (σ.withEnv (TEnv.append κ (code.decodeT (H := σ.H) c) σ.env))).map
        fun o => (⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩ : Out C σ.H Γ))
      ((pnc ((σ.setNet n).withEnv (TEnv.append κ (code.decodeT (H := σ.H) c) σ.env))).map
        fun o => ⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩) := fun c =>
    kpnc.near (σ := σ.withEnv (TEnv.append κ (code.decodeT (H := σ.H) c) σ.env)) h fun _ m hm => ⟨m, hm, rfl⟩
  have ke := kerr.near h (F := fun o => (⟨o.st.drop h₂, o.ext⟩ : Out C σ.H Γ)) fun _ m hm => ⟨m, hm, rfl⟩
  have ko := koth.near h (F := fun o => (⟨o.st.drop h₄, o.ext⟩ : Out C σ.H Γ)) fun _ m hm => ⟨m, hm, rfl⟩
  unfold tryCall
  rw [simple_net σ n, self_net, key_net σ n]
  split
  · exact .error _
  dsimp only
  split
  · have k := call_net sargs (.rets rets.toRet) hs ks σ n h
    generalize TRun.call sargs (.rets rets.toRet) hs sbody σ = x at k
    generalize TRun.call sargs (.rets rets.toRet) hs sbody (σ.setNet n) = y at k
    cases k with
    | ok e =>
      obtain ⟨m, hm, rfl⟩ := e
      exact kok.near hm fun _ m hm => ⟨m, hm, rfl⟩
    | error e =>
      cases e with
      | revert => exact ko
      | revertWith d =>
        dsimp only
        split
        · exact ke
        · split
          · exact kp _
          · exact ko
      | panic => exact kp _
      | _ => exact .error _
  · split
    · exact .error _
    · exact .same _ fun r => kok.near (σ := σ.withEnv (TEnv.append ρ r.1 σ.env)) h
        fun _ m hm => ⟨m, hm, rfl⟩
    · exact ke
    · exact kp _
    · exact ko

theorem revertData_net (d : List (RevPart C Γ)) : ByEntry (revertData d) := fun σ n _ => by
  unfold revertData
  rw [show (fun x : RevPart C Γ => x.evalT (σ.setNet n)) = _ from funext (part_net σ n)]
  exact .same _ fun _ => .error _

theorem litBytes_net {Γ₁ : Ctx} (bs : List UInt8) {k : TStep C (.mem bytesR :: Γ) Γ₁} (hk : ByEntry k) :
    ByEntry (litBytesT bs k) := by
  have go : ∀ bs i, ByEntry (litWritesT bs i k) := fun bs => by
    induction bs with
    | nil => exact fun _ => hk
    | cons b bs ih =>
      intro i
      unfold litWritesT
      split
      · exact seq_net (assignMem_net _ _) (ih _)
      · exact hk
  unfold litBytesT
  split
  · exact seq_net (declMem_net _ _ _) (go _ _)
  · exact seq_net (declMem_net _ _ _) hk

theorem catchBytes_net {ρ ps Γf : Ctx} (c : ExtCall C Γ) (rets : Binders ρ) (sargs : Args C Γ ps)
    (hs : Ext (ρ ++ ps) Γf) {sbody : TStep C (ρ ++ ps) Γf} (self : Bool) (ks : ByEntry sbody)
    {σ : State C Γ} {n : Ledger} (h : SameNet n σ.net) :
    catchBytes c rets sargs hs sbody self (σ.setNet n) = catchBytes c rets sargs hs sbody self σ := by
  unfold catchBytes
  rw [simple_net σ n, self_net, key_net σ n]
  have k := call_net sargs (.rets rets.toRet) hs ks σ n h
  generalize TRun.call sargs (.rets rets.toRet) hs sbody σ = x at k
  generalize TRun.call sargs (.rets rets.toRet) hs sbody (σ.setNet n) = y at k
  cases k with
  | ok => rfl
  | error e => cases e <;> rfl

theorem catchData_net {ρ ps Γf Γ₁ : Ctx} (c : ExtCall C Γ) (rets : Binders ρ) (sargs : Args C Γ ps)
    (hs : Ext (ρ ++ ps) Γf) {sbody : TStep C (ρ ++ ps) Γf} (self : Bool) (kind : CatchKind)
    (h₁ : Ext (.mem bytesR :: Γ) Γ₁) {body : TStep C (.mem bytesR :: Γ) Γ₁} (ks : ByEntry sbody)
    (kb : ByEntry body) : ByEntry (catchData c rets sargs hs sbody self kind h₁ body) := fun σ n h => by
  unfold catchData
  rw [catchBytes_net c rets sargs hs self ks h]
  refine .same _ fun d => ?_
  split
  · exact .error _
  · exact (litBytes_net _ kb).near h fun _ m hm => ⟨m, hm, rfl⟩

/-! ## Programs -/

mutual

theorem Stmt.byEntry : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → ByEntry (Stmt.runC s)
  | _, _, .assign l r => assign_net l r
  | _, _, .rebind i r => rebind_net i r
  | _, _, .assignLocal i r => assignLocal_net i r
  | _, _, .declLocal p _ init => declLocal_net p init
  | _, _, .declStorage R _ init => declStorage_net R init
  | _, _, .opAssign op _ _ l r => opAssign_net op l r
  | _, _, .incDec op _ l => incDec_net op l
  | _, _, .pushOpAssign op _ _ b r => pushOpAssign_net op b r
  | _, _, .pushIncDec op _ b => pushIncDec_net op b
  | _, _, .assignIncDec i op _ l _ => assignIncDec_net i op l
  | _, _, .assignLocalPush i b => assignLocalPush_net i b
  | _, _, .push b v _ => push_net b v
  | _, _, .pop b => pop_net b
  | _, _, .transfer r a => transfer_net r a
  | _, _, .send pv r a _ => send_net pv r a
  | _, _, .declMem R _ init _ hm => declMem_net R init hm
  | _, _, .rebindMem i r => rebindMem_net i r
  | _, _, .assignFromMem l p => assignFromMem_net l p
  | _, _, .assignMem l r => assignMem_net l r
  | _, _, .delete l => delete_net l
  | _, _, .deleteMem p _ => deleteMem_net p
  | _, _, .assignNew l n h => assignNew_net l n h
  | _, _, .ite c thn els => ite_net c _ _ (Prog.byEntry thn) (Prog.byEntry els)
  | _, _, .require c => require_net c
  | _, _, .assert c => assert_net c
  | _, _, .revert => fun _ _ _ => .error _
  | _, _, .assumeFalse => fun _ _ _ => .error _
  | _, _, .call _ args ret body => call_net args ret _ (Prog.byEntry body)
  | _, _, .callReceiver _ args r body op => callReceiver_net args r _ op (Prog.byEntry body)
  | _, _, .callReceiverPush _ args r body code value =>
    callReceiverPush_net args r _ _ value (Prog.byEntry body) (Prog.byEntry code)
  | _, _, .tryCall call rets ok err code pnc other sargs sbody self =>
    tryCall_net call rets _ _ code _ _ sargs _ self (Prog.byEntry ok) (Prog.byEntry err) (Prog.byEntry pnc)
      (Prog.byEntry other) (Prog.byEntry sbody)
  | _, _, .loop _ c body => loop_net c _ (Prog.byEntry body)
  | _, _, .block body => block_net _ (Prog.byEntry body)
  | _, _, .callRec _ _ args ret body => call_net args ret _ (Prog.byEntry (body ()))
  | _, _, .revertData d => revertData_net d
  | _, _, .catchData c rets sargs sbody self kind _ body =>
    catchData_net c rets sargs _ self kind _ (Prog.byEntry sbody) (Prog.byEntry body)

theorem Prog.byEntry : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → ByEntry (Prog.runC P)
  | _, _, .nil => fun _ n h => .ok ⟨n, h, rfl⟩
  | _, _, .cons s P => seq_net (Stmt.byEntry s) (Prog.byEntry P)

end

/-- **A run reads the ledger through its entries only.** From a ledger with the
same entries it halts alike, or ends in the same state but for a ledger with the same entries. -/
theorem run_sameNet (P : Prog C Γ Γ') {σ : State C Γ} {n : Ledger} (h : SameNet n σ.net) :
    Both Near (P.run σ) (P.run (σ.setNet n)) := by
  show Both Near (Prog.runR P σ) (Prog.runR P (σ.setNet n))
  rw [Prog.runR_eq]
  exact Prog.byEntry P σ n h

/-- info: 'Solidity.MachineSpec.run_sameNet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_sameNet

end Solidity.MachineSpec
