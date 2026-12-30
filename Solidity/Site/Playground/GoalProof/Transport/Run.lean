import Solidity.Site.Playground.GoalProof.Transport.Eval

/-! # Single statements carried to a contract with other functions

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-contract-transport`).
`Comm F F'`: from the mapped state, `F'` halts as `F` does, or ends in `F`'s
outcome mapped. Lemmas for the statements that run no program; the rest, and
`stmt_run` and `prog_run`, come after. -/

namespace Solidity.Site.Playground.GoalProof.Transport

open Solidity

variable {C : Contract} (fs : List (Name × FunDecl)) {Γ Γ' : Ctx} {H : HTy}

/-- `F'` over `withFuns C fs` does what `F` does, carried over. -/
def Comm (F : TStep C Γ Γ') (F' : TStep (withFuns C fs) Γ Γ') : Prop :=
  ∀ σ, F' (state fs σ) = (F σ).map (out fs)

variable {fs}

theorem comm_seq {Γ₁ : Ctx} {F : TStep C Γ Γ₁} {F' : TStep (withFuns C fs) Γ Γ₁}
    {G : TStep C Γ₁ Γ'} {G' : TStep (withFuns C fs) Γ₁ Γ'} (hF : Comm fs F F') (hG : Comm fs G G') :
    Comm fs (TRun.seq F G) (TRun.seq F' G') := by
  intro σ
  unfold TRun.seq
  rw [hF σ]
  cases F σ with
  | error => rfl
  | ok o =>
    show Except.map _ (G' (state fs o.st)) = Except.map _ (Except.map _ (G o.st))
    rw [hG o.st]
    cases G o.st <;> rfl

theorem ok_out {τ : State C Γ} {τ' : State (withFuns C fs) Γ} (h : τ' = state fs τ)
    (e' : H <+: τ'.H) (e : H <+: τ.H) :
    (Except.ok ⟨τ', e'⟩ : TRes (Out (withFuns C fs) H Γ)) =
      (Except.ok ⟨τ, e⟩ : TRes (Out C H Γ)).map (out fs) := by
  subst h; rfl

/-- A scope's end, carried over; the growth of the heap before it kept. -/
theorem map_scope {Δ : Ctx} (h : Ext Γ Δ) {H' : HTy} (f : ∀ {H₁ : HTy}, H' <+: H₁ → H <+: H₁)
    {r : TRes (Out C H' Δ)} {r' : TRes (Out (withFuns C fs) H' Δ)} (hr : r' = r.map (out fs)) :
    (r'.map fun o => (⟨o.st.drop h, f o.ext⟩ : Out (withFuns C fs) H Γ)) =
      (r.map fun o => (⟨o.st.drop h, f o.ext⟩ : Out C H Γ)).map (out fs) := by
  subst hr
  cases r with
  | error => rfl
  | ok o => exact congrArg (fun s => Except.ok s) (by simp only [out, drop_state])

variable (fs)

/-! ## Weakening, for the operation after a receiver call -/

mutual

theorem spath_wk {Δ : Ctx} (h : Thin Γ Δ) : {T : Ty} → (b : SPath C Γ T) →
    spath fs (b.wk h) = (spath fs b).wk h
  | _, .alias _ => rfl
  | _, .loc l => congrArg SPath.loc (loc_wk h l)

theorem loc_wk {Δ : Ctx} (h : Thin Γ Δ) : {T : Ty} → (l : Loc C Γ T) →
    loc fs (l.wk h) = (loc fs l).wk h
  | _, .root _ _ => rfl
  | _, .field b _ _ => by simp only [Loc.wk, loc, spath_wk h b]
  | _, .index _ b i => by simp only [Loc.wk, loc, spath_wk h b, val_wk h i]

theorem mpath_wk {Δ : Ctx} (h : Thin Γ Δ) : {T : Ty} → (b : MPath C Γ T) →
    mpath fs (b.wk h) = (mpath fs b).wk h
  | _, .var _ _ => rfl
  | _, .loc l => congrArg MPath.loc (mloc_wk h l)

theorem mloc_wk {Δ : Ctx} (h : Thin Γ Δ) : {T : Ty} → (l : MLoc C Γ T) →
    mloc fs (l.wk h) = (mloc fs l).wk h
  | _, .field b _ _ => by simp only [MLoc.wk, mloc, mpath_wk h b]
  | _, .index _ b i => by simp only [MLoc.wk, mloc, mpath_wk h b, val_wk h i]

theorem val_wk {Δ : Ctx} (h : Thin Γ Δ) : {p : PrimTy} → (v : Val C Γ p) →
    val fs (v.wk h) = (val fs v).wk h
  | _, .simple s => by cases s <;> rfl
  | _, .read l => by simp only [Val.wk, val, loc_wk h l]
  | _, .binop _ _ _ a b => by simp only [Val.wk, val, val_wk h a, val_wk h b]
  | _, .unop _ _ _ a => by simp only [Val.wk, val, val_wk h a]
  | _, .ternary c a b => by simp only [Val.wk, val, val_wk h c, val_wk h a, val_wk h b]
  | _, .readMem l => by simp only [Val.wk, val, mloc_wk h l]
  | _, .len b _ => by simp only [Val.wk, val, spath_wk h b]
  | _, .mlen b _ => by simp only [Val.wk, val, mpath_wk h b]
  | _, .modular _ a b k => by simp only [Val.wk, val, val_wk h a, val_wk h b, val_wk h k]
  | _, .hash _ b _ => by simp only [Val.wk, val, mpath_wk h b]

end

theorem src_wk {Δ : Ctx} (h : Thin Γ Δ) {T : Ty} (r : Src C Γ T) :
    src fs (r.wk h) = (src fs r).wk h := by
  cases r <;> simp only [Src.wk, src, val_wk, spath_wk, mpath_wk]

theorem receiverOp_wk {Δ : Ctx} (h : Thin Γ Δ) {E : Ty} (op : ReceiverOp C Γ E) :
    receiverOp fs (op.wk h) = (receiverOp fs op).wk h := by
  cases op with
  | pop => rfl
  | push v => cases v <;> simp only [ReceiverOp.wk, receiverOp, Option.map, src_wk]

/-! ## Writes -/

section Writes

variable (σ : State C Γ)

theorem opStoreT_state (op : BinOp) {p : PrimTy} (r : SRef C (.prim p)) (v : p.Denote) :
    opStoreT (state fs σ) op (sref fs r) v = (opStoreT σ op r v).map (out fs) := by
  simp only [opStoreT, TRes.map_bind]; rfl

theorem opMemT_state (op : BinOp) {p : PrimTy} (a : MAddr σ.H (.prim p)) (v : p.Denote) :
    opMemT (state fs σ) op a v = (opMemT σ op a v).map (out fs) := by
  simp only [opMemT, TRes.map_bind]; rfl

theorem bumpStoreT_state (op : IncDec) {p : PrimTy} (r : SRef C (.prim p)) :
    bumpStoreT (state fs σ) op (sref fs r) =
      (bumpStoreT σ op r).map fun x => (out fs x.1, x.2) := by
  simp only [bumpStoreT, TRes.map_bind]; rfl

theorem bumpMemT_state (op : IncDec) {p : PrimTy} (a : MAddr σ.H (.prim p)) :
    bumpMemT (state fs σ) op a = (bumpMemT σ op a).map fun x => (out fs x.1, x.2) := by
  simp only [bumpMemT, TRes.map_bind]; rfl

theorem opLoc_storeT (op : BinOp) {p : PrimTy} (l : OpLoc C Γ p) (v : p.Denote) :
    (opLoc fs l).storeT (state fs σ) op v = (l.storeT σ op v).map (out fs) := by
  cases l with
  | «local» i =>
    simp only [opLoc, OpLoc.storeT, TRes.map_bind, state, get_env, den]
    exact bindT_congr fun n => ok_out (setLocal_state fs σ i n) _ _
  | root r h => exact opStoreT_state fs σ op (SRef.ofRoot r h) v
  | field b f h =>
    show (loc fs (.field b f h)).resolveT _ >>= _ = _
    simp only [OpLoc.storeT, loc_resolveT, map_bindT, TRes.map_bind, opStoreT_state]
  | index it b i =>
    show (loc fs (.index it b (.simple i))).resolveT _ >>= _ = _
    simp only [OpLoc.storeT, loc_resolveT, map_bindT, TRes.map_bind, opStoreT_state]
  | mfield b f h =>
    show (mloc fs (.field b f h)).addrT _ >>= _ = _
    simp only [OpLoc.storeT, mloc_addrT, TRes.map_bind, opMemT_state]; rfl
  | mindex a b i =>
    show (mloc fs (.index a b (.simple i))).addrT _ >>= _ = _
    simp only [OpLoc.storeT, mloc_addrT, TRes.map_bind, opMemT_state]; rfl

theorem opLoc_bumpT (op : IncDec) {p : PrimTy} (l : OpLoc C Γ p) :
    (opLoc fs l).bumpT (state fs σ) op = (l.bumpT σ op).map fun x => (out fs x.1, x.2) := by
  cases l with
  | «local» i =>
    simp only [opLoc, OpLoc.bumpT, TRes.map_bind, state, get_env, den]
    refine bindT_congr fun n => ?_
    exact congrArg (fun r : TRes (Out (withFuns C fs) σ.H Γ) => r.map fun o =>
        (o, if op.isPre then n else TEnv.get i σ.env))
      (ok_out (setLocal_state fs σ i n) (List.prefix_refl _) (List.prefix_refl _))
  | root r h => exact bumpStoreT_state fs σ op (SRef.ofRoot r h)
  | field b f h =>
    show (loc fs (.field b f h)).resolveT _ >>= _ = _
    simp only [OpLoc.bumpT, loc_resolveT, map_bindT, TRes.map_bind, bumpStoreT_state]
  | index it b i =>
    show (loc fs (.index it b (.simple i))).resolveT _ >>= _ = _
    simp only [OpLoc.bumpT, loc_resolveT, map_bindT, TRes.map_bind, bumpStoreT_state]
  | mfield b f h =>
    show (mloc fs (.field b f h)).addrT _ >>= _ = _
    simp only [OpLoc.bumpT, mloc_addrT, TRes.map_bind, bumpMemT_state]; rfl
  | mindex a b i =>
    show (mloc fs (.index a b (.simple i))).addrT _ >>= _ = _
    simp only [OpLoc.bumpT, mloc_addrT, TRes.map_bind, bumpMemT_state]; rfl

end Writes

theorem allocG_state (σ : State C Γ) (R : RefTy) (hm : (Ty.ref R).mapFree = true) :
    (state fs σ).allocDefaultG R hm = grew fs (σ.allocDefaultG R hm) := grow_state fs σ _

/-! ## Statements without a sub-program -/

theorem assign_run {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) :
    Comm fs (TRun.assign l r) (TRun.assign (loc fs l) (src fs r)) := fun σ => by
  simp only [TRun.assign, src_valueT, loc_resolveT, map_bindT, TRes.map_bind]; rfl

theorem rebind_run {R : RefTy} (i : Idx Γ (.alias R)) (r : ARhs C Γ R) :
    Comm fs (TRun.rebind i r) (TRun.rebind i (arhs fs r)) := fun σ => by
  simp only [TRun.rebind, arhs_evalT, map_bindT, TRes.map_bind]
  exact bindT_congr fun x => ok_out
    (setLocal_state fs (σ.withStorage x.1) i (some x.2)) _ _

theorem assignLocal_run {p : PrimTy} (i : Idx Γ (.val p)) (r : Val C Γ p) :
    Comm fs (TRun.assignLocal i r) (TRun.assignLocal i (val fs r)) := fun σ => by
  simp only [TRun.assignLocal, val_evalT, TRes.map_bind]
  exact bindT_congr fun v => ok_out (setLocal_state fs σ i v) _ _

theorem declLocal_run (p : PrimTy) (init : Option (Val C Γ p)) :
    Comm fs (TRun.declLocal p init) (TRun.declLocal p (init.map (val fs))) := fun σ => by
  cases init with
  | none => rfl
  | some e => simp only [TRun.declLocal, Option.map, val_evalT, TRes.map_bind]; rfl

theorem declStorage_run (R : RefTy) (init : Option (ARhs C Γ R)) :
    Comm fs (TRun.declStorage R init) (TRun.declStorage R (init.map (arhs fs))) := fun σ => by
  cases init with
  | none => rfl
  | some e => simp only [TRun.declStorage, Option.map, arhs_evalT, map_bindT, TRes.map_bind]; rfl

theorem opAssign_run {p : PrimTy} (op : BinOp) (l : OpLoc C Γ p) (r : Val C Γ p) :
    Comm fs (TRun.opAssign op l r) (TRun.opAssign op (opLoc fs l) (val fs r)) := fun σ => by
  simp only [TRun.opAssign, val_evalT, opLoc_storeT, TRes.map_bind]

theorem incDec_run {p : PrimTy} (op : IncDec) (l : OpLoc C Γ p) :
    Comm fs (TRun.incDec op l) (TRun.incDec op (opLoc fs l)) := fun σ => by
  simp only [TRun.incDec, opLoc_bumpT, map_bindT, TRes.map_bind]; rfl

theorem assignIncDec_run {p : PrimTy} (i : Idx Γ (.val p)) (op : IncDec) (l : OpLoc C Γ p) :
    Comm fs (TRun.assignIncDec i op l) (TRun.assignIncDec i op (opLoc fs l)) := fun σ => by
  simp only [TRun.assignIncDec, opLoc_bumpT, map_bindT, TRes.map_bind]
  exact bindT_congr fun x => ok_out (setLocal_state fs x.1.st i x.2) _ _

theorem push_run {E : Ty} (b : SPath C Γ (.array E)) (v : Option (Src C Γ E)) :
    Comm fs (TRun.push b v) (TRun.push (spath fs b) (v.map (src fs))) := fun σ => by
  simp only [TRun.push, spath_resolveT, map_bindT, TRes.map_bind]
  refine bindT_congr fun r => ?_
  cases v <;> simp only [Option.map, src_valueT, TRes.map_bind] <;>
    refine bindT_congr fun x => ?_ <;>
    show (if σ.storage.full r then _ else _) = Except.map _ (if σ.storage.full r then _ else _) <;>
    split <;> (try rw [TRes.map_bind]) <;> rfl

theorem assignLocalPush_run {p : PrimTy} (i : Idx Γ (.val p)) (b : SPath C Γ (.array (.prim p))) :
    Comm fs (TRun.assignLocalPush i b) (TRun.assignLocalPush i (spath fs b)) := fun σ => by
  have h := push_run fs b none σ
  simp only [Option.map] at h
  simp only [TRun.assignLocalPush, h, map_bindT, TRes.map_bind]
  exact bindT_congr fun o => ok_out (setLocal_state fs o.st i (PrimTy.dflt p)) _ _

theorem pushOpAssign_run {p : PrimTy} (op : BinOp) (b : SPath C Γ (.array (.prim p)))
    (r : Val C Γ p) :
    Comm fs (TRun.pushOpAssign op b r) (TRun.pushOpAssign op (spath fs b) (val fs r)) := fun σ => by
  simp only [TRun.pushOpAssign, val_evalT, spath_resolveT, map_bindT, TRes.map_bind]
  refine bindT_congr fun v => bindT_congr fun r => ?_
  show (if σ.storage.full r then _ else _) = Except.map _ (if σ.storage.full r then _ else _)
  split
  · rfl
  · simp only [TRes.map_bind]
    exact bindT_congr fun x =>
      opStoreT_state fs (σ.withStorage x.1) op (r.index (.arr .dyn) x.2) v

theorem pushIncDec_run {p : PrimTy} (op : IncDec) (b : SPath C Γ (.array (.prim p))) :
    Comm fs (TRun.pushIncDec op b) (TRun.pushIncDec op (spath fs b)) := fun σ => by
  simp only [TRun.pushIncDec, spath_resolveT, map_bindT, TRes.map_bind]
  refine bindT_congr fun r => ?_
  show (if σ.storage.full r then _ else _) = Except.map _ (if σ.storage.full r then _ else _)
  split
  · rfl
  · simp only [TRes.map_bind]
    refine bindT_congr fun x => ?_
    have h := bumpStoreT_state fs (σ.withStorage x.1) op (r.index (.arr .dyn) x.2)
    exact (congrArg (· >>= fun y => pure y.1) h).trans (map_bindT _ _ _)

theorem pop_run {E : Ty} (b : SPath C Γ (.array E)) :
    Comm fs (TRun.pop b) (TRun.pop (spath fs b)) := fun σ => by
  simp only [TRun.pop, spath_resolveT, map_bindT, TRes.map_bind]; rfl

theorem transfer_run (r a : Val C Γ .uint) :
    Comm fs (TRun.transfer r a) (TRun.transfer (val fs r) (val fs a)) := fun σ => by
  simp only [TRun.transfer, val_evalT, TRes.map_bind]
  refine bindT_congr fun addr => bindT_congr fun amt => ?_
  show (if σ.canPay addr amt then _ else _) = Except.map _ (if σ.canPay addr amt then _ else _)
  split <;> rfl

theorem send_run (pv : Idx Γ (.val .bool)) (r a : Val C Γ .uint) :
    Comm fs (TRun.send pv r a) (TRun.send pv (val fs r) (val fs a)) := fun σ => by
  simp only [TRun.send, val_evalT, TRes.map_bind]
  refine bindT_congr fun addr => bindT_congr fun amt => ?_
  exact ok_out (setLocal_state fs { σ with
    net := if σ.canPay addr amt then (σ.pay addr amt.1).net else σ.net
    selfBalance := if σ.canPay addr amt then (σ.pay addr amt.1).selfBalance else σ.selfBalance }
    pv (σ.canPay addr amt)) _ _

theorem declMem_run (R : RefTy) (init : Option (MRhs C Γ R)) (hm : (Ty.ref R).mapFree = true) :
    Comm fs (TRun.declMem R init hm) (TRun.declMem R (init.map (mrhs fs)) hm) := fun σ => by
  cases init with
  | none => exact congrArg (fun g : Grew (withFuns C fs) Γ σ.H (HRef · R) =>
      (Except.ok ⟨g.st.push (t := .mem R) (some g.val), g.ext⟩ :
        TRes (Out _ σ.H _))) (allocG_state fs σ R hm)
  | some r => simp only [TRun.declMem, Option.map, mrhs_evalT, map_bindT, TRes.map_bind]; rfl

theorem rebindMem_run {R : RefTy} (i : Idx Γ (.mem R)) (r : MRhs C Γ R) :
    Comm fs (TRun.rebindMem i r) (TRun.rebindMem i (mrhs fs r)) := fun σ => by
  simp only [TRun.rebindMem, mrhs_evalT, map_bindT, TRes.map_bind]
  exact bindT_congr fun g => ok_out (setLocal_state fs g.st i (some g.val)) _ _

theorem assignFromMem_run {R : RefTy} (l : Loc C Γ (.ref R)) (p : MPath C Γ (.ref R)) :
    Comm fs (TRun.assignFromMem l p) (TRun.assignFromMem (loc fs l) (mpath fs p)) := fun σ => by
  simp only [TRun.assignFromMem, mpath_mvalT, loc_resolveT, map_bindT, TRes.map_bind]; rfl

theorem assignMem_run {T : Ty} (l : MLoc C Γ T) (r : MSrc C Γ T) :
    Comm fs (TRun.assignMem l r) (TRun.assignMem (mloc fs l) (msrc fs r)) := fun σ => by
  simp only [TRun.assignMem, msrc_mvalT, mloc_addrT, TRes.map_bind]; rfl

theorem delete_run {T : Ty} (l : Loc C Γ T) :
    Comm fs (TRun.delete l) (TRun.delete (loc fs l)) := fun σ => by
  simp only [TRun.delete, loc_resolveT, map_bindT, TRes.map_bind]; rfl

/-- `delete` of a memory reference after its fresh object `g` (`TRun.clearT`). -/
def clearAt {C : Contract} {R : RefTy} (g : Grew C Γ H (HRef · R)) (a : MAddr H (.ref R)) :
    TRes (Out C H Γ) :=
  (TRes.ofOpt (g.st.heap.writeAddr (T := .ref R) (a.wk g.ext) g.val)).map
    fun hp => ⟨g.st.withHeap hp, g.ext⟩

theorem clearT_eq {C : Contract} (σ : State C Γ) {R : RefTy} (a : MAddr σ.H (.ref R))
    (hm : (Ty.ref R).mapFree = true) :
    TRun.clearT σ a hm = clearAt (σ.allocDefaultG R hm) a := by
  simp only [TRun.clearT, clearAt]
  split <;> rename_i h <;> rw [h] <;> rfl

theorem clearT_state (σ : State C Γ) : {T : Ty} → (a : MAddr σ.H T) → (hm : T.mapFree = true) →
    TRun.clearT (state fs σ) a hm = (TRun.clearT σ a hm).map (out fs)
  | .prim _, a, _ => by simp only [TRun.clearT, TRes.map_bind]; rfl
  | .ref R, a, hm => by
    rw [clearT_eq, clearT_eq]
    refine (congrArg (clearAt · a) (allocG_state fs σ R hm)).trans ?_
    unfold clearAt
    generalize hx : TRes.ofOpt (Heap.writeAddr (σ.allocDefaultG R hm).st.heap _ _) = x
    exact (congrArg (Except.map _) hx).trans (by cases x <;> rfl)

theorem deleteMem_run {T : Ty} (p : MPath C Γ T) :
    Comm fs (TRun.deleteMem p) (TRun.deleteMem (mpath fs p)) := fun σ => by
  cases p with
  | var i hm =>
    refine (congrArg (fun g : Grew (withFuns C fs) Γ σ.H (HRef · _) =>
      (Except.ok ⟨g.st.setLocal i (some g.val), g.ext⟩ : TRes (Out _ σ.H Γ)))
      (allocG_state fs σ _ hm)).trans ?_
    exact ok_out (setLocal_state fs (σ.allocDefaultG _ hm).st i
      (some (σ.allocDefaultG _ hm).val)) _ _
  | loc l => simp only [mpath, TRun.deleteMem, mloc_addrT, TRes.map_bind, clearT_state]; rfl

theorem newWrite_grew {R : RefTy} (l : NewLhs C Γ R) (g : Grew C Γ H (MVal · (.ref R))) :
    TRun.newWrite (newLhs fs l) (grew fs g) = (TRun.newWrite l g).map (out fs) := by
  cases l <;> simp only [newLhs, TRun.newWrite, grew, loc_resolveT, mloc_addrT, map_bindT,
    TRes.map_bind] <;> rfl

theorem assignNew_run {R : RefTy} (l : NewLhs C Γ R) (n : Simple C Γ .uint)
    (h : R.newArrOk = true) :
    Comm fs (TRun.assignNew l n h) (TRun.assignNew (newLhs fs l) (simple fs n) h) := fun σ => by
  rw [TRun.assignNew_eq, TRun.assignNew_eq, simple_evalT]
  exact (congrArg (TRun.newWrite (newLhs fs l)) (grow_state fs σ _)).trans (newWrite_grew fs l _)

theorem require_run (c : Val C Γ .bool) :
    Comm fs (TRun.require c) (TRun.require (val fs c)) := fun σ => by
  simp only [TRun.require, val_evalT, TRes.map_bind]
  exact bindT_congr fun v => by cases v <;> rfl

theorem assert_run (c : Val C Γ .bool) :
    Comm fs (TRun.assert c) (TRun.assert (val fs c)) := fun σ => by
  simp only [TRun.assert, val_evalT, TRes.map_bind]
  exact bindT_congr fun v => by cases v <;> rfl

theorem revertData_run (d : List (RevPart C Γ)) :
    Comm fs (TRun.revertData d) (TRun.revertData (d.map (revPart fs))) := fun σ => by
  simp only [TRun.revertData, List.mapM_map, Function.comp_def, revPart_evalT, TRes.map_bind]; rfl

theorem receiverOp_run {E : Ty} (op : ReceiverOp C Γ E) (b : SPath C Γ (.array E)) :
    Comm fs (TRun.receiverOp op b) (TRun.receiverOp (receiverOp fs op) (spath fs b)) := by
  cases op with
  | push v _ => exact push_run fs b v
  | pop => exact pop_run fs b

end Solidity.Site.Playground.GoalProof.Transport
