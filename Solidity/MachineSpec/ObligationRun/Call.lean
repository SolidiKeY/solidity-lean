import Solidity.Calculus.Deploy
import Solidity.Calculus.LifetimeMachine
import Solidity.MachineSpec.LifetimeCompose
import Solidity.MachineSpec.ObligationRun.Pieces
import Solidity.Semantics.Surface.LowerCorrect.TurnMatch

/-!
# A valid obligation holds of every call

For a payable function called with no value the update of the obligation adds a ledger
entry `0` for an unlisted sender where `World.enter` adds none, and its clauses are
read past the snapshots it declares.

* `alike`: a compiled clause says the same of two states that differ in more locals
  and in which addresses the ledger lists at `0`; where its context has no memory
  reference, in the memory too.
* `prog_blind`: a program ends alike from two ledgers that differ in which addresses
  they list at `0`.
* `callHolds`: `CallHolds Ensured`, as `LifetimeCompose.lean` states it. The run is
  the one the obligation's modal speaks of (`Past.chain_run`), from the state its
  update reaches (`enters`).

This proves one hypothesis of `Solidity.Goals.machineLifetime`; the others, and the
goal `Solidity.Goals.machineSpecs`, stay open here.
-/

namespace Solidity.MachineSpec

open Lifetime Semantics

namespace Call

variable {C : Contract}

/-! ## States a clause cannot tell apart -/

/-- Two ledgers with one entry for every address, `0` where it is unlisted. -/
def Booked (N N' : Ledger) : Prop := ∀ a, (lookupBy a N).getD 0 = (lookupBy a N').getD 0

/-- The state with another ledger. -/
abbrev swap {Γ : Ctx} (σ : State C Γ) (N : Ledger) : State C Γ := { σ with net := N }

section Terms

variable {Γ : Ctx}

theorem eval_swap (σ : State C Γ) {N : Ledger} (e : Booked σ.net N) :
    {s : Srt} → (x : Tm C Γ s) → x.eval (swap σ N) = x.eval σ
  | _, .pvV _ | _, .pvP _ | _, .pvS _ | _, .pvI _ | _, .pvZ _ => rfl
  | _, .netOf i a => congrArg (Option.bind · (Tm.netOfT (TEnv.get i σ.env))) (eval_swap σ e a)
  | _, .app0 o => by cases o <;> first | rfl | (rename_i k; cases k <;> rfl)
  | _, .app1 o a => by
    show o.eval (swap σ N).glob (a.eval (swap σ N)) = o.eval σ.glob (a.eval σ)
    rw [eval_swap σ e a]
    cases o <;> first
      | rfl
      | exact congrArg (Option.map · (a.eval σ)) (funext fun n => (e n).symm)
  | _, .app2 o a b =>
    (congr (congrArg (o.eval (swap σ N).glob) (eval_swap σ e a)) (eval_swap σ e b)).trans
      (by cases o <;> rfl)
  | _, .app3 o a b c =>
    (congr (congr (congrArg (o.eval (swap σ N).glob) (eval_swap σ e a)) (eval_swap σ e b))
      (eval_swap σ e c)).trans (by cases o <;> rfl)

end Terms

/-! ## A run does not see how the ledger lists a `0` -/

section Blind

variable {Γ Γ' : Ctx}

section Values

variable (σ : State C Γ) (N : Ledger)

theorem simple_swap : {p : PrimTy} → (s : Simple C Γ p) → s.evalT (swap σ N) = s.evalT σ
  | _, .lit .. | _, .bool _ | _, .local _ => rfl
  | _, .env k _ => by cases k <;> rfl

mutual
theorem spath_swap : {T : Ty} → (b : SPath C Γ T) → b.resolveT (swap σ N) = b.resolveT σ
  | _, .alias _ => by simp only [SPath.resolveT]; split <;> rfl
  | _, .loc l => loc_swap l
theorem loc_swap : {T : Ty} → (l : Loc C Γ T) → l.resolveT (swap σ N) = l.resolveT σ
  | _, .root .. => rfl
  | _, .field b .. => by simp only [Loc.resolveT, spath_swap b]
  | _, .index _ b i => by simp only [Loc.resolveT, spath_swap b, val_swap i]
theorem mpath_swap : {T : Ty} → (b : MPath C Γ T) → b.mvalT (swap σ N) = b.mvalT σ
  | _, .var .. => by simp only [MPath.mvalT]; split <;> rfl
  | _, .loc l => by simp only [MPath.mvalT, mloc_swap l]
theorem mloc_swap : {T : Ty} → (l : MLoc C Γ T) → l.addrT (swap σ N) = l.addrT σ
  | _, .field b .. => by simp only [MLoc.addrT, mpath_swap b]
  | _, .index _ b i => by simp only [MLoc.addrT, mpath_swap b, val_swap i]
theorem val_swap : {p : PrimTy} → (v : Val C Γ p) → v.evalT (swap σ N) = v.evalT σ
  | _, .simple s => congrArg Except.ok (simple_swap σ N s)
  | _, .read l => by simp only [Val.evalT, loc_swap l]
  | _, .binop _ _ _ a b => by simp only [Val.evalT, val_swap a, val_swap b]
  | _, .unop _ _ _ a => by simp only [Val.evalT, val_swap a]
  | _, .ternary c a b => by simp only [Val.evalT, val_swap c, val_swap a, val_swap b]
  | _, .readMem l => by simp only [Val.evalT, mloc_swap l]
  | _, .len b _ => by simp only [Val.evalT, spath_swap b]
  | _, .mlen b _ => by simp only [Val.evalT, mpath_swap b]
  | _, .modular _ a b k => by simp only [Val.evalT, val_swap a, val_swap b, val_swap k]
  | _, .hash _ b _ => by simp only [Val.evalT, mpath_swap b]
end

theorem src_swap {T : Ty} : (s : Src C Γ T) → s.valueT (swap σ N) = s.valueT σ
  | .val v => by simp only [Src.valueT, val_swap]
  | .copy .. | .fixedCopy .. => by simp only [Src.valueT, spath_swap]
  | .copyMem _ | .fixedCopyMem .. => by simp only [Src.valueT, mpath_swap]
theorem msrc_swap {T : Ty} : (s : MSrc C Γ T) → s.mvalT (swap σ N) = s.mvalT σ
  | .val v => val_swap σ N v
  | .ref p => mpath_swap σ N p
theorem arhs_swap {R : RefTy} : (r : ARhs C Γ R) → r.evalT (swap σ N) = r.evalT σ
  | .path _ | .push .. => by simp only [ARhs.evalT, spath_swap]
theorem key_swap (c : ExtCall C Γ) : c.keyT (swap σ N) = c.keyT σ := by
  simp only [ExtCall.keyT, simple_swap]
theorem args_swap : {ps : Ctx} → (as : Args C Γ ps) → as.evalT (swap σ N) = as.evalT σ
  | _, .nil => rfl
  | _, .snoc as _ _ e => by
    show (as.evalT (swap σ N) >>= fun r => e.evalT (swap σ N) >>= fun v => _) = _
    rw [args_swap as, val_swap]; rfl
  | _, .snocStorage as _ _ e => by
    show (as.evalT (swap σ N) >>= fun r => e.resolveT (swap σ N) >>= fun v => _) = _
    rw [args_swap as, spath_swap]; rfl
  | _, .snocMemory as _ _ e => by
    show (as.evalT (swap σ N) >>= fun r => e.mvalT (swap σ N) >>= fun v => _) = _
    rw [args_swap as, mpath_swap]; rfl

end Values

theorem Rel.bind {α β γ δ : Type} {S : α → β → Prop} {T : γ → δ → Prop} {x : TRes α} {y : TRes β}
    {f : α → TRes γ} {g : β → TRes δ} (h : TRes.Rel S x y)
    (k : ∀ a b, S a b → TRes.Rel T (f a) (g b)) : TRes.Rel T (x >>= f) (y >>= g) :=
  match x, y, h with
  | .ok a, .ok b, h => k a b h
  | .error _, .error _, h => h

theorem Rel.same {α γ δ : Type} {T : γ → δ → Prop} {x y : TRes α} {f : α → TRes γ} {g : α → TRes δ}
    (h : x = y) (k : ∀ a, TRes.Rel T (f a) (g a)) : TRes.Rel T (x >>= f) (y >>= g) := by
  subst h
  cases x with
  | ok a => exact k a
  | error => rfl

theorem Rel.cases {α β : Type} {S : α → β → Prop} {x : TRes α} {y : TRes β} (h : TRes.Rel S x y) :
    (∃ a b, x = .ok a ∧ y = .ok b ∧ S a b) ∨ ∃ e, x = .error e ∧ y = .error e :=
  match x, y, h with
  | .ok a, .ok b, h => .inl ⟨a, b, rfl, rfl, h⟩
  | .error e, .error _, h => .inr ⟨e, rfl, congrArg _ (Eq.symm h)⟩

/-- One outcome is the other with an equally booked ledger. -/
def Same {H : HTy} (a b : Out C H Γ) : Prop := ∃ N, Booked a.st.net N ∧ b = ⟨swap a.st N, a.ext⟩

/-- `Same`, and the same value. -/
def SameV {H : HTy} {α : Type} (a b : Out C H Γ × α) : Prop := Same a.1 b.1 ∧ a.2 = b.2

/-- `Same`, and the same value over the grown heap. -/
def SameG {H : HTy} {α : HTy → Type} (a b : Grew C Γ H α) : Prop :=
  ∃ N, Booked a.st.net N ∧ b = ⟨swap a.st N, a.ext, a.val⟩

/-- From equally booked ledgers the step ends alike, up to such a ledger. -/
def Blind (s : TStep C Γ Γ') : Prop :=
  ∀ σ N, Booked σ.net N → TRes.Rel Same (s σ) (s (swap σ N))

/-- Follow both runs: the same reads, then the same change of one part. -/
local macro "blind" : tactic => `(tactic|
  repeat' first
    | exact rfl
    | exact ⟨_, ‹Booked _ _›, rfl⟩
    | exact ⟨⟨_, ‹Booked _ _›, rfl⟩, rfl⟩
    | refine Rel.same rfl fun _ => ?_
    | dsimp only
    | split)

theorem mrhs_blind {R : RefTy} (r : MRhs C Γ R) (σ : State C Γ) {N : Ledger} (e : Booked σ.net N) :
    TRes.Rel SameG (r.evalT σ) (r.evalT (swap σ N)) := by
  cases r <;> simp only [MRhs.evalT, mpath_swap, spath_swap] <;> blind

theorem opStore_blind (op : BinOp) {p : PrimTy} (r : SRef C (.prim p)) (v : p.Denote) :
    Blind (Γ := Γ) fun σ => opStoreT σ op r v := fun σ N e => by
  dsimp only [opStoreT]; blind

theorem storeT_blind (op : BinOp) {p : PrimTy} (l : OpLoc C Γ p) (v : p.Denote) :
    Blind fun σ => l.storeT σ op v := fun σ N e => by
  cases l <;> simp only [OpLoc.storeT, loc_swap, mloc_swap, opStoreT, opMemT] <;> blind

theorem bumpStore_blind (op : IncDec) {p : PrimTy} (r : SRef C (.prim p)) (σ : State C Γ)
    {N : Ledger} (e : Booked σ.net N) :
    TRes.Rel SameV (bumpStoreT σ op r) (bumpStoreT (swap σ N) op r) := by
  dsimp only [bumpStoreT]; blind

theorem bumpT_blind (op : IncDec) {p : PrimTy} (l : OpLoc C Γ p) (σ : State C Γ) {N : Ledger}
    (e : Booked σ.net N) : TRes.Rel SameV (l.bumpT σ op) (l.bumpT (swap σ N) op) := by
  cases l <;> simp only [OpLoc.bumpT, loc_swap, mloc_swap, bumpStoreT, bumpMemT] <;> blind

theorem pay_booked (σ : State C Γ) {N : Ledger} (e : Booked σ.net N) (a : PrimTy.uint.Denote)
    (n : Int) : Booked (σ.pay a n).net ((swap σ N).pay a n).net := by
  dsimp only [State.pay]
  split
  · exact e
  · intro b
    by_cases h : a = b
    · subst h; rw [lookupBy_setBy_self, lookupBy_setBy_self, e a]
    · rw [lookupBy_setBy_ne (Ne.symm h), lookupBy_setBy_ne (Ne.symm h), e b]

theorem push_blind {E : Ty} (b : SPath C Γ (.array E)) (v : Option (Src C Γ E)) :
    Blind (TRun.push b v) := fun σ N e => by
  cases v <;> simp only [TRun.push, spath_swap, src_swap] <;> blind

theorem pop_blind {E : Ty} (b : SPath C Γ (.array E)) : Blind (TRun.pop b) := fun σ N e => by
  simp only [TRun.pop, spath_swap]; blind

theorem assignMem_blind {T : Ty} (l : MLoc C Γ T) (r : MSrc C Γ T) : Blind (TRun.assignMem l r) :=
  fun σ N e => by simp only [TRun.assignMem, msrc_swap, mloc_swap]; blind

theorem clear_blind {σ : State C Γ} {N : Ledger} : {T : Ty} → (a : MAddr σ.H T) →
    (h : T.mapFree = true) → Booked σ.net N →
    TRes.Rel Same (TRun.clearT σ a h) (TRun.clearT (swap σ N) a h)
  | .prim _, _, _, e => by dsimp only [TRun.clearT]; blind
  | .ref R, a, hm, e => by
    dsimp only [TRun.clearT]
    split <;> rename_i w <;> split <;> rename_i w' <;> cases w.symm.trans w' <;> blind

theorem declMem_blind (R : RefTy) (init : Option (MRhs C Γ R)) (hm : (Ty.ref R).mapFree = true) :
    Blind (TRun.declMem R init hm) := fun σ N e => by
  cases init with
  | none => exact ⟨_, e, rfl⟩
  | some r =>
    refine Rel.bind (mrhs_blind r σ e) fun _ _ h => ?_
    obtain ⟨N, e, rfl⟩ := h
    exact ⟨N, e, rfl⟩

/-- Equally booked outcomes stay so under one change of both. -/
theorem Rel.out {H H' : HTy} {Δ : Ctx} {x y : TRes (Out C H Γ)} (h : TRes.Rel Same x y)
    {f g : Out C H Γ → Out C H' Δ} (k : ∀ a N, Booked a.st.net N → Same (f a) (g ⟨swap a.st N, a.ext⟩)) :
    TRes.Rel Same (x.map f) (y.map g) := by
  rcases Rel.cases h with ⟨a, _, rfl, rfl, N, e, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact k a N e
  · rfl

theorem revPart_swap (σ : State C Γ) (N : Ledger) : (p : RevPart C Γ) →
    p.evalT (swap σ N) = p.evalT σ
  | .bytes _ | .sel _ => rfl
  | .word v => by simp only [RevPart.evalT, val_swap]
  | .mem kind src => by simp only [RevPart.evalT, mpath_swap]

theorem ite_blind {Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) {thn : TStep C Γ Γ₁}
    (h₂ : Ext Γ Γ₂) {els : TStep C Γ Γ₂} (b₁ : Blind thn) (b₂ : Blind els) :
    Blind (TRun.ite c h₁ thn h₂ els) := fun σ N e =>
  Rel.same (val_swap σ N c).symm fun v => by
    dsimp only
    split
    · exact Rel.out (b₁ σ N e) fun _ N e => ⟨N, e, rfl⟩
    · exact Rel.out (b₂ σ N e) fun _ N e => ⟨N, e, rfl⟩

theorem block_blind {Γ₁ : Ctx} (h : Ext Γ Γ₁) {body : TStep C Γ Γ₁} (b : Blind body) :
    Blind (TRun.block h body) := fun σ N e =>
  Rel.out (b σ N e) fun _ N e => ⟨N, e, rfl⟩

theorem seq_blind {Γ₁ Γ₂ : Ctx} {s : TStep C Γ Γ₁} {P : TStep C Γ₁ Γ₂} (b : Blind s)
    (b' : Blind P) : Blind (TRun.seq s P) := fun σ N e => by
  unfold TRun.seq
  rcases Rel.cases (b σ N e) with ⟨o, _, hx, hy, N, e, rfl⟩ | ⟨_, hx, hy⟩ <;> rw [hx, hy]
  · exact Rel.out (b' o.st N e) fun _ N e => ⟨N, e, rfl⟩
  · rfl

theorem loop_blind {Γ₁ : Ctx} (c : Val C Γ .bool) (h : Ext Γ Γ₁) {body : TStep C Γ Γ₁}
    (b : Blind body) : Blind (TRun.loop c h body) := fun σ N e => by
  refine TLoop.run_rel (α := Out C σ.H Γ) (β := Out C σ.H Γ) (R := Same) (S := Same)
    ?_ ?_ (fun _ _ h _ => h) ⟨N, e, rfl⟩
  · rintro a _ ⟨N, _, rfl⟩
    exact (val_swap a.st N c).symm
  · rintro a _ ⟨N, e, rfl⟩ _
    exact Rel.out (b a.st N e) fun _ N e => ⟨N, e, rfl⟩

theorem rets_same {ps : Ctx} (N : Ledger) : {ρ : Ctx} → (bs : RetBinders ρ) → (τ : State C ps) →
    bs.enterT (swap τ N) = ⟨swap (bs.enterT τ).st N, (bs.enterT τ).ext⟩ ∧ (bs.enterT τ).st.net = τ.net
  | _, .nil, _ => ⟨rfl, rfl⟩
  | _, .snoc (ρ := ρ) bs p _, τ =>
    ⟨congrArg (fun o : Out C τ.H (ρ ++ ps) =>
      (⟨o.st.push (t := .val p) (PrimTy.dflt p), o.ext⟩ : Out C τ.H (.val p :: (ρ ++ ps))))
      (rets_same N bs τ).1, (rets_same N bs τ).2⟩
  | _, .snocMem (ρ := ρ) bs R _ _ hm, τ =>
    ⟨congrArg (fun o : Out C τ.H (ρ ++ ps) =>
      (⟨(o.st.allocDefaultG R hm).st.push (t := .mem R) (some (o.st.allocDefaultG R hm).val),
        o.ext.trans (o.st.allocDefaultG R hm).ext⟩ : Out C τ.H (.mem R :: (ρ ++ ps))))
      (rets_same N bs τ).1, (rets_same N bs τ).2⟩

theorem enter_same {rs Γ' ps : Ctx} (ret : CallRet Γ rs Γ') (τ : State C ps) {N : Ledger}
    (e : Booked τ.net N) : Same (ret.enterT τ) (ret.enterT (swap τ N)) := by
  cases ret
  case rets bs => exact ⟨N, (rets_same N bs τ).2 ▸ e, (rets_same N bs τ).1⟩
  all_goals exact ⟨N, e, rfl⟩

theorem call_blind {ps rs Γf : Ctx} (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (hb : Ext (rs ++ ps) Γf) {body : TStep C (rs ++ ps) Γf} (b : Blind body) :
    Blind (TRun.call args ret hb body) := fun σ N e =>
  Rel.same (args_swap σ N args).symm fun a => by
    obtain ⟨M, e', h⟩ := enter_same ret (σ.withEnv a) (N := N) e
    let F : Out C σ.H (rs ++ ps) → TRes (Out C σ.H Γ') := fun o₁ => do
      let o ← body o₁.st
      pure ⟨o.st.withEnv (ret.leaveT (TEnv.wk (o₁.ext.trans o.ext) Γ σ.env)
        (TEnv.take rs (TEnv.drop hb o.st.env))), o₁.ext.trans o.ext⟩
    show TRes.Rel Same (F (ret.enterT (σ.withEnv a))) (F (ret.enterT (swap (σ.withEnv a) N)))
    rw [h]
    exact Rel.bind (b _ M e') fun _ _ ⟨N, e, h⟩ => by subst h; exact ⟨N, e, rfl⟩

theorem receiverOp_blind {E : Ty} (op : ReceiverOp C Γ E) (b : SPath C Γ (.array E)) :
    Blind (TRun.receiverOp op b) := by
  cases op
  · exact push_blind b _
  · exact pop_blind b

theorem callReceiver_blind {ps Γf : Ctx} {E : Ty} (args : Args C Γ ps) (r : Var)
    (h : Ext ([.alias (.array E)] ++ ps) Γf) {body : TStep C ([.alias (.array E)] ++ ps) Γf}
    (op : ReceiverOp C Γ E) (b : Blind body) : Blind (TRun.callReceiver args r h body op) :=
  fun σ N e => Rel.bind (call_blind args _ h b σ N e) fun a _ ⟨N, e, h⟩ => by
    subst h
    exact Rel.bind (receiverOp_blind _ _ a.st N e) fun _ _ ⟨N, e, h⟩ => by
      subst h; exact ⟨N, e, rfl⟩

theorem callReceiverPush_blind {ps Γf Γv : Ctx} {E : Ty} (args : Args C Γ ps) (r : Var)
    (hb : Ext ([.alias (.array E)] ++ ps) Γf) {body : TStep C ([.alias (.array E)] ++ ps) Γf}
    (he : Ext Γ Γv) {code : TStep C Γ Γv} (value : Src C Γv E) (b : Blind body) (b' : Blind code) :
    Blind (TRun.callReceiverPush args r hb body he code value) :=
  fun σ N e => Rel.bind (call_blind args _ hb b σ N e) fun a _ ⟨N, e, h⟩ => by
    subst h
    refine Rel.out ?_ fun _ N e => ⟨N, e, rfl⟩
    refine Rel.same (spath_swap a.st N _).symm fun ref => ?_
    refine Rel.bind (b' (a.st.drop (.push .refl)) N e) fun a _ ⟨N, e, h⟩ => ?_
    subst h
    refine Rel.same (src_swap a.st N value).symm fun v => ?_
    blind

theorem panicCode_swap (c : ExtCall C Γ) (σ : State C Γ) (N : Ledger) :
    TRun.selfPanicCode c (swap σ N) = TRun.selfPanicCode c σ := by
  simp only [TRun.selfPanicCode, key_swap]

theorem tryCall_blind {ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} (call : ExtCall C Γ) (rets : Binders ρ)
    (h₁ : Ext (ρ ++ Γ) Γ₁) {ok : TStep C (ρ ++ Γ) Γ₁} (h₂ : Ext Γ Γ₂) {err : TStep C Γ Γ₂}
    (code : CodeBinder κ) (h₃ : Ext (κ ++ Γ) Γ₃) {pnc : TStep C (κ ++ Γ) Γ₃} (h₄ : Ext Γ Γ₄)
    {other : TStep C Γ Γ₄} (sargs : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf)
    {sbody : TStep C (ρ ++ ps) Γf} (self : Bool) (b₁ : Blind ok) (b₂ : Blind err) (b₃ : Blind pnc)
    (b₄ : Blind other) (b₅ : Blind sbody) :
    Blind (TRun.tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self) :=
  fun σ N e => by
    have hc := call_blind sargs (.rets rets.toRet) hs b₅ σ N e
    have k₂ := Rel.out (b₂ σ N e) (f := fun o => (⟨o.st.drop h₂, o.ext⟩ : Out C σ.H Γ))
      (g := fun o => ⟨o.st.drop h₂, o.ext⟩) fun _ N e => ⟨N, e, rfl⟩
    have k₄ := Rel.out (b₄ σ N e) (f := fun o => (⟨o.st.drop h₄, o.ext⟩ : Out C σ.H Γ))
      (g := fun o => ⟨o.st.drop h₄, o.ext⟩) fun _ N e => ⟨N, e, rfl⟩
    have k₃ := fun v => Rel.out (b₃ (σ.withEnv (TEnv.append κ v σ.env)) N e)
      (f := fun o => (⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩ : Out C σ.H Γ))
      (g := fun o => ⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩) fun _ N e => ⟨N, e, rfl⟩
    unfold TRun.tryCall
    rw [simple_swap σ N, key_swap σ N, panicCode_swap _ σ N]
    dsimp only
    split
    · exact rfl
    split
    · rcases Rel.cases hc with ⟨o, _, hx, hy, N, e, rfl⟩ | ⟨x, hx, hy⟩ <;> rw [hx, hy]
      · exact Rel.out (b₁ o.st N e) fun _ N e => ⟨N, e, rfl⟩
      · cases x <;> dsimp only <;> first
          | exact k₄ | exact k₃ _ | exact rfl | skip
        split
        · exact k₂
        · split
          · exact k₃ _
          · exact k₄
    · split
      · exact rfl
      · exact Rel.same rfl fun r =>
          Rel.out (b₁ (σ.withEnv (TEnv.append ρ r.1 σ.env)) N e) fun _ N e => ⟨N, e, rfl⟩
      · exact k₂
      · exact k₃ _
      · exact k₄

theorem catchData_blind {ρ ps Γf Γ₁ : Ctx} (c : ExtCall C Γ) (rets : Binders ρ)
    (sargs : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf) {sbody : TStep C (ρ ++ ps) Γf} (self : Bool)
    (kind : CatchKind) (h₁ : Ext (.mem bytesR :: Γ) Γ₁) {body : TStep C (.mem bytesR :: Γ) Γ₁}
    (b : Blind sbody) (b' : Blind body) :
    Blind (TRun.catchData c rets sargs hs sbody self kind h₁ body) := fun σ N e => by
  have hc := call_blind sargs (.rets rets.toRet) hs b σ N e
  refine Rel.same ?_ fun d => ?_
  · unfold TRun.catchBytes
    rw [simple_swap σ N, key_swap σ N, panicCode_swap _ σ N]
    dsimp only
    rcases Rel.cases hc with ⟨_, _, hx, hy, _⟩ | ⟨x, hx, hy⟩ <;> rw [hx, hy]
    cases x <;> rfl
  · dsimp only
    split
    · exact rfl
    · refine Rel.out ?_ fun _ N e => ⟨N, e, rfl⟩
      have lits : ∀ (bs : List UInt8) (i : Nat), Blind (TRun.litWritesT bs i body) := by
        intro bs
        induction bs with
        | nil => exact fun _ => b'
        | cons _ _ ih =>
          intro i
          unfold TRun.litWritesT
          split
          · exact seq_blind (assignMem_blind _ _) (ih _)
          · exact b'
      unfold TRun.litBytesT
      split
      · exact seq_blind (declMem_blind _ _ _) (lits _ _) σ N e
      · exact seq_blind (declMem_blind _ _ _) b' σ N e

mutual

/-- **A statement ends alike from equally booked ledgers.** -/
theorem stmt_blind : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → Blind (Stmt.runC s)
  | _, _, .assign l r => fun σ N e => by
    simp only [Stmt.runC, TRun.assign, src_swap, loc_swap]; blind
  | _, _, .rebind i r => fun σ N e => by simp only [Stmt.runC, TRun.rebind, arhs_swap]; blind
  | _, _, .assignLocal i r => fun σ N e => by simp only [Stmt.runC, TRun.assignLocal, val_swap]; blind
  | _, _, .declLocal p _ init => fun σ N e => by
    cases init <;> simp only [Stmt.runC, TRun.declLocal, val_swap] <;> blind
  | _, _, .declStorage R _ init => fun σ N e => by
    cases init <;> simp only [Stmt.runC, TRun.declStorage, arhs_swap] <;> blind
  | _, _, .opAssign op _ _ l r => fun σ N e =>
    Rel.same (val_swap σ N r).symm fun v => storeT_blind op l v σ N e
  | _, _, .incDec op _ l => fun σ N e =>
    Rel.bind (bumpT_blind op l σ e) fun _ _ h => h.1
  | _, _, .pushOpAssign op _ _ b r => fun σ N e => by
    simp only [Stmt.runC, TRun.pushOpAssign, val_swap, spath_swap, opStoreT]; blind
  | _, _, .pushIncDec op _ b => fun σ N e => by
    simp only [Stmt.runC, TRun.pushIncDec, spath_swap]
    refine Rel.same rfl fun r => ?_
    dsimp only
    split
    · exact rfl
    · exact Rel.same rfl fun x =>
        Rel.bind (bumpStore_blind op _ (σ.withStorage x.1) e) fun _ _ h => h.1
  | _, _, .assignIncDec i op _ l _ => fun σ N e =>
    Rel.bind (bumpT_blind op l σ e) fun ⟨_, _⟩ ⟨_, _⟩ h => by
      obtain ⟨⟨N, e, h⟩, h'⟩ := h
      cases h; cases h'; exact ⟨N, e, rfl⟩
  | _, _, .assignLocalPush i b => fun σ N e =>
    Rel.bind (push_blind b none σ N e) fun _ _ ⟨N, e, h⟩ => by subst h; exact ⟨N, e, rfl⟩
  | _, _, .push b v _ => push_blind b v
  | _, _, .pop b => pop_blind b
  | _, _, .transfer r a => fun σ N e => by
    simp only [Stmt.runC, TRun.transfer, val_swap]
    refine Rel.same rfl fun x => Rel.same rfl fun y => ?_
    have h : (swap σ N).canPay x y = σ.canPay x y := rfl
    rw [h]
    split
    · exact ⟨_, pay_booked σ e x _, rfl⟩
    · exact rfl
  | _, _, .send pv r a _ => fun σ N e => by
    simp only [Stmt.runC, TRun.send, val_swap]
    refine Rel.same rfl fun x => Rel.same rfl fun y => ?_
    refine ⟨_, ?_, rfl⟩
    have h : (swap σ N).canPay x y = σ.canPay x y := rfl
    dsimp only [sendT, State.setLocal]
    rw [h]
    split
    · exact pay_booked σ e x _
    · exact e
  | _, _, .declMem R _ init _ hm => declMem_blind R init hm
  | _, _, .rebindMem i r => fun σ N e =>
    Rel.bind (mrhs_blind r σ e) fun _ _ ⟨N, e, h⟩ => by subst h; exact ⟨N, e, rfl⟩
  | _, _, .assignFromMem l p => fun σ N e => by
    simp only [Stmt.runC, TRun.assignFromMem, mpath_swap, loc_swap]; blind
  | _, _, .assignMem l r => assignMem_blind l r
  | _, _, .delete l => fun σ N e => by simp only [Stmt.runC, TRun.delete, loc_swap]; blind
  | _, _, .deleteMem p _ => fun σ N e => by
    cases p <;> simp only [Stmt.runC, TRun.deleteMem, mloc_swap]
    · blind
    · exact Rel.same rfl fun a => clear_blind a _ e
  | _, _, .assignNew l n h => fun σ N e => by
    simp only [Stmt.runC, TRun.assignNew, simple_swap]
    cases l
    · exact Rel.same (loc_swap _ N _).symm fun _ => by blind
    · exact Rel.same (mloc_swap _ N _).symm fun _ => by blind
  | _, _, .ite c thn els => ite_blind c _ _ (prog_blind thn) (prog_blind els)
  | _, _, .require c => fun σ N e => by simp only [Stmt.runC, TRun.require, val_swap]; blind
  | _, _, .assert c => fun σ N e => by simp only [Stmt.runC, TRun.assert, val_swap]; blind
  | _, _, .revert | _, _, .assumeFalse => fun _ _ _ => rfl
  | _, _, .call _ args ret body => call_blind args ret _ (prog_blind body)
  | _, _, .callReceiver _ args r body op => callReceiver_blind args r _ op (prog_blind body)
  | _, _, .callReceiverPush _ args r body code value =>
    callReceiverPush_blind args r _ _ value (prog_blind body) (prog_blind code)
  | _, _, .tryCall call rets ok err code pnc other sargs sbody self =>
    tryCall_blind call rets _ _ code _ _ sargs _ self (prog_blind ok) (prog_blind err)
      (prog_blind pnc) (prog_blind other) (prog_blind sbody)
  | _, _, .loop _ c body => loop_blind c _ (prog_blind body)
  | _, _, .block body => block_blind _ (prog_blind body)
  | _, _, .callRec _ _ args ret body => call_blind args ret _ (prog_blind (body ()))
  | _, _, .revertData d => fun σ N _ => by
    simp only [Stmt.runC, TRun.revertData, revPart_swap]; blind
  | _, _, .catchData c rets sargs sbody self kind _ body =>
    catchData_blind c rets sargs _ self kind _ (prog_blind sbody) (prog_blind body)

/-- **A program ends alike from equally booked ledgers.** -/
theorem prog_blind : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → Blind (Prog.runC P)
  | _, _, .nil => fun _ N e => ⟨N, e, rfl⟩
  | _, _, .cons s P => seq_blind (stmt_blind s) (prog_blind P)

end

end Blind

/-- info: 'Solidity.MachineSpec.Call.prog_blind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prog_blind

section Terms
variable {Γ : Ctx}

/-- The term reads no memory. -/
def Dry : {s : Srt} → Tm C Γ s → Prop
  | _, .netOf _ a | _, .app1 _ a => Dry a
  | _, .app2 o a b => (match o with
    | .read | .mlen | .hash _ | .copyMem | .anon _ => False
    | _ => True) ∧ Dry a ∧ Dry b
  | _, .app3 _ a b c => Dry a ∧ Dry b ∧ Dry c
  | _, _ => True

end Terms

/-! ## A clause read past more locals -/

section Clauses

/-- What `x` returns, `y` returns too, related by `R`. -/
def Lift {α β : Type} (R : α → β → Prop) (x : Except String α) (y : Except String β) : Prop :=
  ∀ a, x = .ok a → ∃ b, y = .ok b ∧ R a b

theorem Lift.ok {α β : Type} {R : α → β → Prop} {a b} (h : R a b) : Lift R (.ok a) (.ok b) := by
  rintro _ ⟨⟩; exact ⟨_, rfl, h⟩

theorem Lift.error {α β : Type} {R : α → β → Prop} {e : String} {y} : Lift R (.error e) y := nofun

theorem Lift.bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {x y} {f : α → Except String γ}
    {g : β → Except String δ} (h : Lift R x y) (k : ∀ a b, R a b → Lift S (f a) (g b)) :
    Lift S (x >>= f) (y >>= g) := fun c e => by
  obtain ⟨a, rfl, e⟩ := bind_ok e
  obtain ⟨b, rfl, r⟩ := h a rfl
  exact k a b r c e

theorem Lift.same {α γ δ : Type} {S : γ → δ → Prop} {f : α → Except String γ}
    {g : α → Except String δ} (x : Except String α) (k : ∀ a, Lift S (f a) (g a)) :
    Lift S (x >>= f) (x >>= g) :=
  Lift.bind (R := Eq) (fun a e => ⟨a, e, rfl⟩) fun a _ e => e ▸ k a

/-- Pairs with one first component, their second components related. -/
inductive Both {ι : Type} {A B : ι → Type} (R : ∀ i, A i → B i → Prop) : Sigma A → Sigma B → Prop
  | mk {i a b} : R i a b → Both R ⟨i, a⟩ ⟨i, b⟩

theorem Lift.both {ι γ δ : Type} {A B : ι → Type} {R : ∀ i, A i → B i → Prop} {S : γ → δ → Prop}
    {x y} {f : Sigma A → Except String γ} {g : Sigma B → Except String δ} (h : Lift (Both R) x y)
    (k : ∀ i a b, R i a b → Lift S (f ⟨i, a⟩) (g ⟨i, b⟩)) : Lift S (x >>= f) (y >>= g) :=
  h.bind fun _ _ ⟨r⟩ => k _ _ _ r

/-- Every name of `Γ` is found in `Δ` too, at the place `h` puts it. -/
def Into (Γ Δ : NCtx) (h : Thin Γ.ctx Δ.ctx) : Prop :=
  ∀ x, Lift (Both fun _ i j => j = i.wk h) (Γ.findAny x) (Δ.findAny x)

variable {D : Prop} {Γ Δ : NCtx} {h : Thin Γ.ctx Δ.ctx}

theorem Into.cons (i : Into Γ Δ h) (x : Var) (t : LTy) : Into ((x, t) :: Γ) ((x, t) :: Δ) h.keep := by
  intro y
  unfold NCtx.findAny
  split
  · exact .ok ⟨rfl⟩
  · refine (i y).both ?_
    rintro _ _ _ rfl
    exact .ok ⟨rfl⟩

/-- `y` is `x` read past more locals; it reads no memory if `D`. -/
def Wk (D : Prop) (h : Thin Γ.ctx Δ.ctx) (s : Srt) (x : Tm C Γ.ctx s) (y : Tm C Δ.ctx s) : Prop :=
  y = x.wk h ∧ (D → Dry x)

/-- The named term reads the same past more locals. -/
structure Good (D : Prop) {k : SrtK} (t : NTm C k) : Prop where
  syn : ∀ {Γ Δ h}, Into Γ Δ h → Lift (Both (Wk D h)) (t.resolve Γ) (t.resolve Δ)
  chk : ∀ {f}, t.checkAt? = some f → ∀ {Γ Δ h}, Into Γ Δ h → ∀ s, Lift (Wk D h s) (f s Γ) (f s Δ)

theorem Good.of_syn {k : SrtK} {t : NTm C k} (e : t.checkAt? = none)
    (g : ∀ {Γ Δ h}, Into Γ Δ h → Lift (Both (Wk D h)) (t.resolve Γ) (t.resolve Δ)) : Good D t :=
  ⟨g, fun f => by cases e.symm.trans f⟩

theorem widen_self {text : String} {Γ : Ctx} {s : Srt} (x : Tm C Γ s) :
    NTm.widen text s s x = .ok x := by
  cases s
  case val p => cases p <;> (unfold NTm.widen; exact dif_pos rfl)
  case sv T =>
    rcases T with _ | R
    · unfold NTm.widen; exact dif_pos rfl
    · cases R <;> (unfold NTm.widen; exact dif_pos rfl)
  all_goals unfold NTm.widen; exact dif_pos rfl

theorem widen_lift {text : String} {s' s : Srt} {x : Tm C Γ.ctx s'} {y} (w : Wk D h s' x y) :
    Lift (Wk D h s) (NTm.widen text s' s x) (NTm.widen text s' s y) := by
  obtain ⟨rfl, d⟩ := w
  by_cases e : s' = s
  · cases e; rw [widen_self, widen_self]; exact .ok ⟨rfl, d⟩
  · unfold NTm.widen
    split
    · exact .ok ⟨rfl, d⟩
    · split
      · rename_i e'; cases e'; exact (e rfl).elim
      · split
        · exact .ok ⟨rfl, d⟩
        · nofun
    · rw [dif_neg e]; nofun

theorem Good.check {k : SrtK} {t : NTm C k} (g : Good D t) (i : Into Γ Δ h) (s : Srt) :
    Lift (Wk D h s) (t.check s Γ) (t.check s Δ) := by
  unfold NTm.check
  cases e : t.checkAt? with
  | some f => exact g.chk e i s
  | none => exact (g.syn i).both fun _ _ _ w => widen_lift w

theorem Good.valueV {t : NTerm C} (g : Good D t) (i : Into Γ Δ h) :
    Lift (Both fun v : NTm.VSort => Wk D h v.srt) (t.resolveV Γ) (t.resolveV Δ) :=
  (g.syn i).both fun s _ _ w => by
    cases s
    case val => rename_i p _ _; rintro _ ⟨⟩; exact ⟨⟨.prim p, _⟩, rfl, ⟨w⟩⟩
    case kint => rintro _ ⟨⟩; exact ⟨⟨.kint, _⟩, rfl, ⟨w⟩⟩
    all_goals nofun

theorem Good.valueVal {t : NTerm C} (g : Good D t) (i : Into Γ Δ h) :
    Lift (Both fun p => Wk D h (.val p)) (t.resolveVal Γ) (t.resolveVal Δ) :=
  (g.syn i).both fun s _ _ w => by cases s <;> first | exact .ok ⟨w⟩ | nofun

theorem Good.pair {a b : NTerm C} (ga : Good D a) (gb : Good D b) (i : Into Γ Δ h) :
    Lift (Both (ι := NTm.VSort) fun v x y => Wk D h v.srt x.1 y.1 ∧ Wk D h v.srt x.2 y.2)
      (NTm.resolvePairV a b Γ) (NTm.resolvePairV a b Δ) := by
  unfold NTm.resolvePairV
  split
  · exact (gb.valueV i).both fun v _ _ w => (ga.check i v.srt).bind fun _ _ w' => .ok ⟨w', w⟩
  · refine (ga.valueV i).both fun v x _ w => ?_
    dsimp only
    split
    · exact (gb.check i _).bind fun _ _ w' => .ok ⟨w, w'⟩
    · refine (gb.syn i).both fun q z _ w' => ?_
      dsimp only
      obtain ⟨rfl, d⟩ := w
      obtain ⟨rfl, d'⟩ := w'
      cases v with
      | kint => exact (widen_lift ⟨rfl, d'⟩).bind fun _ _ w' => .ok ⟨⟨rfl, d⟩, w'⟩
      | prim p => cases p <;> cases q <;> first
          | exact (widen_lift ⟨rfl, d'⟩).bind fun _ _ w' => .ok ⟨⟨rfl, d⟩, w'⟩
          | exact .ok ⟨⟨rfl, d⟩, ⟨rfl, d'⟩⟩

/-! ### Every term a clause is compiled to is good -/

section Terms

theorem good_num (n : Int) : Good D (NTerm.num (C := C) n) where
  syn _ := Lift.same _ fun _ => .ok ⟨⟨rfl, fun _ => trivial⟩⟩
  chk e _ _ _ _ s := by
    cases e
    cases s <;> first
      | exact Lift.same _ fun _ => .ok ⟨rfl, fun _ => trivial⟩
      | exact .ok ⟨rfl, fun _ => trivial⟩
      | exact .error

theorem good_app0 {s : Srt} (o : Op0 C s) (x : String) : Good D (NTm.app0 o x) :=
  .of_syn rfl fun _ => .ok ⟨⟨rfl, fun _ => trivial⟩⟩

theorem good_net {a : NTerm C} (g : Good D a) (x : String) : Good D (NTm.app1 .net a x) :=
  .of_syn rfl fun i => (g.check i _).bind fun _ _ w => .ok ⟨⟨by rw [w.1]; rfl, w.2⟩⟩

theorem good_sub {a b : NTerm C} (ga : Good D a) (gb : Good D b) (x : String) :
    Good D (NTm.app2 (.zbin .sub rfl) a b x) :=
  .of_syn rfl fun i => (ga.check i _).bind fun _ _ w => (gb.check i _).bind fun _ _ w' =>
    .ok ⟨⟨by rw [w.1, w'.1]; rfl, fun d => ⟨trivial, w.2 d, w'.2 d⟩⟩⟩

/-- The names of `Γ` alone: an index and its type. -/
local macro "good_var" : tactic => `(tactic|
  exact .of_syn rfl fun i => (i _).both fun t _ _ w => by
    subst w; cases t <;> first | exact .ok ⟨⟨rfl, fun _ => trivial⟩⟩ | exact .error)

theorem good_pvV (x : Var) (k : Bool) : Good D (NTm.pvV (C := C) x k) := by good_var
theorem good_pvP (x : Var) : Good D (NTm.pvP (C := C) x) := by good_var
theorem good_pvS (x : Var) : Good D (NTm.pvS (C := C) x) := by good_var
theorem good_pvI (x : Var) : Good D (NTm.pvI (C := C) x) := by good_var

theorem good_netOf {a : NTerm C} (g : Good D a) (x : Var) : Good D (NTm.netOf x a) :=
  .of_syn rfl fun i => (g.check i _).bind fun _ _ w => (i x).both fun t _ _ e => by
    subst e; cases t <;> first | exact .ok ⟨⟨by rw [w.1]; rfl, w.2⟩⟩ | exact .error

theorem good_binop (op : BinOp) {a b : NTerm C} (ga : Good D a) (gb : Good D b) :
    Good D (NTerm.binop op a b) :=
  .of_syn rfl fun i => (ga.pair gb i).both fun v ⟨_, _⟩ ⟨_, _⟩ w => by
    obtain ⟨⟨rfl, d⟩, ⟨rfl, d'⟩⟩ := w
    cases v <;> dsimp only <;> repeat' split
    all_goals first | exact .ok ⟨⟨rfl, fun h => ⟨trivial, d h, d' h⟩⟩⟩ | exact .error

theorem good_unop (op : UnOp) {a : NTerm C} (g : Good D a) : Good D (NTerm.unop op a) :=
  .of_syn rfl fun i => by
    refine (g.valueVal i).both fun p _ _ w => ?_
    dsimp only
    split
    · exact .ok ⟨⟨by rw [w.1]; rfl, w.2⟩⟩
    · exact .error

theorem good_find {s : NSTerm C} {p : NPTerm C} (gs : Good D s) (gp : Good D p) :
    Good D (NTerm.find s p) :=
  .of_syn rfl fun i => (gs.syn i).both fun s _ _ w => (gp.syn i).both fun q _ _ w' => by
    obtain ⟨rfl, d⟩ := w
    obtain ⟨rfl, d'⟩ := w'
    split <;> first | exact .error | (rename_i e e'; cases e; cases e'; dsimp only)
    · exact .ok ⟨⟨rfl, fun h => ⟨trivial, d h, d' h⟩⟩⟩
    · split
      · subst_vars; exact .ok ⟨⟨rfl, fun h => ⟨trivial, d h, d' h⟩⟩⟩
      · exact .error

theorem good_len {s : NSTerm C} {p : NPTerm C} (gs : Good D s) (gp : Good D p) :
    Good D (NTerm.len s p) :=
  .of_syn rfl fun i => (gs.check i _).bind fun _ _ w => by
    refine Lift.both (R := fun E => Wk D _ (.path (.ref (.array E)))) ?_ fun _ _ _ w' =>
      .ok ⟨⟨by rw [w.1, w'.1]; rfl, fun h => ⟨trivial, w.2 h, w'.2 h⟩⟩⟩
    refine (gp.syn i).both fun s _ _ w => ?_
    obtain ⟨rfl, d⟩ := w
    split <;> first | exact .error | (rename_i e; cases e; dsimp only)
    · exact .ok ⟨⟨rfl, d⟩⟩

/-- A memory and what is read of it, read in turn. -/
local macro "good_mem" gm:ident ga:ident : tactic => `(tactic|
  exact .of_syn rfl fun i => (Good.check $gm i _).bind fun _ _ w => (Good.syn $ga i).both fun s _ _ w' => by
    obtain ⟨e, d⟩ := w; obtain ⟨e', d'⟩ := w'; subst e; subst e'
    split <;> first | exact .error | (rename_i e; cases e; dsimp only)
    · exact .ok ⟨⟨rfl, fun h => ⟨by first | trivial | contradiction, d h, d' h⟩⟩⟩)

theorem good_read (no : ¬ D) {m : NMTerm C} {a : NMAddr C} (gm : Good D m) (ga : Good D a) :
    Good D (NTerm.read m a) := by good_mem gm ga
theorem good_mlen (no : ¬ D) {m : NMTerm C} {a : NITerm C} (gm : Good D m) (ga : Good D a) :
    Good D (NTerm.mlen m a) := by good_mem gm ga
theorem good_iread {m : NMTerm C} {a : NMAddr C} (gm : Good D m) (ga : Good D a) :
    Good D (NITerm.read m a) := by good_mem gm ga

theorem good_root (r : Name) : Good D (NPTerm.root (C := C) r) :=
  .of_syn rfl fun _ => by
    dsimp only [NPTerm.root, NTm.syn]; split <;> first | exact .ok ⟨⟨rfl, fun _ => trivial⟩⟩ | exact .error

/-- A field of a path. -/
local macro "under_field" g:ident : tactic => `(tactic|
  exact .of_syn rfl fun i => (Good.syn $g i).both fun s _ _ w => by
    obtain ⟨e, d⟩ := w; subst e
    split <;> first | exact .error | (rename_i e; cases e; dsimp only)
    all_goals exact Lift.same _ fun _ => .ok ⟨⟨rfl, d⟩⟩)

/-- An index into a path. -/
local macro "under_index" g:ident gk:ident : tactic => `(tactic|
  exact .of_syn rfl fun i => (Good.syn $g i).both fun s _ _ w => by
    obtain ⟨e, d⟩ := w; subst e
    split <;> first | exact .error | (rename_i e; cases e; dsimp only)
    split
    · exact (Good.check $gk i _).bind fun _ _ w =>
        .ok ⟨⟨by rw [w.1]; rfl, fun h => ⟨trivial, d h, w.2 h⟩⟩⟩
    · exact .error)

theorem good_field {p : NPTerm C} (g : Good D p) (f : Name) : Good D (NPTerm.field p f) := by
  under_field g
theorem good_mfield {p : NITerm C} (g : Good D p) (f : Name) : Good D (NMAddr.field p f) := by
  under_field g
theorem good_at {p : NPTerm C} {k : NTerm C} (g : Good D p) (gk : Good D k) : Good D (p.at k) := by
  under_index g gk
theorem good_mat {p : NITerm C} {k : NTerm C} (g : Good D p) (gk : Good D k) :
    Good D (NMAddr.at p k) := by under_index g gk

end Terms

/-! ### What the compiler returns -/

/-- What `x` returns satisfies `Q`. -/
def Yields {α : Type} (Q : α → Prop) (x : Except String α) : Prop := ∀ a, x = .ok a → Q a

theorem Yields.ok {α : Type} {Q : α → Prop} {a : α} (q : Q a) : Yields Q (.ok a) := by
  rintro _ ⟨⟩; exact q
theorem Yields.error {α : Type} {Q : α → Prop} {e : String} : Yields Q (.error e) := nofun
theorem Yields.any {α : Type} (x : Except String α) : Yields (fun _ => True) x := fun _ _ => trivial
theorem Yields.bind {α β : Type} {Q : α → Prop} {R : β → Prop} {x : Except String α}
    {f : α → Except String β} (h : Yields Q x) (k : ∀ a, Q a → Yields R (f a)) :
    Yields R (x >>= f) := fun b e => by
  obtain ⟨a, ha, e⟩ := bind_ok e
  exact k a (h a ha) b e

/-- An operand is smaller. -/
local macro "sz" : tactic => `(tactic| first | (simp; done) | (simp; omega))

/-- Follow a compiler step by step: `t` knows some, the rest say nothing. -/
local macro "steps " t:tacticSeq : tactic => `(tactic|
  repeat' first
    | exact .error
    | ($t)
    | refine (Yields.any _).bind fun _ _ => ?_
    | dsimp only
    | split)

/-- The context's storage and references are good. -/
structure CtxGood (D : Prop) (ctx : SpecCtx C) : Prop where
  storage : Good D ctx.storage
  mem : Good D (ctx.memory.getD .memory)
  refs : ∀ x R, lookupBy x ctx.refs = some (.mem R) → ¬ D

theorem CtxGood.old {ctx : SpecCtx C} (g : CtxGood D ctx) : CtxGood D ctx.old :=
  ⟨good_pvS _, good_app0 _ _, g.refs⟩

/-- A memory reference or location a clause names. -/
def GoodM (D : Prop) : Option (Ty × (NITerm C ⊕ NMAddr C)) → Prop
  | none => True
  | some (_, .inl i) => ¬ D ∧ Good D i
  | some (_, .inr a) => ¬ D ∧ Good D a

/-- What the compiler makes of `e` is good. -/
structure Compiled (D : Prop) (ctx : SpecCtx C) (e : SpecExpr) : Prop where
  memPath : Yields (GoodM D) (e.memPath C ctx)
  path : Yields (Good D ·.2) (e.path C ctx)
  read : Yields (Good D ·.2) (SpecExpr.read C ctx e)
  term : ∀ k, Yields (Good D ·.2) (e.term C ctx k)

theorem Compiled.pair {ctx : SpecCtx C} {a b : SpecExpr} (ga : Compiled D ctx a)
    (gb : Compiled D ctx b) (k : Bool) :
    Yields (fun r => Good D r.1.2 ∧ Good D r.2.2) (SpecExpr.termPair C ctx a b k) := by
  rw [SpecExpr.termPair]
  exact (ga.term _).bind fun _ g => (gb.term _).bind fun _ g' => .ok ⟨g, g'⟩

theorem compiled : ∀ (n : Nat) (e : SpecExpr), sizeOf e < n → ∀ {ctx : SpecCtx C}, CtxGood D ctx →
    Compiled D ctx e
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, e, h, ctx, g => by
    have ih : ∀ e', sizeOf e' < sizeOf e → ∀ {ctx : SpecCtx C}, CtxGood D ctx → Compiled D ctx e' :=
      fun e' h' _ g => compiled n e' (Nat.lt_of_lt_of_le h' (Nat.le_of_lt_succ h)) g
    have hm : Yields (GoodM D) (e.memPath C ctx) := by
      cases e
      case name x =>
        rw [SpecExpr.memPath]
        steps exact .ok trivial
        exact .ok ⟨g.refs _ _ ‹_›, good_pvI _⟩
      case field e f =>
        rw [SpecExpr.memPath]
        refine (ih e (by sz) g).memPath.bind fun r hr => ?_
        rcases r with _ | ⟨T, i | a⟩ <;> steps exact .ok trivial
        all_goals first
          | exact .ok ⟨hr.1, good_mfield hr.2 _⟩
          | exact .ok ⟨hr.1, good_iread g.mem (good_mfield hr.2 _)⟩
      case index e k =>
        rw [SpecExpr.memPath]
        have hk := (ih k (by sz) g).term
        refine (ih e (by sz) g).memPath.bind fun r hr => ?_
        rcases r with _ | ⟨T, i | a⟩ <;>
          steps first | exact .ok trivial | refine (hk _).bind fun ⟨_, _⟩ h => ?_
        all_goals first
          | exact .ok ⟨hr.1, good_mat hr.2 h⟩
          | exact .ok ⟨hr.1, good_iread g.mem (good_mat hr.2 h)⟩
      all_goals rw [SpecExpr.memPath] <;> first | exact .ok trivial | nofun
    have hp : Yields (Good D ·.2) (e.path C ctx) := by
      cases e
      case name x =>
        rw [SpecExpr.path]
        steps first | exact .ok (good_pvP _) | exact .ok (good_root _)
      case field e f =>
        rw [SpecExpr.path]
        refine (ih e (by sz) g).path.bind fun ⟨_, _⟩ hr => ?_
        steps exact .ok (good_field hr _)
      case index e k =>
        rw [SpecExpr.path]
        have hk := (ih k (by sz) g).term
        refine (ih e (by sz) g).path.bind fun ⟨_, _⟩ hr => ?_
        steps refine (hk _).bind fun ⟨_, _⟩ h => ?_
        all_goals exact .ok (good_at hr h)
      all_goals rw [SpecExpr.path] <;> first | exact .error | nofun
    have hr : Yields (Good D ·.2) (SpecExpr.read C ctx e) := by
      have len : ∀ e' : SpecExpr, e = .field e' "length" →
          Yields (GoodM D) (e'.memPath C ctx) ∧ Yields (Good D ·.2) (e'.path C ctx) := by
        rintro e' rfl
        have := ih e' (by sz) g
        exact ⟨this.memPath, this.path⟩
      unfold SpecExpr.read
      split
      · obtain ⟨hm, hp⟩ := len _ rfl
        refine hm.bind fun r hr => ?_
        rcases r with _ | ⟨T, i | a⟩ <;>
          steps first | exact .ok (good_num _) | refine hp.bind fun ⟨_, _⟩ h => ?_
        · exact .ok (good_len g.storage h)
        all_goals cases ‹_ = Sum.inl _›
        exact .ok (good_mlen hr.1 g.mem hr.2)
      · refine hm.bind fun r hr => ?_
        rcases r with _ | ⟨T, i | a⟩ <;> steps refine hp.bind fun ⟨_, _⟩ h => ?_
        · exact .ok (good_find g.storage h)
        all_goals cases ‹_ = Sum.inr _›
        exact .ok (good_read hr.1 g.mem hr.2)
    refine ⟨hm, hp, hr, fun k => ?_⟩
    cases e
    case num => rw [SpecExpr.term]; exact .ok (good_num _)
    case bool => rw [SpecExpr.term]; exact .ok (good_app0 _ _)
    case uintLit => rw [SpecExpr.term]; exact (Yields.any _).bind fun _ _ => .ok (good_app0 _ _)
    case result => rw [SpecExpr.term]; steps exact .ok (good_pvV _ _)
    case old e =>
      have := (ih e (by sz) g.old).term k
      rw [SpecExpr.term]
      steps exact this
    case net e =>
      rw [SpecExpr.term]
      refine ((ih e (by sz) g).term _).bind fun ⟨_, _⟩ h => ?_
      steps first | exact .ok (good_net h _) | exact .ok (good_netOf h _)
    case name x =>
      rw [SpecExpr.term]
      steps first
        | exact .ok (good_pvV _ _)
        | exact .ok (good_app0 _ _)
        | exact hr.bind fun _ h => .ok h
    case field e f =>
      cases e
      case name b =>
        rw [SpecExpr.term]
        steps first
          | exact .ok (good_app0 _ _)
          | exact .ok (good_num _)
          | exact hr.bind fun _ h => .ok h
      all_goals rw [SpecExpr.term] <;> first | exact hr.bind fun _ h => .ok h | nofun
    case index e i => rw [SpecExpr.term]; exact hr.bind fun _ h => .ok h
    case unop op e =>
      have hu : ∀ k, Yields (Good D ·.2) (e.term C ctx k) := (ih e (by sz) g).term
      unfold SpecExpr.term
      split
      all_goals rename_i heq
      all_goals first | (cases heq; done) | cases heq | skip
      · steps first | exact .ok (good_app0 _ _) | exact .ok (good_num _)
      · refine (hu k).bind fun ⟨_, _⟩ h => ?_
        steps first | exact .ok (good_sub (good_num _) h _) | exact .ok (good_unop _ h)
    case binop op a b =>
      rw [SpecExpr.term]
      refine ((ih a (by sz) g).pair (ih b (by sz) g) _).bind
        fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ h => ?_
      steps exact .ok (good_binop _ h.1 h.2)
    all_goals rw [SpecExpr.term]; first | exact .error | nofun

/-- info: 'Solidity.MachineSpec.Call.compiled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms compiled

/-! ### A clause's formula past more locals -/

section Terms
variable {Γ : Ctx} {σ τ : State C Γ}

/-- The states differ in how the ledger lists a `0`, and in the memory if `D`. -/
structure Near (D : Prop) (σ τ : State C Γ) : Prop where
  storage : σ.storage = τ.storage
  net : Booked σ.net τ.net
  balance : σ.selfBalance = τ.selfBalance
  tx : σ.tx = τ.tx
  locals : ∀ {t} (i : Idx Γ t), σ.getV i = τ.getV i
  mem : D ∨ ∃ N, τ = swap σ N

theorem Near.denote (n : Near D σ τ) : {s : Srt} → (x : Tm C Γ s) → (D → Dry x) →
    x.denote σ = x.denote τ
  | _, .pvV i, _ | _, .pvZ i, _ => congrArg some (n.locals i)
  | _, .pvP i, _ => by
    have e : (TEnv.get i σ.env : Option (SRef C _)) = TEnv.get i τ.env := n.locals i
    simp only [Tm.denote, e]; split <;> rfl
  | _, .pvS i, _ => congrArg Storage.obs (n.locals i)
  | _, .pvI _, _ => rfl
  | _, .netOf i a, d => by
    have e : (TEnv.get i σ.env : Ledger) = TEnv.get i τ.env := n.locals i
    simp only [Tm.denote, e, n.denote a d]
  | _, .app0 o, d => by
    clear d
    show o.denote σ.glob = o.denote τ.glob
    cases o <;> first | rfl | exact congrArg Storage.obs n.storage | skip
    rename_i k
    cases k <;> first
      | exact congrArg some n.balance
      | exact congrArg (fun t => some (TTx.msgSender t)) n.tx
      | exact congrArg (fun t => some (TTx.msgValue t)) n.tx
      | exact congrArg (fun t => some (TTx.timestamp t)) n.tx
      | exact congrArg (fun t => some (TTx.selfAddress t)) n.tx
  | _, .app1 o a, d => by
    show o.denote σ.glob _ = o.denote τ.glob _
    rw [n.denote a d]
    cases o <;> first
      | rfl
      | exact congrArg (Option.map · (a.denote τ)) (funext n.net)
      | exact congrArg (fun st : Storage C =>
          ObsLoc.app (a.denote τ) (.at (uintOfNat (st.obs.len (a.denote τ))) .nil)) n.storage
  | _, .app2 o a b, d => by
    show o.denote σ.glob _ _ _ _ = o.denote τ.glob _ _ _ _
    rw [n.denote a fun h => (d h).2.1, n.denote b fun h => (d h).2.2]
    rcases n.mem with h | ⟨N, rfl⟩
    · have := (d h).1
      cases o <;> first | rfl | exact this.elim
    · rw [eval_swap σ n.net a, eval_swap σ n.net b]
      clear d
      cases o <;> first | rfl | skip
      · simp only [Op2.denote]
        have e : Op2.eval (swap σ N).glob .copyMem (a.eval σ) (b.eval σ) =
          Op2.eval σ.glob .copyMem (a.eval σ) (b.eval σ) := rfl
        cases c : Op2.eval σ.glob .copyMem (a.eval σ) (b.eval σ) <;> rw [e.trans c]
      · rename_i L; cases a.eval σ <;> cases b.eval σ <;> rfl
  | _, .app3 o a b c, d => by
    show o.denote _ _ _ = o.denote _ _ _
    rw [n.denote a fun h => (d h).1, n.denote b fun h => (d h).2.1, n.denote c fun h => (d h).2.2]

theorem Near.push (n : Near D σ τ) {p : PrimTy} (v : p.Denote) :
    Near D (σ.push (t := .val p) v) (τ.push (t := .val p) v) where
  storage := n.storage
  net := n.net
  balance := n.balance
  tx := n.tx
  locals i := by cases i with
    | here => rfl
    | there i => exact n.locals i
  mem := n.mem.imp id fun ⟨N, h⟩ => ⟨N, by subst h; rfl⟩

end Terms

/-- The clause's formula says the same past more locals, of states that differ
as `Near` allows. -/
def Alike (D : Prop) (φ : NRead C) : Prop :=
  ∀ {Γ Δ h}, Into Γ Δ h → Lift (fun ψ ψ' => ∀ (σ : State C Γ.ctx) (τ : State C Δ.ctx),
    Near D σ (τ.thin h) → (holds σ ψ ↔ holds τ ψ')) (φ Γ) (φ Δ)

section Formulas

variable {φ ψ : NRead C}

theorem Wk.denote {Γ Δ : NCtx} {h : Thin Γ.ctx Δ.ctx} {s : Srt} {x : Tm C Γ.ctx s} {y}
    (w : Wk D h s x y) {σ : State C Γ.ctx} {τ : State C Δ.ctx} (n : Near D σ (τ.thin h)) :
    x.denote σ = y.denote τ := by
  rw [w.1, Tm.denote_wk, n.denote x w.2]

theorem alike_not (a : Alike D φ) : Alike D φ.not := fun i =>
  (a i).bind fun _ _ r => .ok fun σ τ n => not_congr (r σ τ n)
theorem alike_and (a : Alike D φ) (b : Alike D ψ) : Alike D (φ.and ψ) := fun i =>
  (a i).bind fun _ _ r => (b i).bind fun _ _ r' => .ok fun σ τ n => and_congr (r σ τ n) (r' σ τ n)
theorem alike_imp (a : Alike D φ) (b : Alike D ψ) : Alike D (φ.imp ψ) := fun i =>
  (a i).bind fun _ _ r => (b i).bind fun _ _ r' => .ok fun σ τ n => imp_congr (r σ τ n) (r' σ τ n)
theorem alike_all (a : Alike D φ) (x : Var) (p : PrimTy) : Alike D (.all x p φ) := fun i =>
  (a (i.cons x (.val p))).bind fun _ _ r => .ok fun σ τ n => forall_congr' fun v =>
    r (σ.push (t := .val p) v) (τ.push (t := .val p) v) (n.push v)
theorem alike_eq {a b : NTerm C} (ga : Good D a) (gb : Good D b) : Alike D (NRead.eq a b) := fun i =>
  (ga.pair gb i).both fun v ⟨x, x'⟩ ⟨_, _⟩ w => by
    cases v
    · exact .ok fun σ τ n => by rw [holds_eq, holds_eq, w.1.denote n, w.2.denote n]
    · dsimp only at w
      obtain ⟨⟨rfl, d⟩, ⟨rfl, d'⟩⟩ := w
      refine .ok fun σ τ n => ?_
      unfold NRead.eqK
      rw [holds_eq, holds_eq]
      rw [Wk.denote (x := .app2 (.zcmp .eqB rfl) x x') ⟨rfl, fun h => ⟨trivial, d h, d' h⟩⟩ n]
      rfl

theorem check_mapM {p : PrimTy} {Γ Δ : NCtx} {h : Thin Γ.ctx Δ.ctx} (i : Into Γ Δ h) :
    ∀ {ts : List (NTerm C)}, (∀ t ∈ ts, Good D t) →
      Lift (fun (xs : List (Tm C Γ.ctx (.val p))) (ys : List (Tm C Δ.ctx (.val p))) =>
        ∀ σ τ, Near D σ (τ.thin h) → xs.map (·.denote σ) = ys.map (·.denote τ))
        (ts.mapM (·.check (.val p) Γ)) (ts.mapM (·.check (.val p) Δ))
  | [], _ => .ok fun _ _ _ => rfl
  | t :: ts, g => by
    rw [List.mapM_cons, List.mapM_cons]
    exact ((g t List.mem_cons_self).check i _).bind fun _ _ w =>
      (check_mapM i fun t m => g t (List.mem_cons_of_mem _ m)).bind fun _ _ r =>
        .ok fun σ τ n => by rw [List.map_cons, List.map_cons, w.denote n, r σ τ n]

theorem alike_member {p : PrimTy} {key : NTerm C} {ts : List (NTerm C)} (gk : Good D key)
    (g : ∀ t ∈ ts, Good D t) : Alike D fun Γ => (do
      let value : Tm C Γ.ctx (.val p) ← key.check (.val p) Γ
      let values : List (Tm C Γ.ctx (.val p)) ← ts.mapM fun t => t.check (.val p) Γ
      pure (Fml.finiteMember value values) : Except String (Fml C Γ.ctx)) := fun i =>
  (gk.check i _).bind fun _ _ w => (check_mapM i g).bind fun xs ys r => .ok fun σ τ n => by
    have mem : ∀ {Γ : Ctx} (σ : State C Γ) (x : Tm C Γ (.val p)) (xs : List (Tm C Γ (.val p))),
        holds σ (Fml.finiteMember x xs) ↔ x.denote σ ∈ xs.map (·.denote σ) := fun σ x xs => by
      rw [holds_finiteMember, List.mem_map]
      exact exists_congr fun _ => and_congr_right fun _ => eq_comm
    rw [mem, mem, w.denote n, r σ τ n]

theorem alike_filter {p : PrimTy} {key : NTerm C} (x : Var) (vs : List p.Denote) (gk : Good D key)
    (a : Alike D φ) : Alike D fun Γ => (do
      let value : Tm C Γ.ctx (.val p) ← key.check (.val p) Γ
      let predicate ← φ ((x, .val p) :: Γ)
      pure (Fml.filteredMember x value vs predicate) : Except String (Fml C Γ.ctx)) := fun i =>
  (gk.check i _).bind fun _ _ w => (a (i.cons x (.val p))).bind fun _ _ r => .ok fun σ τ n => by
    rw [holds_filteredMember, holds_filteredMember]
    exact exists_congr fun v => and_congr_right fun _ => by
      rw [w.denote n]
      exact and_congr_right fun _ =>
        r (σ.push (t := .val p) v) (τ.push (t := .val p) v) (n.push v)

/-- The context a binder extends stays good. -/
theorem CtxGood.locals {ctx : SpecCtx C} (g : CtxGood D ctx) (l : List (String × PrimTy)) :
    CtxGood D { ctx with locals := l } := ⟨g.storage, g.mem, g.refs⟩

/-- **A clause's formula says the same past more locals** and whatever zeros
the ledger lists; of any memory too if it names no memory reference. -/
theorem alike : ∀ (n : Nat) (e : SpecExpr), sizeOf e < n → ∀ {ctx : SpecCtx C}, CtxGood D ctx →
    Yields (Alike D) (e.fml C ctx)
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, e, h, ctx, g => by
    have ih : ∀ e' : SpecExpr, sizeOf e' < sizeOf e → ∀ {ctx : SpecCtx C}, CtxGood D ctx →
        Yields (Alike D) (e'.fml C ctx) :=
      fun e' h' _ g => alike n e' (Nat.lt_of_lt_of_le h' (Nat.le_of_lt_succ h)) g
    have co : ∀ e : SpecExpr, Compiled D ctx e := fun e => compiled _ e (Nat.lt_succ_self _) g
    have hc : ∀ e : SpecExpr, Yields (Alike D) (SpecExpr.fml.cond C ctx e) := fun e => by
      rw [SpecExpr.fml.cond]
      refine ((co e).term _).bind fun ⟨_, _⟩ h => ?_
      steps exact .ok (alike_eq h (good_app0 _ _))
    have hi : ∀ a b : SpecExpr, sizeOf a + sizeOf b < sizeOf e →
        Yields (Alike D) (SpecExpr.fml.iff C ctx a b) := fun a b h => by
      rw [SpecExpr.fml.iff]
      exact (ih a (by omega) g).bind fun _ r => (ih b (by omega) g).bind fun _ r' =>
        .ok (alike_and (alike_imp r r') (alike_imp r' r))
    unfold SpecExpr.fml
    split
    · exact .ok fun _ => .ok fun _ _ _ => Iff.rfl
    · exact .ok fun _ => .ok fun _ _ _ => Iff.rfl
    · exact (ih _ (by sz) g).bind fun _ r => .ok (alike_not r)
    · exact (ih _ (by sz) g).bind fun _ r => (ih _ (by sz) g).bind fun _ r' =>
        .ok (alike_and r r')
    · exact (ih _ (by sz) g).bind fun _ r => (ih _ (by sz) g).bind fun _ r' =>
        .ok (alike_not (alike_and (alike_not r) (alike_not r')))
    · exact (ih _ (by sz) g).bind fun _ r => (ih _ (by sz) g).bind fun _ r' =>
        .ok (alike_imp r r')
    · exact hi _ _ (by sz)
    · steps exact (ih _ (by sz) (g.locals _)).bind fun _ r => .ok (alike_all r _ _)
    · steps
        exact (ih _ (by sz) (g.locals _)).bind fun _ r =>
          .ok (alike_not (alike_all (alike_not r) _ _))
    · refine ((co _).term _).bind fun ⟨_, _⟩ h => ?_
      refine Yields.bind (Q := fun ts => ∀ t ∈ ts, Good D t) (fun ts e t m => ?_) fun ts hs => ?_
      · obtain ⟨item, -, e⟩ := (mapM_mem e).2 t m
        exact (((co item).term _).bind (R := Good D) fun ⟨_, _⟩ h => .ok h) t e
      · exact .ok (alike_member h hs)
    · steps
        first
          | refine ((co _).term _).bind fun ⟨_, _⟩ h => ?_
          | exact (ih _ (by sz) (g.locals _)).bind fun _ r => .ok (alike_filter _ _ h r)
    · steps exact ih _ (by sz) g.old
    · steps first
        | exact hc _
        | refine (Yields.ok (Q := Alike D) (alike_eq h.1 h.2)).bind fun _ r => ?_
        | refine (hi _ _ (by sz)).bind fun _ r => ?_
        | refine ((co _).pair (co _) _).bind fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ h => ?_
      all_goals first | exact .ok r | exact .ok (alike_not r)
    · exact hc _

end Formulas

end Clauses

/-- info: 'Solidity.MachineSpec.Call.alike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alike

/-! ## The obligation of a call -/

theorem mapM_get {α β : Type} {f : α → Except String β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | x :: xs, _, h, z, m => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨ys, hs, h⟩ := bind_ok h
    cases h
    cases m with
    | head => exact ⟨y, List.mem_cons_self, hy⟩
    | tail _ m =>
      obtain ⟨u, hu, e⟩ := mapM_get hs z m
      exact ⟨u, List.mem_cons_of_mem _ hu, e⟩

/-- A conjunction holds where each of its clauses, compiled there, holds. -/
theorem conj_iff {l : List (NRead C)} {Γ : NCtx} {φ : Fml C Γ.ctx} (e : NRead.conj l Γ = .ok φ)
    (σ : State C Γ.ctx) : holds σ φ ↔ ∀ r ∈ l, ∃ ψ, r Γ = .ok ψ ∧ holds σ ψ := by
  obtain ⟨ψs, h, e⟩ := bind_ok e
  cases e
  rw [holds_conj]
  constructor
  · intro a r m
    obtain ⟨ψ, m, h⟩ := mapM_get h r m
    exact ⟨ψ, h, a ψ m⟩
  · intro a ψ m
    obtain ⟨r, m, h⟩ := (mapM_mem h).2 ψ m
    obtain ⟨_, h', a⟩ := a r m
    cases h.symm.trans h'
    exact a

/-- An `ensures` clause is compiled to read the state's own memory. -/
theorem post_memory {f : Name} {w : SpecPiecesContextV1 C f}
    (h : specPiecesWithContextV1 C f = .ok w) : w.postContext.memory = some .memory := by
  unfold specPiecesWithContextV1 at h
  dsimp only at h
  repeat' first
    | (cases Except.ok.inj h; rfl)
    | (obtain ⟨_, e, h⟩ := bind_ok h; first | (cases e; done) | skip)
    | split at h

/-- A parameter is no snapshot. -/
theorem params_snap {f : Name} {Γ : NCtx} (e : specParams C f = .ok Γ) {t : LTy} (ht : IsSnap t)
    (i : Idx Γ.ctx t) : False := by
  unfold specParams at e
  split at e
  · rename_i d _
    obtain ⟨Γ₀, h, e⟩ := bind_ok e
    cases e
    have key : ∀ p ∈ Γ₀, ¬ IsSnap p.2.toLTy := by
      intro p m
      obtain ⟨⟨n, T⟩, -, h⟩ := (mapM_mem h).2 p m
      dsimp only at h
      repeat' split at h
      all_goals first | (cases h; done) | (cases h; rintro (h | h) <;> cases h)
    clear h e
    induction Γ₀ with
    | nil => cases i
    | cons p Γ₀ ih => cases i with
      | here => exact key p List.mem_cons_self ht
      | there i => exact ih i fun p m => key p (List.mem_cons_of_mem _ m)
  · cases e

/-- A local of a type the context does not hold is not found in it. -/
theorem find_none {Δ : NCtx} {x : Var} {t : LTy} (no : Idx Δ.ctx t → False) :
    ∃ e, Δ.find x t = .error e := by
  cases h : Δ.find x t with
  | error e => exact ⟨e, rfl⟩
  | ok i => exact (no i.1).elim

/-- An element that fits one type sets a local of that type. -/
theorem elemTy_own {Γ Δ : NCtx} {x : Var} {e : NUpdElem C} {t : LTy}
    (own : elemTy.own Γ x e = .ok t) (f : ∀ u, e.fits u = true → u = t) :
    elemTy (fun _ => none) Γ Δ x e = .ok t := by
  unfold elemTy
  dsimp only
  unfold elemTy.fallback
  split
  · split
    · rename_i u _ _ h; rw [f u h]; rfl
    · exact own
  · exact own

/-- What the snapshots of `Δ` past `h` hold: a storage is `s`. -/
def OldIs {H : HTy} {Γ Δ : Ctx} (h : Thin Γ Δ) (d : TEnv C H Δ) (s : Storage C) : Prop :=
  ∀ v : Storage C, (⟨.old, v⟩ : (t : LTy) × t.TDenote C H) ∈ TEnv.off h d → v = s

/-- `U` ends past the snapshots, `old` the storage it starts from, nothing else changed. -/
def At {Γ Δ : NCtx} (σ : State C Γ.ctx) (U : Upd C Γ.ctx Δ.ctx) : Prop :=
  ∃ h d, Past Γ.names Γ.ctx Δ.names Δ.ctx h ∧ OldIs h d σ.storage ∧ U.Lands σ σ.globG (σ.lift h d)

/-- The update `r` ends past the snapshots, `old` the storage it starts from, funds `b`
and the payment booked; a ledger entry `0` may be new. -/
def Paid {Γ : NCtx} (σ : State C Γ.ctx) (b : PrimTy.uint.Denote)
    (r : (Δ : NCtx) × Upd C Γ.ctx Δ.ctx) : Prop :=
  ∃ h d N g, Past Γ.names Γ.ctx r.1.names r.1.ctx h ∧ OldIs h d σ.storage ∧
    Booked (if σ.tx.msgValue.1 = 0 then σ.net else setBy σ.tx.msgSender
      ((lookupBy σ.tx.msgSender σ.net).getD 0 + σ.tx.msgValue.1) σ.net) N ∧
    r.2.Lands σ g (({ σ with net := N, selfBalance := b } : State C Γ.ctx).lift h d)

section Entry

variable {Γ Δ : NCtx} {σ : State C Γ.ctx} {U : Upd C Γ.ctx Δ.ctx} {es : List (NUpdElem C)}
  {r : (Δ : NCtx) × Upd C Γ.ctx Δ.ctx}

/-- `old := storage` declares `old`. -/
theorem snap_old (a : At σ U) (no : Idx Δ.ctx .old → False)
    (e : Upd.resolveN (fun _ => none) Γ Δ U (.store oldVar .storage :: es) = .ok r) :
    ∃ U' : Upd C Γ.ctx (NCtx.ctx ((oldVar, .old) :: Δ)), At σ U' ∧
      Upd.resolveN (fun _ => none) Γ ((oldVar, .old) :: Δ) U' es = .ok r := by
  obtain ⟨h, d, p, o, l⟩ := a
  obtain ⟨_, f⟩ := find_none (x := oldVar) no
  unfold Upd.resolveN at e
  dsimp only [NUpdElem.setsLocal?] at e
  rw [elemTy_own (t := .old) rfl (by rintro (_ | _) h <;> first | rfl | cases h)] at e
  obtain ⟨_, h', e⟩ := bind_ok e; cases h'
  obtain ⟨_, h', e⟩ := bind_ok e; cases h'
  rw [f] at e
  have l' := Upd.lands_decl l oldVar (t := .old) (v := σ.storage) (r := .store (.app0 .storage)) rfl
  refine ⟨_, ⟨h.drop, (σ.storage, d), .snap _ (.inl rfl) p, ?_, l'⟩, e⟩
  intro v m
  cases m with
  | head => rfl
  | tail _ m => exact o v m

/-- `oldNet := net` declares `oldNet`. -/
theorem snap_net (a : At σ U) (no : Idx Δ.ctx .oldNet → False)
    (e : Upd.resolveN (fun _ => none) Γ Δ U (.saveNet oldNetVar :: es) = .ok r) :
    ∃ U' : Upd C Γ.ctx (NCtx.ctx ((oldNetVar, .oldNet) :: Δ)), At σ U' ∧
      Upd.resolveN (fun _ => none) Γ ((oldNetVar, .oldNet) :: Δ) U' es = .ok r := by
  obtain ⟨h, d, p, o, l⟩ := a
  obtain ⟨_, f⟩ := find_none (x := oldNetVar) no
  unfold Upd.resolveN at e
  dsimp only [NUpdElem.setsLocal?] at e
  rw [elemTy_own (t := .oldNet) rfl (by rintro (_ | _) h <;> first | rfl | cases h)] at e
  obtain ⟨_, h', e⟩ := bind_ok e; cases h'
  obtain ⟨_, h', e⟩ := bind_ok e; cases h'
  rw [f] at e
  have l' := Upd.lands_decl l oldNetVar (t := .oldNet) (v := σ.net) (r := .saveNet) rfl
  refine ⟨_, ⟨h.drop, (σ.net, d), .snap _ (.inr rfl) p, ?_, l'⟩, e⟩
  exact fun v m => by cases m with | tail _ m => exact o v m

/-- **The obligation's update on entry**: the payment credited, past the snapshots. -/
theorem enters {payable old oldNet : Bool} {b : PrimTy.uint.Denote}
    (hs : ∀ {t}, IsSnap t → Idx Γ.ctx t → False)
    (hp : payable = false → σ.tx.msgValue.1 = 0) (hb : b.1 = σ.selfBalance.1 + σ.tx.msgValue.1)
    (e : Upd.resolveN (fun _ => none) Γ Γ .nil (entryUpd C false payable old oldNet) = .ok r) :
    Paid σ b r := by
  obtain ⟨h₀, p₀⟩ := Past.self Γ hs
  obtain ⟨-, _, k⟩ := p₀.same (C := C) hs
  have a₀ : At σ (.nil : Upd C Γ.ctx Γ.ctx) := ⟨h₀, σ.env, p₀,
    fun v m => (by rw [(k σ.env σ.env).2] at m; cases m),
    (by unfold State.lift; rw [(k σ.env σ.env).1]; exact Upd.lands_nil σ)⟩
  have pay : ∀ {Δ : NCtx} {U : Upd C Γ.ctx Δ.ctx}, At σ U → Upd.resolveN (fun _ => none) Γ Δ U
      (if payable then [.net (.env .msgSender) .add (.env .msgValue),
        .selfBalance .add (.env .msgValue)] else []) = .ok r → Paid σ b r := by
    intro Δ U ⟨h, d, p, o, l⟩ e
    cases payable with
    | false =>
      cases e; have z := hp rfl
      refine ⟨h, d, σ.net, σ.globG, p, o, fun a => by rw [if_pos z], ?_⟩
      rw [z, Int.add_zero] at hb
      cases (Subtype.ext hb : b = σ.selfBalance)
      exact l
    | true =>
      cases e
      refine ⟨h, d, setBy σ.tx.msgSender ((lookupBy σ.tx.msgSender σ.net).getD 0 + σ.tx.msgValue.1)
        σ.net, (σ.globG.withNet _).withBalance b, p, o, fun a => ?_, ?_, rfl, fun i => l.2.2 i⟩
      · split
        · rename_i z
          by_cases h : a = σ.tx.msgSender
          · subst h; rw [lookupBy_setBy_self, z, Int.add_zero]; rfl
          · rw [lookupBy_setBy_ne h]
        · rfl
      · show ((U.globT σ).bind (UpdElem.globT σ (.net (.app0 (.env .msgSender)) .add
          (.app0 (.env .msgValue))))).bind (UpdElem.globT σ (.selfBalance .add (.app0 (.env .msgValue)))) = _
        rw [l.1, Option.bind_some, UpdElem.globT_eq_globTM]
        show Option.bind (some _) _ = _
        rw [Option.bind_some, UpdElem.globT_eq_globTM]
        show (PrimTy.uint.ofInt? (σ.selfBalance.1 + σ.tx.msgValue.1)).bind _ = _
        rw [← hb, show PrimTy.uint.ofInt? b.1 = some b from dif_pos b.2]
        rfl
  unfold entryUpd at e
  cases old <;> cases oldNet
  · exact pay a₀ e
  · obtain ⟨_, a, e⟩ := snap_net a₀ (hs (.inr rfl)) e
    exact pay a e
  · obtain ⟨_, a, e⟩ := snap_old a₀ (hs (.inl rfl)) e
    exact pay a e
  · obtain ⟨_, a, e⟩ := snap_old a₀ (hs (.inl rfl)) e
    obtain ⟨_, a, e⟩ := snap_net a (fun i => by cases i with | there i => exact hs (.inr rfl) i) e
    exact pay a e

end Entry

/-- What the obligation's modal says of a run of the call it places: the state
the call ends in, `old` still the storage before, meets the postconditions. -/
theorem ends {Δ Γ : NCtx} {call : SProg C} {posts : List (NRead C)} {h : Thin Γ.ctx Δ.ctx}
    (m : SpecModalContextV1 C Δ call posts) (p : Past Γ.names Γ.ctx Δ.names Δ.ctx h) {Γ' : Ctx}
    {P : Prog C Γ.ctx Γ'} (hP : SProg.chain Γ.names Γ.ctx call = .ok ⟨Γ', P⟩) {σ : State C Γ.ctx}
    {d : TEnv C σ.H Δ.ctx} {st : Storage C} (hd : OldIs h d st) (hm : holds (σ.lift h d) m.formula)
    {o : Out C σ.H Γ'} (run : P.run σ = .ok o) : ∃ e : TEnv C o.st.H m.names.ctx,
      (∀ i : Idx m.names.ctx .old, TEnv.get i e = st) ∧ holds (o.st.withEnv e) m.post := by
  obtain ⟨output, program, hc, names, _, rfl, post, _, formula, hf⟩ := m
  obtain ⟨_, _, h₁, hc', p₁, r⟩ := p.chain_run hP
  cases hc.symm.trans hc'; have r := r σ d
  dsimp only at hm hf ⊢
  subst hf
  change Modality.afterRunTR .box (holds · post) (Prog.runFrames (σ.lift h d) program .nil) at hm
  unfold Prog.runFrames at hm
  rw [run] at r
  cases hr : program.run (σ.lift h d) with
  | error => rw [hr] at r; cases r
  | ok b =>
    rw [hr] at r hm
    obtain ⟨d', e, rfl⟩ := r
    refine ⟨TEnv.put h₁ o.st.env d', fun i => ?_, hm.1⟩
    have m := p₁.mem_off (.inl rfl) i (TEnv.put h₁ o.st.env d')
    rw [TEnv.off_put, e] at m
    obtain ⟨⟨t, v⟩, m, q⟩ := List.mem_map.1 m
    cases q
    exact hd _ m

/-- An obligation read as its parts: from its premises, what its update lands on
meets its modal. -/
theorem obligation {f : Name} {k : SpecObligationContextV1 C f}
    (hk : specObligationWithContextV1 C f = .ok k) {Γ : NCtx} (hΓ : specParams C f = .ok Γ) :
    specPiecesWithContextV1 C f = .ok k.pieces ∧ ∃ pre U,
      NRead.conj (k.pieces.legacy.1 ++ k.pieces.legacy.2.1) Γ = .ok pre ∧
      Upd.resolveN (fun _ => none) Γ Γ .nil k.pieces.legacy.2.2.1 = .ok ⟨k.modalInput, U⟩ ∧
      ∀ (σ : State C []) (e : TEnv C σ.H Γ.ctx), holds σ k.formula → holds (σ.withEnv e) pre →
        ∀ {g τ}, U.Lands (σ.withEnv e) g τ → holds τ k.modal.formula := by
  obtain ⟨w, hw, hk⟩ := bind_ok hk
  obtain ⟨_, h, hk⟩ := bind_ok hk
  cases hΓ.symm.trans h
  obtain ⟨pre, hp, hk⟩ := bind_ok hk
  dsimp only at hk
  split at hk
  · rename_i n
    obtain ⟨m, -, hk⟩ := bind_ok hk
    cases hk
    refine ⟨hw, pre, .nil, hp, by rw [List.isEmpty_iff.1 n]; rfl, fun σ e v hp g τ l => ?_⟩
    obtain rfl : σ.withEnv e = τ := State.eq_of_readsAs ⟨by
      have h := l.2.1; cases l.1; exact h.symm, fun i => (l.2.2 i).symm⟩
    exact holds_closeN Γ v e hp
  · obtain ⟨⟨Δ, U⟩, hU, hk⟩ := bind_ok hk
    obtain ⟨m, -, hk⟩ := bind_ok hk
    cases hk
    exact ⟨hw, pre, U, hp, hU, fun σ e v hp g τ l => Upd.afterT.of_lands (holds_closeN Γ v e hp) l⟩

theorem Into.nil {Δ : NCtx} {h : Thin (NCtx.ctx []) Δ.ctx} : Into [] Δ h := fun _ => .error

theorem Into.self {Γ : NCtx} : Into Γ Γ .refl := fun x a e =>
  ⟨a, e, by obtain ⟨_, _⟩ := a; exact ⟨(Idx.wk_refl _).symm⟩⟩

/-- An invariant is read in `[]` and in `Δ` alike. -/
theorem inv_alike {e : SpecExpr} {φ : NRead C} (h : e.fml C (invCtx C) = .ok φ) {Δ : NCtx}
    {ψ : Fml C []} (hψ : φ [] = .ok ψ) : ∃ ψ', φ Δ = .ok ψ' ∧ ∀ (σ : State C []) (τ : State C Δ.ctx),
      σ.storage = τ.storage → Booked σ.net τ.net → σ.selfBalance = τ.selfBalance → σ.tx = τ.tx →
        (holds σ ψ ↔ holds τ ψ') := by
  have g : CtxGood True (invCtx C) := ⟨good_app0 _ _, good_app0 _ _, nofun⟩
  obtain ⟨ψ', h', r⟩ := alike _ e (Nat.lt_succ_self _) g φ h (Into.nil (h := Thin.nilTo _)) ψ hψ
  exact ⟨ψ', h', fun σ τ a b c d => r σ τ ⟨a, b, c, d, nofun, .inl trivial⟩⟩

end Call

open Call in
/-- **A valid obligation holds of every call** (`CallHolds`, read as `Ensured`),
as stated and with no further premise. The obligation books a payment of `0` too,
so the state its update reaches may list a sender at `0` whom the entered state
does not list; `prog_blind` and `alike` show that neither the run nor a clause
tells the two apart. -/
theorem callHolds : CallHolds Ensured := by
  intro C f d s tx σ t nf hd ⟨φ, hφ, valid⟩ _ en inv
    ⟨Γ, pre, Γ', P, hent, H, heap, args, hpre, o, run, ht⟩
  obtain ⟨w, reqs, hw, hΓ, hP, hst, hconj⟩ := entry_pieces hent
  have sh := shape hw
  have nf' : ¬ (f == "constructor") = true := fun h => nf (beq_iff_eq.1 h)
  rw [if_neg nf'] at hst; unfold specObligation at hφ
  cases hk : specObligationWithContextV1 C f with
  | error => rw [hk] at hφ; cases hφ
  | ok k =>
  rw [hk] at hφ; cases hφ
  obtain ⟨hw', pre', U, hp', hU, land⟩ := obligation hk hΓ
  cases hw.symm.trans hw'
  -- the entered state, over the call's heap and arguments
  obtain ⟨b, hb, rfl⟩ := World.enter_ok en
  let σ₀ : State C [] := { s.observe with tx, H, heap }
  let σ₁ : State C Γ.ctx := σ₀.withEnv args
  have invs : ∀ r ∈ k.pieces.invariants, ∃ e ∈ C.inv, ∃ φ, e.fml C (invCtx C) = .ok r ∧
      r [] = .ok φ ∧ holds ({ s.observe with tx } : State C []) φ := fun r m => by
    obtain ⟨e, m, h⟩ := (mapM_mem sh.invariants).2 r m
    obtain ⟨φ, h', hφ⟩ := inv e m
    obtain ⟨r', h'', h'⟩ := bind_ok h'
    cases h.symm.trans h''; exact ⟨e, m, φ, h, h', hφ⟩
  have hpre' : holds σ₁ pre' := (conj_iff hp' σ₁).2 fun r m => by
    have hc := (conj_iff hconj σ₁).1 hpre
    rw [hst] at m
    rcases List.mem_append.1 m with m | m
    · exact hc r (List.mem_append_left _ m)
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨e, -, φ, h, h', hφ⟩ := invs r m
        obtain ⟨ψ, h'', i⟩ := inv_alike h (Δ := Γ) h'
        exact ⟨ψ, h'', (i { s.observe with tx } σ₁ rfl (fun _ => rfl) rfl rfl).1 hφ⟩
      · exact hc r (List.mem_append_right _ m)
  obtain ⟨old, oldNet, hu⟩ := sh.update
  have unpaid : k.pieces.declaration.payable = false → σ₁.tx.msgValue.1 = 0 := fun h => by
    obtain ⟨ψ, h, hψ⟩ := (conj_iff hconj σ₁).1 hpre _ (List.mem_append_left _ (sh.unpaid h))
    cases h
    exact congrArg Subtype.val (Option.some.inj ((holds_eq ..).1 hψ))
  rw [hu, Bool.eq_false_iff.2 nf'] at hU
  obtain ⟨h, a, N, g, past, olds, booked, l⟩ := enters (σ := σ₁) (b := b) (params_snap hΓ) unpaid hb hU
  have hm := land σ₀ args (valid σ₀) hpre' l
  -- the call runs alike from the ledger the update leaves
  let σ₂ : State C Γ.ctx := { σ₁ with net := s.booked tx, selfBalance := b }
  change P.run σ₂ = .ok o at run
  have hrun : P.run (swap σ₂ N) = P.runC (swap σ₂ N) := congrFun (Prog.runR_eq P) _
  have hrun' : P.run σ₂ = P.runC σ₂ := congrFun (Prog.runR_eq P) _
  have blind := prog_blind P σ₂ N booked
  rw [← hrun, ← hrun', run] at blind
  rcases Rel.cases blind with ⟨_, _, e, run', N', booked', rfl⟩ | ⟨_, e, _⟩ <;> cases e
  obtain ⟨env, hold, hpost⟩ := ends k.modal past hP olds hm run'
  have posts := (conj_iff k.modal.postEquation _).1 hpost
  have posts := fun r m => posts r (k.pieces.postsEquation ▸ m)
  refine ⟨fun e m => ⟨k, hk, ?_⟩, o.st.withEnv (), ht, fun e m => ?_⟩
  · have hd' := k.pieces.declarationEquation
    rw [if_neg nf', hd] at hd'
    cases hd'
    obtain ⟨r, mr, hr⟩ := mapM_get k.pieces.ensuresEquation e m
    obtain ⟨ψ, h', hψ⟩ := posts r (List.mem_append_left _ (List.mem_append_right _ mr))
    have good : CtxGood False k.pieces.postContext :=
      ⟨by rw [sh.post.1]; exact good_app0 _ _, by rw [post_memory hw]; exact good_app0 _ _,
        fun _ _ _ h => h⟩
    obtain ⟨ψ', h'', i⟩ := alike _ e (Nat.lt_succ_self _) good r hr Into.self ψ h'
    cases h'.symm.trans h''
    have near : Near False (o.st.withEnv env) ((swap o.st N').withEnv env) :=
      ⟨rfl, booked', rfl, rfl, fun _ => rfl, .inr ⟨N', rfl⟩⟩
    exact ⟨o.st.withEnv env, r, ψ, ht, fun i _ => hold i, hr, h', (i _ _ near).2 hψ⟩
  · obtain ⟨r, mr, hr⟩ := mapM_get sh.invariants e m
    obtain ⟨_, _, φ, _, h', _⟩ := invs r mr
    obtain ⟨ψ, h'', hψ⟩ := posts r (List.mem_append_left _ (List.mem_append_left _ mr))
    obtain ⟨ψ', h₃, i⟩ := inv_alike hr (Δ := k.modal.names) h'
    cases h''.symm.trans h₃; refine ⟨φ, ?_, (i _ _ rfl booked' rfl rfl).2 hψ⟩
    show (e.fml C (invCtx C) >>= fun φ => φ []) = _
    rw [hr]; exact h'

/-- info: 'Solidity.MachineSpec.callHolds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callHolds

end Solidity.MachineSpec
