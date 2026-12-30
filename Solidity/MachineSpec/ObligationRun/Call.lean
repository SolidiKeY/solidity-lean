import Solidity.MachineSpec.LifetimeCompose
import Solidity.MachineSpec.ObligationRun.Pieces
import Solidity.Semantics.Surface.LowerCorrect.TurnMatch

/-!
# A run does not see how the ledger lists a `0`

For a payable function called with no value the update of an obligation adds a ledger
entry `0` for an unlisted sender where `World.enter` adds none.

* `prog_blind`: a program ends alike from two ledgers that differ in which addresses
  they list at `0`.
-/

namespace Solidity.MachineSpec.Call

open Lifetime Semantics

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

end Solidity.MachineSpec.Call
