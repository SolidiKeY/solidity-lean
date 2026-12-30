import Solidity.Site.Playground.GoalProof.Transport.Map
import Solidity.Semantics.RunWk

/-! # States and expression values carried to a contract with other functions

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-contract-transport`).
`state fs σ` is `σ` over `withFuns C fs`: the storage, heap, ledger, balance and
transaction are the same, and only a storage reference held by an alias local is
rebuilt. Every expression mapped by `Transport/Map.lean` evaluates in the mapped
state to its value there, or halts alike. -/

namespace Solidity.Site.Playground.GoalProof.Transport

open Solidity

variable {C : Contract} (fs : List (Name × FunDecl)) {Γ : Ctx} {H : HTy}

/-! ## References, locals and states -/

def sref {T : Ty} (r : SRef C T) : SRef (withFuns C fs) T := ⟨r.root, r.hroot, r.path⟩

/-- What a local holds, carried over. -/
def den : (t : LTy) → t.TDenote C H → t.TDenote (withFuns C fs) H
  | .val _, v => v
  | .alias _, a => a.map (sref fs)
  | .mem _, r => r
  | .old, st => st
  | .oldNet, l => l
  | .kint, n => n

def env : {Γ : Ctx} → TEnv C H Γ → TEnv (withFuns C fs) H Γ
  | [], _ => ()
  | t :: _, e => (den fs t e.1, env e.2)

/-- A state carried over. -/
def state (σ : State C Γ) : State (withFuns C fs) Γ :=
  { storage := σ.storage, H := σ.H, heap := σ.heap, env := env fs σ.env, net := σ.net,
    selfBalance := σ.selfBalance, tx := σ.tx }

def out (o : Out C H Γ) : Out (withFuns C fs) H Γ := ⟨state fs o.st, o.ext⟩

theorem get_env {t : LTy} : {Γ : Ctx} → (i : Idx Γ t) → (e : TEnv C H Γ) →
    TEnv.get i (env fs e) = den fs t (TEnv.get i e)
  | _, .here, _ => rfl
  | _, .there i, e => get_env i e.2

theorem set_env {t : LTy} : {Γ : Ctx} → (i : Idx Γ t) → (v : t.TDenote C H) → (e : TEnv C H Γ) →
    TEnv.set i (den fs t v) (env fs e) = env fs (TEnv.set i v e)
  | _, .here, _, _ => rfl
  | _, .there i, v, e => congrArg (Prod.mk _) (set_env i v e.2)

theorem drop_env : {Δ : Ctx} → (h : Ext Γ Δ) → (e : TEnv C H Δ) →
    TEnv.drop h (env fs e) = env fs (TEnv.drop h e)
  | _, .refl, _ => rfl
  | _, .push h, e => drop_env h e.2

theorem append_env : (ρ : Ctx) → (r : TEnv C H ρ) → (e : TEnv C H Γ) →
    TEnv.append ρ (env fs r) (env fs e) = env fs (TEnv.append ρ r e)
  | [], _, _ => rfl
  | _ :: ρ, r, e => congrArg (Prod.mk _) (append_env ρ r.2 e)

theorem take_env : (ρ : Ctx) → (e : TEnv C H (ρ ++ Γ)) →
    TEnv.take ρ (env fs e) = env fs (TEnv.take ρ e)
  | [], _ => rfl
  | _ :: ρ, e => congrArg (Prod.mk _) (take_env ρ e.2)

theorem wk_env {H' : HTy} (h : H <+: H') : (Γ : Ctx) → (e : TEnv C H Γ) →
    TEnv.wk h Γ (env fs e) = env fs (TEnv.wk h Γ e)
  | [], _ => rfl
  | t :: Γ, e => by
    show (LTy.TDenote.wk h t (den fs t e.1), TEnv.wk h Γ (env fs e.2)) =
      (den fs t (LTy.TDenote.wk h t e.1), env fs (TEnv.wk h Γ e.2))
    rw [wk_env h Γ e.2]
    cases t <;> rfl

theorem setLocal_state {t : LTy} (σ : State C Γ) (i : Idx Γ t) (v : t.TDenote C σ.H) :
    (state fs σ).setLocal i (den fs t v) = state fs (σ.setLocal i v) := by
  simp only [State.setLocal, state, set_env]

theorem drop_state {Δ : Ctx} (h : Ext Γ Δ) (σ : State C Δ) :
    (state fs σ).drop h = state fs (σ.drop h) := by
  simp only [State.drop, state, drop_env]

/-- A state grown, carried over. -/
def grew {α : HTy → Type} (g : Grew C Γ H α) : Grew (withFuns C fs) Γ H α :=
  ⟨state fs g.st, g.ext, g.val⟩

theorem grow_state {α : HTy → Type} (σ : State C Γ) (g : Grown σ.H α) :
    State.grow (state fs σ) g = grew fs (σ.grow g) :=
  congrArg (fun e => (⟨⟨σ.storage, g.H', g.heap, e, σ.net, σ.selfBalance, σ.tx⟩, g.ext, g.val⟩ :
    Grew (withFuns C fs) Γ σ.H α)) (wk_env fs g.ext Γ σ.env)

/-! ## Results -/

theorem map_bindT {α β γ : Type} (f : α → β) (x : TRes α) (g : β → TRes γ) :
    Except.map f x >>= g = x >>= fun a => g (f a) := by cases x <;> rfl

theorem bindT_congr {α β : Type} {x : TRes α} {f g : α → TRes β} (h : ∀ a, f a = g a) :
    x >>= f = x >>= g := congrArg _ (funext h)

/-! ## Expressions -/

section Eval

variable (σ : State C Γ)

theorem simple_evalT {p : PrimTy} (s : Simple C Γ p) :
    (simple fs s).evalT (state fs σ) = s.evalT σ := by
  cases s with
  | «local» i => exact get_env fs i σ.env
  | env k hp => cases hp; cases k <;> rfl
  | _ => rfl

mutual

theorem spath_resolveT : {T : Ty} → (b : SPath C Γ T) →
    (spath fs b).resolveT (state fs σ) = (b.resolveT σ).map (sref fs)
  | _, .alias i => by
    simp only [spath, SPath.resolveT, state, get_env, den]
    cases (TEnv.get i σ.env : Option (SRef C _)) <;> rfl
  | _, .loc l => by simp only [spath, SPath.resolveT, loc_resolveT l]

theorem loc_resolveT : {T : Ty} → (l : Loc C Γ T) →
    (loc fs l).resolveT (state fs σ) = (l.resolveT σ).map (sref fs)
  | _, .root _ _ => rfl
  | _, .field b _ _ => by
    simp only [loc, Loc.resolveT, spath_resolveT b, map_bindT, TRes.map_bind]; rfl
  | _, .index it b i => by
    simp only [loc, Loc.resolveT, spath_resolveT b, val_evalT i, map_bindT, TRes.map_bind]; rfl

theorem mpath_mvalT : {T : Ty} → (b : MPath C Γ T) →
    (mpath fs b).mvalT (state fs σ) = b.mvalT σ
  | _, .var i _ => by
    simp only [mpath, MPath.mvalT, state, get_env, den]
    cases (TEnv.get i σ.env : Option (HRef σ.H _)) <;> rfl
  | _, .loc l => by simp only [mpath, MPath.mvalT, mloc_addrT l]; rfl

theorem mloc_addrT : {T : Ty} → (l : MLoc C Γ T) →
    (mloc fs l).addrT (state fs σ) = l.addrT σ
  | _, .field b _ _ => by simp only [mloc, MLoc.addrT, mpath_mvalT b]; rfl
  | _, .index _ b i => by simp only [mloc, MLoc.addrT, mpath_mvalT b, val_evalT i]; rfl

theorem val_evalT : {p : PrimTy} → (v : Val C Γ p) → (val fs v).evalT (state fs σ) = v.evalT σ
  | _, .simple s => by simp only [val, Val.evalT, simple_evalT]
  | _, .read l => by simp only [val, Val.evalT, loc_resolveT l, map_bindT]; rfl
  | _, .binop _ _ _ a b => by simp only [val, Val.evalT, val_evalT a, val_evalT b]
  | _, .unop _ _ _ a => by simp only [val, Val.evalT, val_evalT a]
  | _, .ternary c a b => by simp only [val, Val.evalT, val_evalT c, val_evalT a, val_evalT b]
  | _, .readMem l => by simp only [val, Val.evalT, mloc_addrT l]; rfl
  | _, .len b _ => by simp only [val, Val.evalT, spath_resolveT b, map_bindT]; rfl
  | _, .mlen b _ => by simp only [val, Val.evalT, mpath_mvalT b]; rfl
  | _, .modular _ a b k => by simp only [val, Val.evalT, val_evalT a, val_evalT b, val_evalT k]
  | _, .hash _ b _ => by simp only [val, Val.evalT, mpath_mvalT b]; rfl

end

theorem src_valueT {T : Ty} (r : Src C Γ T) : (src fs r).valueT (state fs σ) = r.valueT σ := by
  cases r <;> simp only [src, Src.valueT, val_evalT, spath_resolveT, mpath_mvalT, map_bindT] <;> rfl

theorem msrc_mvalT {T : Ty} (r : MSrc C Γ T) : (msrc fs r).mvalT (state fs σ) = r.mvalT σ := by
  cases r <;> simp only [msrc, MSrc.mvalT, val_evalT, mpath_mvalT]

theorem arhs_evalT {R : RefTy} (r : ARhs C Γ R) :
    (arhs fs r).evalT (state fs σ) = (r.evalT σ).map fun x => (x.1, sref fs x.2) := by
  cases r <;> simp only [arhs, ARhs.evalT, spath_resolveT, map_bindT, TRes.map_bind]
  · rfl
  · refine bindT_congr fun r => ?_
    show (if σ.storage.full r then _ else _) = Except.map _ (if σ.storage.full r then _ else _)
    split <;> first | rfl | (simp only [TRes.map_bind]; rfl)

theorem mrhs_evalT {R : RefTy} (r : MRhs C Γ R) :
    (mrhs fs r).evalT (state fs σ) = (r.evalT σ).map (grew fs) := by
  have hg : ∀ {v v' : SVal (.ref R)} (hm : (Ty.ref R).mapFree = true), v = v' →
      (Except.ok ⟨((state fs σ).copyStToMG v hm).st, ((state fs σ).copyStToMG v hm).ext,
        ((state fs σ).copyStToMG v hm).val⟩ : TRes (Grew _ Γ σ.H (HRef · R))) =
      .ok (grew fs ⟨(σ.copyStToMG v' hm).st, (σ.copyStToMG v' hm).ext, (σ.copyStToMG v' hm).val⟩) := by
    rintro v _ hm rfl
    exact congrArg (fun g : Grew _ Γ σ.H (MVal · (.ref R)) =>
      (Except.ok ⟨g.st, g.ext, g.val⟩ : TRes (Grew _ Γ σ.H (HRef · R)))) (grow_state fs σ _)
  cases r with
  | alias p => simp only [mrhs, MRhs.evalT, mpath_mvalT, TRes.map_bind]; rfl
  | copy p hm =>
    simp only [mrhs, MRhs.evalT, spath_resolveT, map_bindT, TRes.map_bind]
    exact bindT_congr fun r => bindT_congr fun v => hg hm rfl
  | newArr n h => exact hg _ (by rw [simple_evalT])

theorem args_evalT : {ps : Ctx} → (as : Args C Γ ps) →
    (args fs as).evalT (state fs σ) = (as.evalT σ).map (env fs)
  | _, .nil => rfl
  | _, .snoc as _ _ e => by
    show ((args fs as).evalT (state fs σ) >>= fun r => (val fs e).evalT (state fs σ) >>= _) =
      Except.map _ (as.evalT σ >>= fun r => e.evalT σ >>= _)
    simp only [args_evalT as, val_evalT, map_bindT, TRes.map_bind]; rfl
  | _, .snocStorage as _ _ e => by
    show ((args fs as).evalT (state fs σ) >>= fun r => (spath fs e).resolveT (state fs σ) >>= _) =
      Except.map _ (as.evalT σ >>= fun r => e.resolveT σ >>= _)
    simp only [args_evalT as, spath_resolveT, map_bindT, TRes.map_bind]; rfl
  | _, .snocMemory as _ _ e => by
    show ((args fs as).evalT (state fs σ) >>= fun r => (mpath fs e).mvalT (state fs σ) >>= _) =
      Except.map _ (as.evalT σ >>= fun r => e.mvalT σ >>= _)
    simp only [args_evalT as, mpath_mvalT, map_bindT, TRes.map_bind]; rfl

theorem extCall_keyT (c : ExtCall C Γ) : (extCall fs c).keyT (state fs σ) = c.keyT σ := by
  simp only [ExtCall.keyT, extCall, simple_evalT, List.map_map, Function.comp_def]

theorem revPart_evalT (p : RevPart C Γ) : (revPart fs p).evalT (state fs σ) = p.evalT σ := by
  cases p with
  | word v => simp only [revPart, RevPart.evalT, val_evalT]
  | mem kind i =>
    simp only [revPart, RevPart.evalT]
    rw [show (MPath.var i rfl).mvalT (state fs σ) = (MPath.var i rfl).mvalT σ from
      mpath_mvalT fs σ (.var i rfl)]
    rfl
  | _ => rfl

end Eval

end Solidity.Site.Playground.GoalProof.Transport
