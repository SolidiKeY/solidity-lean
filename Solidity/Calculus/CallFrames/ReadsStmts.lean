import Solidity.Calculus.CallFrames.Sound
import Solidity.Calculus.CallFrames.Agree
import Solidity.Theory.Mutability.Pure

/-!
# Expressions and statements of a callee checked against its reads

From two storages that agree on `R`, an expression checked against `reads R`
has the same value (`readsV_sound`, `readsA_sound`).  Of the statements, a call
that returns no memory, a loop, `Person storage p = q;` and `x ⊕= e;` with `x` a
local have the same run but for the storage (`swap`); a call and a loop take
this of their body.  The other
statements have no lemma here, and the induction over a body is not proved in
this module.
-/

namespace Solidity.CallFrames

open Semantics (Selector lookupBy structDef)

variable {C : Contract} {ps : Ctx}

/-! ## Expressions -/

section Exprs

variable {σ₀ : State C ps} {Γ : Ctx} {σ : State C Γ} {α : AbsEnv C ps Γ} {R : List (Sym C ps)}
  {st' : Storage C}

theorem nearSet_sound {y : Option (Sym C ps)} (h : nearSet R y = true)
    {U : Ty} {r : SRef C U} (hy : ∀ z, y = some z → ∃ s, z.shape σ₀ = some s ∧ s.Fits r) :
    ∃ s ∈ shapesOf σ₀ R, ¬ s.Apart r := by
  cases y with
  | none => cases h
  | some y =>
    obtain ⟨d, hd, hc⟩ := List.any_eq_true.1 (show (R.any fun d => d.meets y) = true from h)
    obtain ⟨s, hs, hf⟩ := hy y rfl
    obtain ⟨s', hs', hc'⟩ := Sym.meets_sound hc hs hf
    exact ⟨s', List.mem_filterMap.2 ⟨d, hd, hs'⟩, hc'⟩

/-- What reads only the length of a value is the same where the length is. -/
theorem bind_congr_size {U : Ty} {β : Type} {x y : Option (SVal U)} {f : SVal U → Option β}
    (hf : ∀ v w, size v = size w → f v = f w) (h : x.map size = y.map size) :
    x.bind f = y.bind f := by
  cases x <;> cases y
  · rfl
  · cases h
  · cases h
  · exact hf _ _ (Option.some.inj h)

/-- An index is in bounds in both storages when the length agrees. -/
theorem checkIndex_congr {T : RefTy} {k : PrimTy} {V : Ty} (it : IndexTy T k V)
    {st st' : Storage C} {r : SRef C (.ref T)} {i : k.Denote}
    (h : (st'.find r).map size = (st.find r).map size) :
    st'.checkIndex r it i = st.checkIndex r it i := by
  refine bind_congr_size (fun v w h => ?_) h
  cases it with
  | map => rfl
  | arr a => cases a with
    | fixed => rfl
    | dyn => cases v; cases w; cases (show _ = _ from h); rfl

theorem len_congr {st st' : Storage C} {E : Ty} {r : SRef C (.ref (.array E))}
    (h : (st'.find r).map size = (st.find r).map size) : st'.len r = st.len r :=
  bind_congr_size (fun v w h => by cases v; cases w; cases (show _ = _ from h); rfl) h

mutual

theorem readsP_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env)
    (hr : AgreeOn (shapesOf σ₀ R) σ.storage st') : {T : Ty} → (b : SPath C Γ T) →
    readsP R α b = true → b.resolveT (σ.withStorage st') = b.resolveT σ
  | _, .alias i, _ => by
    unfold SPath.resolveT
    cases h : TEnv.get i σ.env <;>
      simp only [show TEnv.get i (σ.withStorage st').env = _ from h]
  | _, .loc l, h => readsL_sound hs ha hr l h

theorem readsL_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env)
    (hr : AgreeOn (shapesOf σ₀ R) σ.storage st') : {T : Ty} → (l : Loc C Γ T) →
    readsL R α l = true → l.resolveT (σ.withStorage st') = l.resolveT σ
  | _, .root _ _, _ => rfl
  | _, .field b _ _, h => by
    simp only [Loc.resolveT, readsP_sound hs ha hr b h]
  | _, .index it b i, h => by
    simp only [readsL, Bool.and_eq_true] at h
    simp only [Loc.resolveT, readsP_sound hs ha hr b h.1.1, readsV_sound hs ha hr i h.1.2]
    cases hb : b.resolveT σ with
    | error => rfl
    | ok r =>
      simp only [ok_bind]
      cases i.evalT σ with
      | error => rfl
      | ok k =>
        simp only [ok_bind]
        rw [show (σ.withStorage st').storage.checkIndex r it k = σ.storage.checkIndex r it k from
          checkIndex_congr it (hr.size r (nearSet_sound h.2 (symP_sound hs ha b hb)))]

/-- **A value that reads `R` only is the same in a storage that agrees on
`R`**: `balances[a]` with `reads balances[a]`. -/
theorem readsV_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env)
    (hr : AgreeOn (shapesOf σ₀ R) σ.storage st') : {p : PrimTy} → (v : Val C Γ p) →
    readsV R α v = true → v.evalT (σ.withStorage st') = v.evalT σ
  | _, .simple s, _ => by cases s <;> rfl
  | _, .read l, h => by
    simp only [readsV, Bool.and_eq_true] at h
    simp only [Val.evalT, readsL_sound hs ha hr l h.1]
    cases hl : l.resolveT σ with
    | error => rfl
    | ok r =>
      simp only [ok_bind]
      rw [show (σ.withStorage st').storage.find r = σ.storage.find r from
        hr.find r (inSet_sound h.2 (symL_sound hs ha l hl))]
  | _, .binop op _ _ a b, h => by
    simp only [readsV, Bool.and_eq_true] at h
    simp only [Val.evalT, readsV_sound hs ha hr a h.1, readsV_sound hs ha hr b h.2]
  | _, .unop op _ _ a, h => by
    simp only [Val.evalT, readsV_sound hs ha hr a h]
  | _, .ternary c a b, h => by
    simp only [readsV, Bool.and_eq_true] at h
    simp only [Val.evalT, readsV_sound hs ha hr c h.1.1, readsV_sound hs ha hr a h.1.2,
      readsV_sound hs ha hr b h.2]
  | _, .len b hp, h => by
    simp only [readsV, Bool.and_eq_true] at h
    simp only [Val.evalT, readsP_sound hs ha hr b h.1]
    cases hb : b.resolveT σ with
    | error => rfl
    | ok r =>
      simp only [ok_bind]
      rw [show (σ.withStorage st').storage.len r = σ.storage.len r from
        len_congr (hr.size r (nearSet_sound h.2 (symP_sound hs ha b hb)))]
  | _, .modular op a b k, h => by
    simp only [readsV, Bool.and_eq_true] at h
    simp only [Val.evalT, readsV_sound hs ha hr a h.1.1, readsV_sound hs ha hr b h.1.2,
      readsV_sound hs ha hr k h.2]
  | _, .readMem _, h | _, .mlen .., h | _, .hash .., h => by cases h

end

theorem readsA_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env)
    (hr : AgreeOn (shapesOf σ₀ R) σ.storage st') : {qs : Ctx} → (as : Args C Γ qs) →
    readsA R α as = true → as.evalT (σ.withStorage st') = as.evalT σ
  | _, .nil, _ => rfl
  | _, .snoc as p _ e, h => by
    have h : (readsA R α as && readsV R α e) = true := h
    rw [Bool.and_eq_true] at h
    show (do let r ← as.evalT (σ.withStorage st'); let v ← e.evalT (σ.withStorage st'); pure (v, r))
      = (do let r ← as.evalT σ; let v ← e.evalT σ; pure (v, r))
    rw [readsA_sound hs ha hr as h.1, readsV_sound hs ha hr e h.2]
    rfl
  | _, .snocStorage as T _ e, h => by
    have h : (readsA R α as && readsP R α e) = true := h
    rw [Bool.and_eq_true] at h
    show (do let r ← as.evalT (σ.withStorage st'); let v ← e.resolveT (σ.withStorage st')
             pure (some v, r))
      = (do let r ← as.evalT σ; let v ← e.resolveT σ; pure (some v, r))
    rw [readsA_sound hs ha hr as h.1, readsP_sound hs ha hr e h.2]
    rfl
  | _, .snocMemory .., h => by cases h

end Exprs

/-! ## Programs -/

/-- An outcome with its storage replaced. -/
def swap {H : HTy} {Γ : Ctx} (st' : Storage C) (o : Out C H Γ) : Out C H Γ :=
  ⟨o.st.withStorage st', o.ext⟩

/-- `TLoop.run_map` over an invariant `P`: a loop whose turns from `P` commute
with `f` commutes with it.  It is that lemma on the states that satisfy `P`. -/
theorem TLoop_run_map {α : Type} {body body' : α → TRes α} {c c' : α → TRes Bool} (f : α → α)
    {P : α → Prop} (hP : ∀ a, P a → ∀ b, body a = .ok b → P b)
    (hc : ∀ a, P a → c' (f a) = c a) (hb : ∀ a, P a → body' (f a) = (body a).map f)
    {σ : α} (h0 : P σ) : TLoop.run body' c' (f σ) = (TLoop.run body c σ).map f := by
  let body₀ (a : { a // P a }) : TRes { a // P a } :=
    match h : body a.1 with
    | .ok b => .ok ⟨b, hP a.1 a.2 b h⟩
    | .error e => .error e
  have h₀ (a : { a // P a }) : body a.1 = (body₀ a).map Subtype.val := by
    dsimp only [body₀]
    split <;> (rename_i h; exact h)
  rw [TLoop.run_map (body := body₀) (c := fun a => c a.1) Subtype.val (fun _ => rfl) h₀ ⟨σ, h0⟩,
    TLoop.run_map (body := body₀) (c := fun a => c a.1) (fun a => f a.1) (fun a => hc a.1 a.2)
      (fun a => by rw [hb a.1 a.2, h₀ a]; cases body₀ a <;> rfl) ⟨σ, h0⟩]
  cases TLoop.run body₀ (fun a => c a.1) ⟨σ, h0⟩ <;> rfl

section Progs

variable {σ₀ : State C ps} {R : List (Sym C ps)} {st' : Storage C}

/-- A callee is entered the same from another storage. -/
theorem enterT_swap {qs rs Γ Γ' : Ctx} (ret : CallRet Γ rs Γ') (hm : ret.noMem = true)
    (τ : State C qs) : ret.enterT (τ.withStorage st') = swap st' (ret.enterT τ) := by
  have hf := ret.enterT_frame (μ := .view) hm τ
  refine (Theory.Mutability.CallRet.enterT_withOutside
    ⟨st', τ.net, τ.selfBalance, τ.tx⟩ ret hm τ).trans ?_
  rw [← (hf.keeps (by decide)).2, ← hf.selfBalance (by decide), ← hf.tx]
  rfl

theorem call_swap {Γ Γ' qs rs Γf : Ctx} {σ : State C Γ} {α : AbsEnv C ps Γ}
    (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) (hr : AgreeOn (shapesOf σ₀ R) σ.storage st')
    (args : Args C Γ qs) (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ qs) Γf)
    (hm : ret.noMem = true) (hra : readsA R α args = true)
    (ih : ∀ {τ : State C (rs ++ qs)}, Sync σ₀ τ →
      Agree σ₀ _ (AbsEnv.append rs (AbsEnv.unk rs) (absArgs α args)) τ.env →
      AgreeOn (shapesOf σ₀ R) τ.storage st' →
      Prog.run (τ.withStorage st') body = (Prog.run τ body).map (swap st')) :
    TRun.call args ret body.ext body.runR (σ.withStorage st') =
      (TRun.call args ret body.ext body.runR σ).map (swap st') := by
  rw [TRun.call_eq, TRun.call_eq, readsA_sound hs ha hr args hra]
  cases hA : args.evalT σ with
  | error => rfl
  | ok a =>
    show TRun.callFrom ret body.ext body.runR (σ.withStorage st')
        (ret.enterT ((σ.withEnv a).withStorage st')) =
      (TRun.callFrom ret body.ext body.runR σ (ret.enterT (σ.withEnv a))).map (swap st')
    rw [enterT_swap ret hm]
    obtain ⟨hk, hag⟩ := enterT_sound (σ₀ := σ₀) ret hm (σ.withEnv a) []
    have h := ih (hk.sync hs) (hag (absArgs_sound hs ha args hA)) (hr.keep hk.storage)
    unfold TRun.callFrom
    show ((body.runR ((ret.enterT (σ.withEnv a)).st.withStorage st')) >>= _) = _
    rw [show body.runR ((ret.enterT (σ.withEnv a)).st.withStorage st') = _ from h]
    show _ = ((body.runR (ret.enterT (σ.withEnv a)).st) >>= _).map _
    change _ = (((Prog.run (ret.enterT (σ.withEnv a)).st body)) >>= _).map _
    cases Prog.run (ret.enterT (σ.withEnv a)).st body <;> rfl

/-- Nothing is in the empty set. -/
theorem no_write {y : Option (Sym C ps)} (h : inSet [] y = true) : False := by
  cases y <;> cases h

/-- `Person storage p = q;` followed. -/
theorem declStorage_swap {Γ : Ctx} {α : AbsEnv C ps Γ} {σ : State C Γ} (hs : Sync σ₀ σ)
    (ha : Agree σ₀ Γ α σ.env) (hr : AgreeOn (shapesOf σ₀ R) σ.storage st') (T : RefTy) (x : Var)
    (init : Option (ARhs C Γ T))
    {β : AbsEnv C ps (.alias T :: Γ)} (hf : Stmt.flow [] (some R) (.declStorage T x init) α = some β) :
    Stmt.run (σ.withStorage st') (.declStorage T x init) = (Stmt.run σ (.declStorage T x init)).map (swap st') := by
  change TRun.declStorage T init (σ.withStorage st') = (TRun.declStorage T init σ).map _
  cases init with
  | none => rfl
  | some r =>
    obtain ⟨y, hy, _⟩ := Option.map_eq_some_iff.1
      (show (flowRhs [] (some R) α r).map _ = some β from hf)
    cases r with
    | path p =>
      obtain ⟨hc, _⟩ := check_some hy
      simp only [TRun.declStorage, ARhs.evalT, readsP_sound hs ha hr p hc]
      cases p.resolveT σ <;> rfl
    | push b _ => obtain ⟨hc, _⟩ := check_some hy; exact (no_write hc).elim

/-- `x ⊕= e;` followed: `x` is a local, since the callee writes no storage. -/
theorem opAssign_swap {Γ : Ctx} {α : AbsEnv C ps Γ} {σ : State C Γ} (hs : Sync σ₀ σ)
    (ha : Agree σ₀ Γ α σ.env) (hr : AgreeOn (shapesOf σ₀ R) σ.storage st') {p : PrimTy}
    (op : BinOp) {hop : op.hasCompoundAssign = true} {hp : p.isNumeric = true}
    (l : OpLoc C Γ p) (r : Val C Γ p)
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow [] (some R) (.opAssign op hop hp l r) α = some β) :
    Stmt.run (σ.withStorage st') (.opAssign op hop hp l r) = (Stmt.run σ (.opAssign op hop hp l r)).map (swap st') := by
  obtain ⟨hc, hf⟩ := check_some hf
  change TRun.opAssign op l r (σ.withStorage st') = (TRun.opAssign op l r σ).map _
  simp only [TRun.opAssign, readsV_sound hs ha hr r hc]
  cases r.evalT σ with
  | error => rfl
  | ok v =>
    cases l with
    | «local» i =>
      simp only [ok_bind, OpLoc.storeT]
      show (TRes.ofOpt (compoundT op _ (PrimTy.key (TEnv.get i σ.env)) (PrimTy.key v)) >>= _) = _
      cases compoundT op _ (PrimTy.key (TEnv.get i σ.env)) (PrimTy.key v) <;> rfl
    | root | field | index => unfold flowO at hf; obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
    | mfield | mindex => cases hf

/-- A loop followed, given its body. -/
theorem loop_swap {Γ : Ctx} {α : AbsEnv C ps Γ} {σ : State C Γ} (hs : Sync σ₀ σ)
    (ha : Agree σ₀ Γ α σ.env) (hr : AgreeOn (shapesOf σ₀ R) σ.storage st') {Γ₁ : Ctx} (a : LoopAnn C Γ)
    (c : Val C Γ .bool) (body : Prog C Γ Γ₁)
    (ih : ∀ {α : AbsEnv C ps Γ} {β : AbsEnv C ps Γ₁}, Prog.flow [] (some R) body α = some β →
      ∀ {τ : State C Γ}, Sync σ₀ τ → Agree σ₀ Γ α τ.env → AgreeOn (shapesOf σ₀ R) τ.storage st' →
      Prog.run (τ.withStorage st') body = (Prog.run τ body).map (swap st'))
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow [] (some R) (.loop a c body) α = some β) :
    Stmt.run (σ.withStorage st') (.loop a c body) = (Stmt.run σ (.loop a c body)).map (swap st') := by
  obtain ⟨hc, hf⟩ := check_some hf
  rw [Bool.and_eq_true] at hc
  obtain ⟨β', hb, hf⟩ := Option.bind_eq_some_iff.1 hf
  obtain ⟨hle, _⟩ := check_some hf
  show TLoop.run (fun o : Out C σ.H _ => (body.runR o.st).map
      fun o' => ⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩) (fun o => c.evalT o.st)
      (swap st' ⟨σ, List.prefix_refl _⟩) = (TLoop.run (fun o : Out C σ.H _ =>
        (body.runR o.st).map fun o' => ⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩)
        (fun o => c.evalT o.st) ⟨σ, List.prefix_refl _⟩).map (swap st')
  refine TLoop_run_map (swap st')
    (P := fun a : Out C σ.H _ => Kept [] σ a.st ∧ Agree σ₀ Γ _ a.st.env)
    (fun a hP a' h => ?_) (fun a hP => ?_) (fun a hP => ?_)
    ⟨.same rfl rfl rfl rfl, Agree.le Γ hc.1 ha⟩
  · obtain ⟨o', hq, rfl⟩ := tmap_ok_inv h
    obtain ⟨hk, hag⟩ := Prog.flow_sound body hb (hP.1.sync hs) hP.2 hq
    exact ⟨hP.1.trans (hk.envR _), Agree.le Γ hle (hag.drop body.ext)⟩
  · exact readsV_sound (hP.1.sync hs) hP.2 (hr.keep hP.1.storage) c hc.2
  · dsimp only
    rw [show body.runR (swap st' a).st = _ from
      ih hb (hP.1.sync hs) hP.2 (hr.keep hP.1.storage), show body.runR a.st = Prog.run a.st body from rfl]
    cases Prog.run a.st body <;> rfl

end Progs

end Solidity.CallFrames
