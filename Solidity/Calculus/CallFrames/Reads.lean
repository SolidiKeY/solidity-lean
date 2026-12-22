import Solidity.Calculus.CallFrames.Sound

/-!
# A checked callee reads its location set only

Dafny's `reads` for a function: `reads R body` (`CallFrames/Check.lean`) says
the callee writes nothing and reads the locations `R` only.  Then its run is
the same from any two storages that agree on `R` (`reads_sound`): it halts
the same way or returns the same values.  An effectful callee whose
`assignable` set shares no storage with `R` leaves such a storage
(`AgreeOn.ofFrame`), so `getOwner()` returns after `deposit(v);` what it
returned before (`reads_framed`).

Agreement on `R` (`AgreeOn`) is on every value in `R`, and on the length of
every array on the way to one: `values[i]` also reads `values.length`.
-/

namespace Solidity.CallFrames

open Semantics (Selector lookupBy structDef)

variable {C : Contract} {ps : Ctx}

/-! ## Storages that agree on a location set -/

/-- `st` and `st'` agree on the locations `S`: every value in `S`, and the
length of every array in `S` or above a location of `S`. -/
structure AgreeOn (S : List Shape) (st st' : Storage C) : Prop where
  find : ∀ {U : Ty} (r : SRef C U), (∃ s ∈ S, s.Covers r) → st'.find r = st.find r
  size : ∀ {U : Ty} (r : SRef C U), (∃ s ∈ S, ¬ s.Apart r) →
    (st'.find r).map size = (st.find r).map size

/-- The steps of two locations part at a common position. -/
def PartsS : List (Option Selector) → List (Option Selector) → Prop
  | a :: s, b :: t => (∃ x y, a = some x ∧ b = some y ∧ x ≠ y) ∨ PartsS s t
  | _, _ => False

/-- Two locations share no storage: `balances[a]` and `balances[b]` with
`a ≠ b`, or two state variables. -/
def Shape.Disjoint (s t : Shape) : Prop := s.root ≠ t.root ∨ PartsS s.steps t.steps

/-- No location of `S` shares storage with one of `T`. -/
def DisjointShapes (S T : List Shape) : Prop := ∀ s ∈ S, ∀ t ∈ T, s.Disjoint t

theorem parts_of_covers {s t : List (Option Selector)} {l : List Selector}
    (h : PartsS s t) (hc : CoversL t l) : PartsL s l := by
  induction s generalizing t l with
  | nil => exact h.elim
  | cons a s ih =>
    cases t with
    | nil => exact h.elim
    | cons b t =>
      cases l with
      | nil => exact hc.elim
      | cons x l =>
        rcases h with ⟨u, v, rfl, rfl, hne⟩ | h
        · exact .inl fun hh => hne ((hh u rfl).trans (hc.1 v rfl).symm)
        · exact .inr (ih h hc.2)

theorem not_covers_of_disjoint {s t : List (Option Selector)} {l : List Selector}
    (h : PartsS s t) (hn : ¬ PartsL t l) : ¬ CoversL s l := by
  induction s generalizing t l with
  | nil => exact h.elim
  | cons a s ih =>
    cases t with
    | nil => exact h.elim
    | cons b t =>
      cases l with
      | nil => exact id
      | cons x l =>
        intro hc
        have hb : Hit b x := Classical.byContradiction fun h => hn (.inl h)
        rcases h with ⟨u, v, rfl, rfl, hne⟩ | h
        · exact hne ((hc.1 u rfl).trans (hb v rfl).symm)
        · exact ih h (fun h => hn (.inr h)) hc.2

/-- **What a frame leaves alone, it agrees on**: past a call that is framed
by `S`, the storage agrees with the one before on any `T` disjoint from `S`. -/
theorem AgreeOn.ofFrame {S T : List Shape} {st st' : Storage C} (hd : DisjointShapes S T)
    (h : FramedBy S st st') : AgreeOn T st st' := by
  refine ⟨fun r ⟨t, ht, hr, hc⟩ => h.find r fun s hs => ?_,
    fun r ⟨t, ht, hr⟩ => h.size r fun s hs hc => ?_⟩
  · by_cases e : s.root = t.root
    · exact .inr (parts_of_covers ((hd s hs t ht).resolve_left fun h => h e) hc)
    · exact .inl fun h => e (h.trans hr.symm)
  · have e : t.root = r.root := Classical.byContradiction fun h => hr (.inl h)
    exact not_covers_of_disjoint
      ((hd s hs t ht).resolve_left fun h => h (hc.1.trans e.symm)) (fun h => hr (.inr h)) hc.2

/-- Agreement past a run that writes nothing. -/
theorem AgreeOn.keep {S : List Shape} {st st' st₁ : Storage C} (h : AgreeOn S st st')
    (hk : FramedBy [] st st₁) : AgreeOn S st₁ st' :=
  ⟨fun r hr => (h.find r hr).trans (hk.find r fun _ h => by cases h).symm,
    fun r hr => (h.size r hr).trans (by rw [hk.find r fun _ h => by cases h])⟩

/-! ### The static disjointness -/

theorem litParts_sound {σ : State C ps} {p q : PrimTy} (a : Simple C ps p) (b : Simple C ps q)
    (h : Step.parts.litParts (keyCode a) (keyCode b) = true) :
    (⟨p, a.evalT σ⟩ : (p : PrimTy) × p.Denote) ≠ ⟨q, b.evalT σ⟩ := by
  cases a <;> cases b <;>
    simp only [keyCode, Step.parts.litParts, Bool.false_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
  · obtain ⟨rfl, h⟩ := h
    intro he
    rename_i hn _ hm
    cases p with
    | uint => cases he; exact h rfl
    | int => cases he; exact h rfl
    | bool => simp only [PrimTy.inRange, Bool.false_eq_true] at hn
  · intro he
    cases he
    simp only [bne_self_eq_false, Bool.false_eq_true] at h

theorem Step.parts_sound {σ : State C ps} {d e : Step C ps} (h : d.parts e = true) :
    ∃ x y, d.label σ = some x ∧ e.label σ = some y ∧ x ≠ y := by
  cases d <;> cases e <;> simp only [Step.parts, Bool.false_eq_true, decide_eq_true_eq] at h
  · exact ⟨_, _, rfl, rfl, fun he => h (by cases he; rfl)⟩
  · exact ⟨_, _, rfl, rfl, fun he => litParts_sound _ _ h (by injection he)⟩
  · exact ⟨_, _, rfl, rfl, fun he => litParts_sound _ _ h (by injection he with he; rw [he])⟩

theorem Step.partsAll_sound {σ : State C ps} : (ds es : List (Step C ps)) →
    Step.partsAll ds es = true → PartsS (ds.map (Step.label σ)) (es.map (Step.label σ))
  | [], _, h => by cases h
  | _ :: _, [], h => by cases h
  | d :: ds, e :: es, h => by
    simp only [Step.partsAll, Bool.or_eq_true] at h
    exact h.imp Step.parts_sound (Step.partsAll_sound ds es)

theorem partsS_append_left : (l : List (Option Selector)) → {s t : List (Option Selector)} →
    PartsS s t → PartsS (l ++ s) (l ++ t)
  | [], _, _, h => h
  | _ :: l, _, _, h => .inr (partsS_append_left l h)

/-- **The static check of disjointness** (`LocSet.disjoint`) holds in every
state. -/
theorem LocSet.disjoint_sound {L R : LocSet C ps} (h : L.disjoint R = true) (σ : State C ps) :
    DisjointShapes (L.shapes σ) (R.shapes σ) := by
  intro s hs t ht
  obtain ⟨d, hd, hds⟩ := List.mem_filterMap.1 hs
  obtain ⟨e, he, het⟩ := List.mem_filterMap.1 ht
  have hde := List.all_eq_true.1 (List.all_eq_true.1 h d hd) e he
  obtain ⟨db, ds⟩ := d
  obtain ⟨eb, es⟩ := e
  unfold Sym.disjoint at hde
  cases db with
  | root r =>
    cases eb with
    | root r' =>
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hde
      cases hds
      cases het
      exact hde.imp id (Step.partsAll_sound ds es)
    | alias => cases hde
  | alias T i =>
    cases eb with
    | root => cases hde
    | alias T' j =>
      simp only [Bool.and_eq_true] at hde
      have hb := Base.same_sound (C := C) (a := .alias T i) (b := .alias T' j) hde.1
      rw [hb] at hds
      unfold Sym.shape at hds het
      dsimp only at hds het
      cases hbs : (Base.alias T' j : Base C ps).shape σ with
      | none => rw [hbs] at hds; cases hds
      | some b =>
        rw [hbs] at hds het
        cases hds
        cases het
        exact .inr (partsS_append_left b.steps (Step.partsAll_sound ds es hde.2))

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

/-- An index is in bounds in both storages when the length agrees. -/
theorem checkIndex_congr {T : RefTy} {k : PrimTy} {V : Ty} (it : IndexTy T k V)
    {st st' : Storage C} {r : SRef C (.ref T)} {i : k.Denote}
    (h : (st'.find r).map size = (st.find r).map size) :
    st'.checkIndex r it i = st.checkIndex r it i := by
  unfold Storage.checkIndex
  cases h' : st'.find r with
  | none =>
    cases h₀ : st.find r with
    | none => rfl
    | some => rw [h', h₀] at h; cases h
  | some v =>
    cases h₀ : st.find r with
    | none => rw [h', h₀] at h; cases h
    | some w =>
      rw [h', h₀] at h
      have h := Option.some.inj h
      cases it with
      | map => rfl
      | arr a =>
        cases a with
        | fixed => rfl
        | dyn =>
          cases v
          cases w
          simp only [size] at h
          subst h
          rfl

theorem len_congr {st st' : Storage C} {E : Ty} {r : SRef C (.ref (.array E))}
    (h : (st'.find r).map size = (st.find r).map size) : st'.len r = st.len r := by
  unfold Storage.len
  cases h' : st'.find r with
  | none =>
    cases h₀ : st.find r with
    | none => rfl
    | some => rw [h', h₀] at h; cases h
  | some v =>
    cases h₀ : st.find r with
    | none => rw [h', h₀] at h; cases h
    | some w =>
      rw [h', h₀] at h
      have h := Option.some.inj h
      cases v
      cases w
      simp only [size] at h
      subst h
      rfl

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

/-- A loop's run commutes with `f` where its steps do, over an invariant. -/
theorem TLoop_run_map {α : Type} {body body' : α → TRes α} {c c' : α → TRes Bool} (f : α → α)
    {P : α → Prop} (hP : ∀ τ, P τ → ∀ τ', TLoop.step body c τ = .inl τ' → P τ')
    (hf : ∀ τ, P τ → TLoop.step body' c' (f τ) =
      match TLoop.step body c τ with
      | .inl τ' => .inl (f τ')
      | .inr r => .inr (r.map f)) {σ : α} (h0 : P σ) :
    TLoop.run body' c' (f σ) = (TLoop.run body c σ).map f := by
  have key : ∀ n τ, P τ → TLoop.iterN body' c' n (f τ) =
      match TLoop.iterN body c n τ with
      | .inl τ' => .inl (f τ')
      | .inr r => .inr (r.map f) := by
    intro n
    induction n with
    | zero => intro τ _; rfl
    | succ n ih =>
      intro τ hτ
      simp only [TLoop.iterN]
      rw [hf τ hτ]
      cases hs : TLoop.step body c τ with
      | inl τ' => exact ih τ' (hP τ hτ τ' hs)
      | inr r => rfl
  by_cases hex : ∃ r n, TLoop.iterN body c n σ = .inr r
  · obtain ⟨r, n, hn⟩ := hex
    rw [TLoop.run_of_iterN hn]
    exact TLoop.run_of_iterN (n := n) (by rw [key n σ h0, hn])
  · have hex' : ¬ ∃ r n, TLoop.iterN body' c' n (f σ) = .inr r := by
      rintro ⟨r, n, hn⟩
      rw [key n σ h0] at hn
      cases hi : TLoop.iterN body c n σ with
      | inl τ' => rw [hi] at hn; cases hn
      | inr r' => exact hex ⟨r', n, hi⟩
    simp only [TLoop.run, hex, hex', dite_false]
    rfl

section Progs

variable {σ₀ : State C ps} {R : List (Sym C ps)} {st' : Storage C}

theorem enterT_swap {qs rs Γ Γ' : Ctx} (ret : CallRet Γ rs Γ') (hm : ret.noMem = true)
    (τ : State C qs) : ret.enterT (τ.withStorage st') = swap st' (ret.enterT τ) := by
  cases ret with
  | none => rfl
  | val => rfl
  | mem => cases hm
  | storage => rfl
  | rets bs => exact go bs hm
where
  go : {ρ : Ctx} → (bs : RetBinders ρ) → bs.noMem = true →
      bs.enterT (τ.withStorage st') = swap st' (bs.enterT τ)
    | _, .nil, _ => rfl
    | _, .snoc (ρ := ρ) bs p x, h => by
      show (⟨(bs.enterT (τ.withStorage st')).st.push (t := .val p) (PrimTy.dflt p),
        (bs.enterT (τ.withStorage st')).ext⟩ : Out C τ.H (.val p :: (ρ ++ qs))) = _
      exact congrArg (fun o : Out C τ.H (ρ ++ qs) =>
        (⟨o.st.push (t := .val p) (PrimTy.dflt p), o.ext⟩ : Out C τ.H (.val p :: (ρ ++ qs))))
        (go bs h)
    | _, .snocMem .., h => by cases h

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

/-- `x += e;` followed. -/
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
    (fun a hP a' h => ?_) (fun a hP => ?_)
    ⟨.same rfl rfl rfl rfl, Agree.le Γ hc.1 ha⟩
  · unfold TLoop.step at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · split at h
      · cases h
      · rename_i hr'
        cases h
        obtain ⟨o', hq, rfl⟩ := tmap_ok_inv hr'
        obtain ⟨hk, hag⟩ := Prog.flow_sound body hb (hP.1.sync hs) hP.2 hq
        exact ⟨hP.1.trans (hk.envR _), Agree.le Γ hle (hag.drop body.ext)⟩
  · have hra := hr.keep hP.1.storage
    have hsa := hP.1.sync hs
    unfold TLoop.step
    dsimp only
    rw [show c.evalT (swap st' a).st = c.evalT a.st from readsV_sound hsa hP.2 hra c hc.2,
      show body.runR (swap st' a).st = _ from ih hb hsa hP.2 hra]
    rw [show body.runR a.st = Prog.run a.st body from rfl]
    cases c.evalT a.st with
    | error => rfl
    | ok v =>
      cases v with
      | false => rfl
      | true => cases Prog.run a.st body <;> rfl

mutual

/-- **A statement checked against `reads R`** runs the same from a storage
that agrees on `R`. -/
theorem Stmt.reads_run : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → {α : AbsEnv C ps Γ} →
    {β : AbsEnv C ps Γ'} → Stmt.flow [] (some R) s α = some β → {σ : State C Γ} → Sync σ₀ σ →
    Agree σ₀ Γ α σ.env → AgreeOn (shapesOf σ₀ R) σ.storage st' →
    s.run (σ.withStorage st') = (s.run σ).map (swap st')
  | _, _, .assignLocal i r, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨hc, _⟩ := check_some hf
    change TRun.assignLocal i r (σ.withStorage st') = (TRun.assignLocal i r σ).map _
    simp only [TRun.assignLocal, readsV_sound hs ha hr r hc]
    cases r.evalT σ <;> rfl
  | _, _, .declLocal p _ init, α, β, hf, σ, hs, ha, hr => by
    change TRun.declLocal p init (σ.withStorage st') = (TRun.declLocal p init σ).map _
    cases init with
    | none => rfl
    | some e =>
      obtain ⟨hc, _⟩ := check_some hf
      simp only [TRun.declLocal, readsV_sound hs ha hr e hc]
      cases e.evalT σ <;> rfl
  | _, _, .rebind i r, α, β, hf, σ, hs, ha, hr => by
    change TRun.rebind i r (σ.withStorage st') = (TRun.rebind i r σ).map _
    obtain ⟨y, hy, _⟩ := Option.map_eq_some_iff.1
      (show (flowRhs [] (some R) α r).map _ = some β from hf)
    cases r with
    | path p =>
      obtain ⟨hc, _⟩ := check_some hy
      simp only [TRun.rebind, ARhs.evalT, readsP_sound hs ha hr p hc]
      cases p.resolveT σ <;> rfl
    | push b _ => obtain ⟨hc, _⟩ := check_some hy; exact (no_write hc).elim
  | _, _, .declStorage T _ init, α, β, hf, σ, hs, ha, hr =>
    declStorage_swap hs ha hr T _ init hf
  | _, _, .opAssign op _ _ l r, α, β, hf, σ, hs, ha, hr =>
    opAssign_swap hs ha hr op l r hf
  | _, _, .incDec op _ l, α, β, hf, σ, hs, ha, hr => by
    change TRun.incDec op l (σ.withStorage st') = (TRun.incDec op l σ).map _
    simp only [TRun.incDec, bump_swap op l hf]
    cases l.bumpT σ op <;> rfl
  | _, _, .assignIncDec i op _ l _, α, β, hf, σ, hs, ha, hr => by
    change TRun.assignIncDec i op l (σ.withStorage st') = (TRun.assignIncDec i op l σ).map _
    obtain ⟨γ, hg, _⟩ := Option.map_eq_some_iff.1 (show (flowO [] α l).map _ = some β from hf)
    simp only [TRun.assignIncDec, bump_swap op l hg]
    cases l.bumpT σ op <;> rfl
  | _, _, .ite c thn els, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨hc, hf⟩ := check_some hf
    obtain ⟨β₁, h₁, hf⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨β₂, h₂, _⟩ := Option.map_eq_some_iff.1 hf
    change TRun.ite c thn.ext thn.runR els.ext els.runR (σ.withStorage st') =
      (TRun.ite c thn.ext thn.runR els.ext els.runR σ).map _
    simp only [TRun.ite, readsV_sound hs ha hr c hc]
    cases c.evalT σ with
    | error => rfl
    | ok v =>
      simp only [ok_bind]
      split
      · rw [show thn.runR (σ.withStorage st') = _ from Prog.reads_run thn h₁ hs ha hr]
        show _ = Except.map _ (Except.map _ (Prog.run σ thn))
        cases Prog.run σ thn <;> rfl
      · rw [show els.runR (σ.withStorage st') = _ from Prog.reads_run els h₂ hs ha hr]
        show _ = Except.map _ (Except.map _ (Prog.run σ els))
        cases Prog.run σ els <;> rfl
  | _, _, .require c, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨hc, _⟩ := check_some hf
    change TRun.require c (σ.withStorage st') = (TRun.require c σ).map _
    simp only [TRun.require, readsV_sound hs ha hr c hc]
    cases c.evalT σ with
    | error => rfl
    | ok v => simp only [ok_bind]; split <;> rfl
  | _, _, .assert c, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨hc, _⟩ := check_some hf
    change TRun.assert c (σ.withStorage st') = (TRun.assert c σ).map _
    simp only [TRun.assert, readsV_sound hs ha hr c hc]
    cases c.evalT σ with
    | error => rfl
    | ok v => simp only [ok_bind]; split <;> rfl
  | _, _, .revert, _, _, _, _, _, _, _ | _, _, .assumeFalse, _, _, _, _, _, _, _ => rfl
  | _, _, .call _ args ret body, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨hc, hf⟩ := check_some hf
    rw [Bool.and_eq_true] at hc
    obtain ⟨β', hb, _⟩ := Option.map_eq_some_iff.1 hf
    exact call_swap hs ha hr args ret body hc.1 hc.2 (Prog.reads_run body hb)
  | _, _, .callRec _ _ args ret body, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨hc, hf⟩ := check_some hf
    rw [Bool.and_eq_true] at hc
    obtain ⟨β', hb, _⟩ := Option.map_eq_some_iff.1 hf
    exact call_swap hs ha hr args ret (body ()) hc.1 hc.2 (Prog.reads_run (body ()) hb)
  | Γ, _, .loop _ c body, α, β, hf, σ, hs, ha, hr =>
    loop_swap hs ha hr _ c body (Prog.reads_run body) hf
  | _, _, .block body, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨β', hb, _⟩ := Option.map_eq_some_iff.1 hf
    change (body.runR (σ.withStorage st')).map _ = ((Prog.run σ body).map _).map _
    rw [show body.runR (σ.withStorage st') = _ from Prog.reads_run body hb hs ha hr]
    cases Prog.run σ body <;> rfl
  | _, _, .assign l r, _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .delete l, _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .assignLocalPush i b, _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .push b _ _, _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .pop b, _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .pushOpAssign .., _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .pushIncDec .., _, _, hf, _, _, _, _ => by
    obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
  | _, _, .revertData _, _, _, hf, _, _, _, _ => by cases hf
  | _, _, .transfer .., _, _, hf, _, _, _, _ | _, _, .send .., _, _, hf, _, _, _, _
  | _, _, .declMem .., _, _, hf, _, _, _, _ | _, _, .rebindMem .., _, _, hf, _, _, _, _
  | _, _, .assignFromMem .., _, _, hf, _, _, _, _
  | _, _, .assignMem .., _, _, hf, _, _, _, _
  | _, _, .deleteMem .., _, _, hf, _, _, _, _ | _, _, .assignNew .., _, _, hf, _, _, _, _
  | _, _, .tryCall .., _, _, hf, _, _, _, _ | _, _, .callReceiver .., _, _, hf, _, _, _, _
  | _, _, .callReceiverPush .., _, _, hf, _, _, _, _
  | _, _, .catchData .., _, _, hf, _, _, _, _ => by cases hf
where
  bump_swap {Γ : Ctx} {α β : AbsEnv C ps Γ} {σ : State C Γ} (op : IncDec) {p : PrimTy}
      (l : OpLoc C Γ p) (hf : flowO [] α l = some β) :
      l.bumpT (σ.withStorage st') op = (l.bumpT σ op).map fun x => (swap st' x.1, x.2) := by
    cases l with
    | «local» i =>
      simp only [OpLoc.bumpT]
      show (TRes.ofOpt (Solidity.bumpT op _ (PrimTy.key (TEnv.get i σ.env))) >>= _) = _
      cases Solidity.bumpT op _ (PrimTy.key (TEnv.get i σ.env)) <;> rfl
    | root | field | index =>
      unfold flowO at hf
      obtain ⟨hc, _⟩ := check_some hf; exact (no_write hc).elim
    | mfield | mindex => cases hf

theorem Prog.reads_run : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → {α : AbsEnv C ps Γ} →
    {β : AbsEnv C ps Γ'} → Prog.flow [] (some R) P α = some β → {σ : State C Γ} → Sync σ₀ σ →
    Agree σ₀ Γ α σ.env → AgreeOn (shapesOf σ₀ R) σ.storage st' →
    Prog.run (σ.withStorage st') P = (Prog.run σ P).map (swap st')
  | _, _, .nil, _, _, _, _, _, _, _ => rfl
  | _, _, .cons s P, α, β, hf, σ, hs, ha, hr => by
    obtain ⟨γ, hg, hf⟩ := Option.bind_eq_some_iff.1 hf
    change TRun.seq s.runR P.runR (σ.withStorage st') = (TRun.seq s.runR P.runR σ).map _
    unfold TRun.seq
    rw [show s.runR (σ.withStorage st') = _ from Stmt.reads_run s hg hs ha hr]
    change _ = Except.map _ (match Stmt.run σ s with
      | .ok o => (P.runR o.st).map _
      | .error e => .error e)
    cases h₁ : Stmt.run σ s with
    | error => rfl
    | ok o =>
      obtain ⟨hk, hag⟩ := Stmt.flow_sound s hg hs ha h₁
      show (P.runR (o.st.withStorage st')).map _ = ((Prog.run o.st P).map _).map _
      rw [show P.runR (o.st.withStorage st') = _ from
        Prog.reads_run P hf (hk.sync hs) hag (hr.keep hk.storage)]
      cases Prog.run o.st P <;> rfl

end

end Progs

/-- **A callee checked against `reads R` depends on `R` only**: entered from a
storage that agrees on `R` it starts the same but for the storage, and then it
runs the same, halting the same way or leaving the same locals, its return
values among them.  `function getOwner() reads owner;` returns the same
whatever `balances` holds. -/
theorem reads_sound {R : LocSet C ps} {rs Γf Γ Γ' : Ctx} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} (hc : reads R body = true) (hm : ret.noMem = true)
    (σ : State C ps) {st' : Storage C} (h : AgreeOn (R.shapes σ) σ.storage st') :
    ret.enterT (σ.withStorage st') = swap st' (ret.enterT σ) ∧
      Prog.run ((ret.enterT σ).st.withStorage st') body =
        (Prog.run (ret.enterT σ).st body).map (swap st') := by
  obtain ⟨β, hf⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨hk, hag⟩ := enterT_sound (σ₀ := σ) ret hm σ []
  exact ⟨enterT_swap ret hm σ,
    Prog.reads_run body hf (hk.sync ⟨rfl, rfl⟩) (hag (Agree.self σ)) (h.keep hk.storage)⟩

/-- **A call framed by `S` keeps what a function disjoint from it returns**:
`getOwner()` after `deposit(v);`, framed by `balances[*]`. -/
theorem reads_framed {R : LocSet C ps} {rs Γf Γ Γ' : Ctx} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} (hc : reads R body = true) (hm : ret.noMem = true)
    (σ : State C ps) {S : List Shape} {st' : Storage C} (hd : DisjointShapes S (R.shapes σ))
    (h : FramedBy S σ.storage st') :
    ret.enterT (σ.withStorage st') = swap st' (ret.enterT σ) ∧
      Prog.run ((ret.enterT σ).st.withStorage st') body =
        (Prog.run (ret.enterT σ).st body).map (swap st') :=
  reads_sound hc hm σ (.ofFrame hd h)

end Solidity.CallFrames
