import Solidity.Semantics.CallbackUnwk
import Solidity.Syntax.Elab.Context

/-!
# A block placed past snapshots runs as it does without them

`SProg.chain` places the same elaborated statements in any context whose locals
extend theirs. An obligation places its call past the snapshots its update
declares (`old`, `oldNet`); `MachineSpec.entry` places it in the parameters'
context. `Past.chain_run`: the two runs agree, and the snapshots keep their values.
-/

namespace Solidity.MachineSpec

variable {C : Contract}

/-- The type of a snapshot local. Only an update declares one, never a statement. -/
def IsSnap (t : LTy) : Prop := t = .old ∨ t = .oldNet

/-- `Δ`, named `ns'`, is `Γ`, named `ns`, with snapshots among its locals, and
`Γ` itself holds none. -/
inductive Past : (ns : List Var) → (Γ : Ctx) → (ns' : List Var) → (Δ : Ctx) → Thin Γ Δ → Prop
  | nil : Past [] [] [] [] .refl
  | snap {ns ns' Γ Δ h} (x : Var) {t : LTy} (ht : IsSnap t) (p : Past ns Γ ns' Δ h) :
      Past ns Γ (x :: ns') (t :: Δ) h.drop
  | keep {ns ns' Γ Δ h} (x : Var) {t : LTy} (ht : ¬ IsSnap t) (p : Past ns Γ ns' Δ h) :
      Past (x :: ns) (t :: Γ) (x :: ns') (t :: Δ) h.keep

namespace Past

variable {ns ns' : List Var} {Γ Δ : Ctx} {h : Thin Γ Δ}

/-- A context without snapshots is past itself. -/
theorem self : (Γ : NCtx) → (∀ {t}, IsSnap t → Idx Γ.ctx t → False) → ∃ h, Past Γ.names Γ.ctx Γ.names Γ.ctx h
  | [], _ => ⟨_, .nil⟩
  | x :: Γ, hs =>
    let ⟨_, p⟩ := self Γ fun ht i => hs ht i.there
    ⟨_, .keep x.1 (fun ht => hs ht .here) p⟩

theorem no_snap (p : Past ns Γ ns' Δ h) {t : LTy} (i : Idx Γ t) : ¬ IsSnap t := by
  induction p with
  | nil => cases i
  | snap _ _ _ ih => exact ih i
  | keep _ ht _ ih => cases i with
    | here => exact ht
    | there i => exact ih i

/-- More locals declared on both sides. -/
theorem keepAll (p : Past ns Γ ns' Δ h) : {xs : List Var} → {ts : Ctx} → xs.length = ts.length →
    (∀ t ∈ ts, ¬ IsSnap t) → Past (xs ++ ns) (ts ++ Γ) (xs ++ ns') (ts ++ Δ) (h.keepAll ts)
  | [], [], _, _ => p
  | x :: _, _ :: _, hl, hs =>
    .keep x (hs _ List.mem_cons_self)
      (p.keepAll (Nat.succ.inj hl) fun t ht => hs t (List.mem_cons_of_mem _ ht))

/-- What a snapshot holds is among the locals the thinning drops. -/
theorem mem_off {H : HTy} (p : Past ns Γ ns' Δ h) {t : LTy} (ht : IsSnap t) (i : Idx Δ t)
    (d : TEnv C H Δ) : ⟨t, TEnv.get i d⟩ ∈ TEnv.off h d := by
  induction p with
  | nil => cases i
  | snap _ _ _ ih => cases i with
    | here => exact List.mem_cons_self
    | there i => exact List.mem_cons_of_mem _ (ih i d.2)
  | keep _ hn _ ih => cases i with
    | here => exact absurd ht hn
    | there i => exact ih i d.2

/-- The context itself is placed by `h`. -/
theorem into (p : Past ns Γ ns' Δ h) : ∀ Q : NCtx, Q.names = ns → (e : Q.ctx = Γ) →
    NCtx.thinInto Q ns' Δ = some (e ▸ h) := by
  induction p with
  | nil => intro Q _ e; cases Q with
    | nil => rfl
    | cons => cases e
  | @snap ns ns' Γ Δ h x t ht p ih =>
    intro Q hn e
    subst e
    cases Q with
    | nil => simp only [NCtx.thinInto, List.tail_cons, ih [] hn rfl, Option.map_some]
    | cons q Q =>
      have hq : ¬ q.2 = t := fun e => p.no_snap (.here (t := q.2) (Γ := NCtx.ctx Q)) (e ▸ ht)
      obtain ⟨y, u⟩ := q
      simp only [NCtx.thinInto, dif_neg hq, dite_eq_ite, ite_self, ih _ hn rfl, Option.map_some]
  | keep x _ p ih =>
    intro Q hn e
    cases Q with
    | nil => cases e
    | cons q Q =>
      obtain ⟨y, u⟩ := q
      cases e
      cases hn
      simp only [NCtx.thinInto, dite_true, ih Q rfl rfl, Option.map_some]

/-- What is placed without the snapshots is placed past them. -/
theorem trans (p : Past ns Γ ns' Δ h) : ∀ {Q : NCtx} {th : Thin Q.ctx Γ},
    NCtx.thinInto Q ns Γ = some th → NCtx.thinInto Q ns' Δ = some (th.trans h) := by
  induction p with
  | nil => intro Q th e; cases Q with
    | nil => cases e; rfl
    | cons => cases e
  | @snap ns ns' Γ Δ h x t ht p ih =>
    intro Q th e
    cases Q with
    | nil => simp only [NCtx.thinInto, List.tail_cons, ih e, Option.map_some, Thin.trans]
    | cons q Q =>
      have hq : ¬ q.2 = t := fun e =>
        p.no_snap ((Idx.here (t := q.2) (Γ := NCtx.ctx Q)).wk th) (e ▸ ht)
      obtain ⟨y, u⟩ := q
      simp only [NCtx.thinInto, dif_neg hq, dite_eq_ite, ite_self, ih e, Option.map_some, Thin.trans]
  | keep x _ p ih =>
    intro Q th e
    cases Q with
    | nil =>
      simp only [NCtx.thinInto, List.tail_cons, Option.map_eq_some_iff] at e ⊢
      obtain ⟨th, e, rfl⟩ := e
      exact ⟨_, ih e, rfl⟩
    | cons q Q =>
      obtain ⟨y, u⟩ := q
      simp only [NCtx.thinInto] at e ⊢
      split at e
      · rename_i hx
        split at e
        · rename_i ht
          subst ht
          obtain ⟨th, e', rfl⟩ := Option.map_eq_some_iff.1 e
          simp only [dif_pos hx, dite_true, ih e', Option.map_some, Thin.trans]
        · rename_i ht
          obtain ⟨th, e', rfl⟩ := Option.map_eq_some_iff.1 e
          simp only [dif_pos hx, dif_neg ht, ih e', Option.map_some, Thin.trans]
      · rename_i hx
        obtain ⟨th, e', rfl⟩ := Option.map_eq_some_iff.1 e
        simp only [dif_neg hx, ih e', Option.map_some, Thin.trans]

end Past

/-! ## Locals through two thinnings -/

section Env

variable {H : HTy}

private theorem put_trans : {Γ Δ Ε : Ctx} → (a : Thin Γ Δ) → (b : Thin Δ Ε) → (e : TEnv C H Γ) →
    (d : TEnv C H Ε) → TEnv.put (a.trans b) e d = TEnv.put b (TEnv.put a e (TEnv.thin b d)) d
  | _, _, _, _, .refl, _, _ => by rw [Thin.trans]; rfl
  | _, _, _, a, .drop b, e, d => by rw [Thin.trans]; exact congrArg (Prod.mk _) (put_trans a b e d.2)
  | _, _, _, .refl, .keep _, _, _ => rfl
  | _, _, _, .keep a, .keep b, e, d => congrArg (Prod.mk _) (put_trans a b e.2 d.2)
  | _, _, _, .drop a, .keep b, e, d => congrArg (Prod.mk _) (put_trans a b e d.2)

private theorem off_trans : {Γ Δ Ε : Ctx} → (a : Thin Γ Δ) → (b : Thin Δ Ε) →
    {d d' : TEnv C H Ε} → TEnv.off (a.trans b) d = TEnv.off (a.trans b) d' →
      TEnv.off b d = TEnv.off b d' ∧ TEnv.off a (TEnv.thin b d) = TEnv.off a (TEnv.thin b d')
  | _, _, _, _, .refl, _, _, e => ⟨rfl, by rw [Thin.trans] at e; exact e⟩
  | _, _, _, a, .drop b, _, _, e => by
    rw [Thin.trans] at e
    have e := List.cons.inj e
    exact ⟨List.cons_eq_cons.2 ⟨e.1, (off_trans a b e.2).1⟩, (off_trans a b e.2).2⟩
  | _, _, _, .refl, .keep _, _, _, e => ⟨e, rfl⟩
  | _, _, _, .keep a, .keep b, _, _, e => off_trans a b e
  | _, _, _, .drop a, .keep b, _, _, e =>
    have e := List.cons.inj e
    ⟨(off_trans a b e.2).1, List.cons_eq_cons.2 ⟨e.1, (off_trans a b e.2).2⟩⟩

end Env

private theorem keepAll_trans {Γ Δ Ε : Ctx} (a : Thin Γ Δ) (b : Thin Δ Ε) : (ts : Ctx) →
    (a.keepAll ts).trans (b.keepAll ts) = (a.trans b).keepAll ts
  | [] => rfl
  | _ :: ts => congrArg Thin.keep (keepAll_trans a b ts)

/-! ## One statement -/

/-- What a successful bind ran. -/
theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem rets_names : {rs : Ctx} → (bs : RetBinders rs) →
    bs.names.length = rs.length ∧ ∀ t ∈ rs, ¬ IsSnap t
  | _, .nil => ⟨rfl, nofun⟩
  | _, .snoc bs _ _ | _, .snocMem bs _ _ _ _ =>
    ⟨congrArg Nat.succ (rets_names bs).1, List.forall_mem_cons.2 ⟨nofun, (rets_names bs).2⟩⟩

/-- A statement declares the same locals `ts`, no snapshot, wherever it is weakened to. -/
private theorem pushes {Γ Γ' : Ctx} (s : Stmt C Γ Γ') : ∃ (xs : List Var) (ts : Ctx),
    xs.length = ts.length ∧ (∀ t ∈ ts, ¬ IsSnap t) ∧ ∃ e : ts ++ Γ = Γ',
      (∀ ns, s.outNames ns = xs ++ ns) ∧ ∀ {Δ : Ctx} (h : Thin Γ Δ),
        ∃ s', s.wk h = ⟨ts ++ Δ, e ▸ h.keepAll ts, s'⟩ ∧ ∀ ns, s'.outNames ns = xs ++ ns := by
  have one {t : LTy} (ht : ¬ IsSnap t) : ∀ u ∈ [t], ¬ IsSnap u :=
    List.forall_mem_cons.2 ⟨ht, nofun⟩
  cases s with
  | declLocal p x =>
    exact ⟨[x], [.val p], rfl, one nofun, rfl, fun _ => rfl, fun _ => ⟨_, rfl, fun _ => rfl⟩⟩
  | declStorage R x =>
    exact ⟨[x], [.alias R], rfl, one nofun, rfl, fun _ => rfl, fun _ => ⟨_, rfl, fun _ => rfl⟩⟩
  | declMem R x =>
    exact ⟨[x], [.mem R], rfl, one nofun, rfl, fun _ => rfl, fun _ => ⟨_, rfl, fun _ => rfl⟩⟩
  | call _ _ ret | callRec _ _ _ ret =>
    cases ret with
    | none | val => exact ⟨[], [], rfl, nofun, rfl, fun _ => rfl, fun _ => ⟨_, rfl, fun _ => rfl⟩⟩
    | rets bs => exact ⟨_, _, (rets_names bs).1, (rets_names bs).2, rfl, fun _ => rfl,
        fun _ => ⟨_, rfl, fun _ => rfl⟩⟩
    | mem R r =>
      exact ⟨[r], [.mem R], rfl, one nofun, rfl, fun _ => rfl, fun _ => ⟨_, rfl, fun _ => rfl⟩⟩
    | storage R r =>
      exact ⟨[r], [.alias R], rfl, one nofun, rfl, fun _ => rfl, fun _ => ⟨_, rfl, fun _ => rfl⟩⟩
  | _ => exact ⟨[], [], rfl, nofun, rfl, fun _ => rfl, fun _ => ⟨_, rfl, fun _ => rfl⟩⟩

variable [FreshNames] {ns ns' : List Var} {Γ Δ : Ctx} {h : Thin Γ Δ}

/-- One statement, placed on both sides. -/
theorem Past.place_run (p : Past ns Γ ns' Δ h) {t : LTy} (ht : IsSnap t) (i : Idx Δ t)
    {q : SStmt C} {Γ₁ : Ctx} {s : Stmt C Γ Γ₁} (hq : q.place ns Γ = .ok ⟨Γ₁, s⟩) :
    ∃ Δ₁ s' h₁, q.place ns' Δ = .ok ⟨Δ₁, s'⟩ ∧ Past (s.outNames ns) Γ₁ (s'.outNames ns') Δ₁ h₁ ∧
      (∀ (τ : State C Γ) (d : TEnv C τ.H Δ),
        TWkRel h₁ (TEnv.off h d) (s.run τ) (s'.run (τ.lift h d))) ∧ Nonempty (Idx Δ₁ t) := by
  obtain ⟨Q, Γ', s₀⟩ := q
  obtain ⟨xs, ts, hl, hs, rfl, hn, hw⟩ := pushes s₀
  unfold SStmt.place at hq ⊢
  dsimp only at hq ⊢
  split at hq
  · rename_i e
    obtain ⟨rfl, e₂⟩ := e
    cases hq
    obtain ⟨s', hs', hn'⟩ := hw h
    have hne : ¬ (NCtx.ctx Q = Δ ∧ Q.names = ns') := fun e => p.no_snap (e.1 ▸ i) ht
    rw [dif_neg hne, p.into Q e₂ rfl]
    refine ⟨_, _, h.keepAll ts, by dsimp only; rw [hs']; rfl, ?_,
      fun τ d => ?_, ⟨i.ext (.append Δ ts)⟩⟩
    · rw [hn, hn']; exact p.keepAll hl hs
    · have r := Stmt.run_wk s₀ h τ d
      rw [hs'] at r
      exact r
  · split at hq
    · rename_i th e
      obtain ⟨s₁, hs₁, hn₁⟩ := hw th
      obtain ⟨s₂, hs₂, hn₂⟩ := hw (th.trans h)
      rw [hs₁] at hq
      cases hq
      have hne : ¬ (NCtx.ctx Q = Δ ∧ Q.names = ns') :=
        fun e => p.no_snap ((e.1 ▸ i : Idx (NCtx.ctx Q) t).wk th) ht
      rw [dif_neg hne, p.trans e]
      refine ⟨_, _, h.keepAll ts, by dsimp only; rw [hs₂]; rfl, ?_,
        fun τ d => ?_, ⟨i.ext (.append Δ ts)⟩⟩
      · rw [hn₁, hn₂]; exact p.keepAll hl hs
      · have r₁ := Stmt.run_wk s₀ th (τ.thin th) τ.env
        have r₂ := Stmt.run_wk s₀ (th.trans h) (τ.thin th) (TEnv.put h τ.env d)
        rw [hs₁] at r₁
        rw [hs₂] at r₂
        change TWkRel (th.keepAll ts) _ _
          (s₁.run (τ.withEnv (TEnv.put th (TEnv.thin th τ.env) τ.env))) at r₁
        change TWkRel ((th.trans h).keepAll ts) _ _ (s₂.run (τ.withEnv
          (TEnv.put (th.trans h) (TEnv.thin th τ.env) (TEnv.put h τ.env d)))) at r₂
        rw [TEnv.put_thin] at r₁
        rw [put_trans, TEnv.thin_put, TEnv.put_thin,
          TEnv.put_congr h τ.env (TEnv.off_put h τ.env d)] at r₂
        change TWkRel (h.keepAll ts) _ (s₁.run (τ.withEnv τ.env)) (s₂.run (τ.withEnv _))
        revert r₁ r₂
        dsimp only
        generalize s₀.run (τ.thin th) = r₀
        generalize s₁.run (τ.withEnv τ.env) = a
        generalize s₂.run (τ.withEnv _) = b
        intro r₁ r₂
        cases r₀ with
        | error => cases a <;> cases b <;> first | cases r₁; done | cases r₂; done | exact r₁.symm.trans r₂
        | ok o =>
          cases a with
          | error => cases r₁
          | ok a => cases b with
            | error => cases r₂
            | ok b =>
              obtain ⟨d₁, e₁, rfl⟩ := r₁
              obtain ⟨d₂, e₂, rfl⟩ := r₂
              have e₃ : TEnv.off ((th.keepAll ts).trans (h.keepAll ts)) d₂ =
                  TEnv.off ((th.keepAll ts).trans (h.keepAll ts))
                    (TEnv.append ts (TEnv.take ts o.st.env) (TEnv.wk o.ext Δ (TEnv.put h τ.env d))) := by
                rw [keepAll_trans, TEnv.off_keepAll, TEnv.off_wk]
                exact e₂
              obtain ⟨e₄, e₅⟩ := off_trans _ _ e₃
              rw [CallbackUnwk.thin_keepAll, TEnv.off_keepAll, TEnv.thin_wk, TEnv.off_wk] at e₅
              rw [TEnv.off_keepAll, TEnv.off_wk] at e₄
              refine ⟨d₂, e₄.trans (congrArg _ (TEnv.off_put h τ.env d)), ?_⟩
              rw [TEnv.thin_put, ← e₁] at e₅
              simp only [State.lift, State.withEnv, ← keepAll_trans, put_trans,
                TEnv.put_congr _ _ e₅]
    · cases hq

private theorem Past.chain_snap : ∀ (qs : SProg C) {ns ns' : List Var} {Γ Δ : Ctx} {h : Thin Γ Δ},
    Past ns Γ ns' Δ h → ∀ {t : LTy}, IsSnap t → Idx Δ t → ∀ {Γ₁ : Ctx} {P : Prog C Γ Γ₁},
    SProg.chain ns Γ qs = .ok ⟨Γ₁, P⟩ → ∃ Δ₁ P' h₁, SProg.chain ns' Δ qs = .ok ⟨Δ₁, P'⟩ ∧
      Past (P.outNames ns) Γ₁ (P'.outNames ns') Δ₁ h₁ ∧
      ∀ (τ : State C Γ) (d : TEnv C τ.H Δ),
        TWkRel h₁ (TEnv.off h d) (P.run τ) (P'.run (τ.lift h d))
  | [], _, _, _, _, h, p, _, _, _, _, _, e => by
    cases e
    exact ⟨_, _, h, rfl, p, fun τ d => ⟨d, (offWk_self _ _).symm, rfl⟩⟩
  | q :: qs, ns, ns', Γ, Δ, h, p, t, ht, i, Γ₁, P, e => by
    unfold SProg.chain at e
    obtain ⟨⟨Γ₂, s⟩, hs, e⟩ := bind_ok e
    obtain ⟨⟨Γ₃, P₁⟩, hP, e⟩ := bind_ok e
    cases e
    obtain ⟨Δ₂, s', h₂, hs', p₂, r, ⟨j⟩⟩ := p.place_run ht i hs
    obtain ⟨Δ₃, P', h₃, hP', p₃, r'⟩ := Past.chain_snap qs p₂ ht j hP
    refine ⟨Δ₃, .cons s' P', h₃, ?_, p₃, fun τ d => TWkRel.seq (r τ d) r'⟩
    unfold SProg.chain
    rw [hs']
    show (SProg.chain _ _ qs >>= _) = _
    rw [hP']
    rfl

private theorem Past.self_run : ∀ (qs : SProg C) {ns : List Var} {Γ Γ₁ : Ctx} {P : Prog C Γ Γ₁}
    {h : Thin Γ Γ}, Past ns Γ ns Γ h → SProg.chain ns Γ qs = .ok ⟨Γ₁, P⟩ →
    ∃ h₁, Past (P.outNames ns) Γ₁ (P.outNames ns) Γ₁ h₁
  | [], _, _, _, _, _, p, e => by cases e; exact ⟨_, p⟩
  | q :: qs, _, _, _, _, _, p, e => by
    unfold SProg.chain at e
    obtain ⟨⟨_, s⟩, -, e⟩ := bind_ok e
    obtain ⟨⟨_, P⟩, hP, e⟩ := bind_ok e
    cases e
    obtain ⟨xs, ts, hl, ht, rfl, hn, -⟩ := pushes s
    have k := p.keepAll hl ht
    rw [← hn] at k
    have r := Past.self_run qs k hP
    exact r

omit [FreshNames] in
/-- Without a snapshot the two contexts are one, and the thinning keeps every value. -/
theorem Past.same (p : Past ns Γ ns' Δ h) (hs : ∀ {t}, IsSnap t → Idx Δ t → False) :
    ns = ns' ∧ ∃ e : Γ = Δ, ∀ {H} (a : TEnv C H Γ) d, TEnv.put h a d = e ▸ a ∧ TEnv.off h d = [] := by
  induction p with
  | nil => exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | snap _ ht => exact (hs ht .here).elim
  | keep x _ _ ih =>
    obtain ⟨rfl, rfl, k⟩ := ih fun ht i => hs ht i.there
    exact ⟨rfl, rfl, fun a d => ⟨congrArg (Prod.mk a.1) (k a.2 d.2).1, (k a.2 d.2).2⟩⟩

/-- **The block, placed past the snapshots**: it is placed there too, the
context it leaves is past them, and its run is the run without them. -/
theorem Past.chain_run (p : Past ns Γ ns' Δ h) {qs : SProg C} {Γ₁ : Ctx} {P : Prog C Γ Γ₁}
    (e : SProg.chain ns Γ qs = .ok ⟨Γ₁, P⟩) : ∃ Δ₁ P' h₁, SProg.chain ns' Δ qs = .ok ⟨Δ₁, P'⟩ ∧
      Past (P.outNames ns) Γ₁ (P'.outNames ns') Δ₁ h₁ ∧
      ∀ (τ : State C Γ) (d : TEnv C τ.H Δ),
        TWkRel h₁ (TEnv.off h d) (P.run τ) (P'.run (τ.lift h d)) := by
  by_cases hs : ∃ t, IsSnap t ∧ Nonempty (Idx Δ t)
  · obtain ⟨t, ht, ⟨i⟩⟩ := hs
    exact p.chain_snap qs ht i e
  have hs : ∀ {t}, IsSnap t → Idx Δ t → False := fun ht i => hs ⟨_, ht, ⟨i⟩⟩
  obtain ⟨rfl, rfl, k⟩ := p.same (C := C) hs
  obtain ⟨h₁, p₁⟩ := Past.self_run qs p e
  obtain ⟨-, _, k₁⟩ := p₁.same (C := C) fun ht i => p₁.no_snap i ht
  refine ⟨_, P, h₁, e, p₁, fun τ d => ?_⟩
  change TWkRel h₁ _ _ (P.run (τ.withEnv (TEnv.put h τ.env d)))
  rw [(k τ.env d).1, (k τ.env d).2]
  change TWkRel h₁ [] (P.run τ) (P.run τ)
  cases P.run τ with
  | error => rfl
  | ok o =>
    refine ⟨o.st.env, (k₁ o.st.env o.st.env).2, ?_⟩
    show o = (⟨o.st.withEnv (TEnv.put h₁ o.st.env o.st.env), o.ext⟩ : Out ..)
    rw [(k₁ o.st.env o.st.env).1]
    rfl

/-- info: 'Solidity.MachineSpec.Past.chain_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Past.chain_run

end Solidity.MachineSpec
