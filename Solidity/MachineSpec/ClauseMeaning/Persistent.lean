import Solidity.MachineSpec.ClauseMeaning.Terms

/-!
# A persistent clause between transactions

A clause that reads no transient variable and no transaction field
(`Persistent`) has one truth value whatever transaction is observed at the
contract's address, after the timestamp moves and after the transient cells are
cleared, both for `Sat` and for the compiled clause in a state. In the state a call is entered with it holds
where the world with the payment booked satisfies it (`persistent_enter`); that
is the world before the call if nothing is paid or the clause reads neither
`net(a)` nor `this.balance` (`persistent_enter_same`).
-/

namespace Solidity.MachineSpec

open Lifetime Semantics

variable {C : Contract} {F : Prop} {N : List String}

namespace Clause

/-- The formula compiles and holds alike wherever the names `N` read the same. -/
private def GoodF (F : Prop) (N : List String) (φ : NRead C) : Prop :=
  ∀ ⦃Γ Δ a⦄, Scope N Γ Δ → φ Γ = .ok a →
    ∃ b, φ Δ = .ok b ∧ ∀ σ τ, Agree F N σ τ → (holds σ a ↔ holds τ b)

private theorem GoodF.not {φ : NRead C} (g : GoodF F N φ) : GoodF F N φ.not := by
  intro Γ Δ a hs h
  simp only [NRead.not, bind_eq_ok] at h ⊢
  obtain ⟨a, ha, e⟩ := h
  cases e
  obtain ⟨b, hb, r⟩ := g hs ha
  exact ⟨_, ⟨b, hb, rfl⟩, fun σ τ s => not_congr (r σ τ s)⟩

private theorem GoodF.and_imp {φ ψ : NRead C} (g : GoodF F N φ) (g' : GoodF F N ψ) :
    GoodF F N (φ.and ψ) ∧ GoodF F N (φ.imp ψ) := by
  constructor <;> intro Γ Δ a hs h <;> simp only [NRead.and, NRead.imp, bind_eq_ok] at h ⊢ <;>
    obtain ⟨a, ha, a', ha', e⟩ := h <;> cases e <;> obtain ⟨b, hb, r⟩ := g hs ha <;>
    obtain ⟨b', hb', r'⟩ := g' hs ha'
  · exact ⟨_, ⟨b, hb, b', hb', rfl⟩, fun σ τ s => and_congr (r σ τ s) (r' σ τ s)⟩
  · exact ⟨_, ⟨b, hb, b', hb', rfl⟩, fun σ τ s => imp_congr (r σ τ s) (r' σ τ s)⟩

private theorem GoodF.and {φ ψ : NRead C} (g : GoodF F N φ) (g' : GoodF F N ψ) :
    GoodF F N (φ.and ψ) := (g.and_imp g').1

private theorem GoodF.imp {φ ψ : NRead C} (g : GoodF F N φ) (g' : GoodF F N ψ) :
    GoodF F N (φ.imp ψ) := (g.and_imp g').2

private theorem scope_push {Γ Δ : NCtx} (hs : Scope N Γ Δ) (x : String) (p : PrimTy) :
    Scope (x :: N) ((.ofName x, .val p) :: Γ) ((.ofName x, .val p) :: Δ) := by
  intro z hz
  simp only [NCtx.findAny]
  by_cases e : Var.ofName x = Var.ofName z
  · simp only [if_pos e]
    exact ⟨p, _, _, rfl, rfl⟩
  · obtain ⟨q, i, j, hi, hj⟩ := hs z ((List.mem_cons.1 hz).resolve_left fun h => e (h ▸ rfl))
    simp only [if_neg e, hi, hj]
    exact ⟨q, _, _, rfl, rfl⟩

private theorem agree_push {Γ Δ : NCtx} {σ : State C Γ.ctx} {τ : State C Δ.ctx}
    (hs : Scope N Γ Δ) (a : Agree F N σ τ) (x : String) {p : PrimTy} (v : p.Denote) :
    Agree (Γ := (.ofName x, .val p) :: Γ) (Δ := (.ofName x, .val p) :: Δ) F (x :: N)
      (σ.push (t := .val p) v) (τ.push (t := .val p) v) where
  word := a.word
  len := a.len
  net := a.net
  balance := a.balance
  address := a.address
  locals := by
    intro z hz q i j hi hj
    simp only [NCtx.findAny] at hi hj
    by_cases e : Var.ofName x = Var.ofName z
    · simp only [if_pos e] at hi hj
      cases hi; cases hj; rfl
    · have hz := (List.mem_cons.1 hz).resolve_left fun h => e (h ▸ rfl)
      obtain ⟨q', i', j', hi', hj'⟩ := hs z hz
      simp only [if_neg e, hi', hj'] at hi hj
      cases hi; cases hj
      exact a.locals z hz _ _ _ hi' hj'

private theorem GoodF.all {φ : NRead C} {x : String} {p : PrimTy} (g : GoodF F (x :: N) φ) :
    GoodF F N (.all (.ofName x) p φ) := by
  intro Γ Δ a hs h
  simp only [NRead.all, bind_eq_ok] at h ⊢
  obtain ⟨a, ha, e⟩ := h
  cases e
  obtain ⟨b, hb, r⟩ := g (scope_push hs x p) ha
  exact ⟨_, ⟨b, hb, rfl⟩, fun σ τ s => forall_congr' fun v => r _ _ (agree_push hs s x v)⟩

private theorem GoodF.eq {x y : NTerm C} (gx : Good F N x) (gy : Good F N y) :
    GoodF F N (.eq x y) := by
  intro Γ Δ a hs h
  simp only [NRead.eq, bind_eq_ok] at h ⊢
  obtain ⟨⟨v, u, w⟩, hp, h⟩ := h
  obtain ⟨u', w', hp', r, r'⟩ := gx.pair gy hs hp
  cases v with
  | prim p =>
    cases h
    refine ⟨_, ⟨_, hp', rfl⟩, fun σ τ s => ?_⟩
    have e : u.denote σ = u'.denote τ := r σ τ s
    have e' : w.denote σ = w'.denote τ := r' σ τ s
    simp only [holds_eq, e, e']
  | kint =>
    cases h
    refine ⟨_, ⟨_, hp', rfl⟩, fun σ τ s => ?_⟩
    have e : u.denote σ = u'.denote τ := r σ τ s
    have e' : w.denote σ = w'.denote τ := r' σ τ s
    simp only [NRead.eqK, holds_eq, Tm.denote, Op2.denote, Op0.denote, e, e']

private theorem checks_good {p : PrimTy} {Γ Δ : NCtx} (hs : Scope N Γ Δ) :
    {ts : List (NTerm C)} → (∀ t ∈ ts, Good F N t) → {xs : List (Tm C Γ.ctx (.val p))} →
    ts.mapM (fun t => t.check (.val p) Γ) = .ok xs →
    ∃ ys, ts.mapM (fun t => t.check (.val p) Δ) = .ok ys ∧ ∀ σ τ, Agree F N σ τ →
      ∀ d, (∃ x, x ∈ xs ∧ d = x.denote σ) ↔ ∃ y, y ∈ ys ∧ d = y.denote τ
  | [], _, xs, h => by
    simp only [List.mapM_nil] at h
    cases h
    exact ⟨[], rfl, fun _ _ _ _ => by simp only [List.not_mem_nil, false_and, exists_false]⟩
  | t :: ts, g, xs, h => by
    simp only [List.mapM_cons, bind_eq_ok] at h ⊢
    obtain ⟨x, hx, xs', hxs, e⟩ := h
    cases e
    obtain ⟨y, hy, r⟩ := (g t (.head _)).check hs hx
    obtain ⟨ys, hys, rs⟩ := checks_good hs (fun t h => g t (.tail _ h)) hxs
    refine ⟨_, ⟨y, hy, ys, hys, rfl⟩, fun σ τ s d => ?_⟩
    have e : x.denote σ = y.denote τ := r σ τ s
    simp only [List.mem_cons, exists_eq_or_imp, e, rs σ τ s d]

private theorem terms_good {ctx : SpecCtx C} (hb : Base ctx N) :
    {items : List SpecExpr} → (∀ e ∈ items, Quiet F C N e) → {ts : List (NTerm C)} →
    items.mapM (fun item => do
      let (_, t) ← item.term C ctx
      pure t) = .ok ts → ∀ t ∈ ts, Good F N t
  | [], _, ts, h => by
    simp only [List.mapM_nil] at h
    cases h
    exact fun _ h => nomatch h
  | e :: items, q, ts, h => by
    simp only [List.mapM_cons, bind_eq_ok] at h
    obtain ⟨t, ⟨⟨v, t'⟩, ht, e'⟩, ts', hts, e''⟩ := h
    cases e'; cases e''
    intro t ht'
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact term_good hb e (q e (.head _)) ht
    · exact terms_good hb (fun e h => q e (.tail _ h)) hts t ht'

/-! ### By recursion on the clause -/

private theorem Quiet.all {p : PrimTy} {x : String} {e : SpecExpr} (h : Quiet F C N (.all p x e)) :
    Quiet F C (x :: N) e := by
  simp only [Quiet, readsFunds, SpecExpr.names, SpecExpr.any, SpecExpr.foldMap] at h ⊢
  exact ⟨fun y hy => (h.1 y hy).imp_left (.tail _), h.2⟩

private theorem any_items {here : SpecExpr → Option Bool} : {items : List SpecExpr} → {b : Bool} →
    items.foldl (fun acc item => acc || item.foldMap false (· || ·) here) b = false →
      b = false ∧ ∀ e ∈ items, e.foldMap false (· || ·) here = false
  | [], _, h => ⟨h, fun _ h => nomatch h⟩
  | e :: items, b, h => by
    obtain ⟨h₁, h₂⟩ := any_items (items := items) h
    simp only [Bool.or_eq_false_iff] at h₁
    exact ⟨h₁.1, fun e' h => (List.mem_cons.1 h).elim (· ▸ h₁.2) (h₂ e')⟩

private theorem Quiet.member {p : PrimTy} {k : SpecExpr} {items : List SpecExpr}
    (h : Quiet F C N (.member p k items)) : Quiet F C N k ∧ ∀ e ∈ items, Quiet F C N e := by
  obtain ⟨hn, he, hf⟩ := h
  simp only [SpecExpr.names, List.mem_append, List.mem_flatMap] at hn
  simp only [readsFunds, SpecExpr.any, SpecExpr.foldMap] at he hf
  have he := any_items he
  have hf := hf.imp_right any_items
  exact ⟨⟨fun x hx => hn x (.inl hx), he.1, hf.imp_right (·.1)⟩, fun e h =>
    ⟨fun x hx => hn x (.inr ⟨e, h, hx⟩), he.2 e h, hf.imp_right (·.2 e h)⟩⟩

private theorem Quiet.memberFilter {p : PrimTy} {k g : SpecExpr} {x : String}
    {items : List SpecExpr} (h : Quiet F C N (.memberFilter p k x items g)) :
    Quiet F C N k ∧ Quiet F C (x :: N) g := by
  obtain ⟨hn, he, hf⟩ := h
  simp only [SpecExpr.names, List.mem_append, List.mem_filter, bne_iff_ne] at hn
  simp only [readsFunds, SpecExpr.any, SpecExpr.foldMap, Bool.or_eq_false_iff] at he hf
  refine ⟨⟨fun y hy => hn y (.inl (.inl hy)), (any_items he.1).1,
    hf.imp_right fun h => (any_items h.1).1⟩, fun y hy => ?_, he.2, hf.imp_right (·.2)⟩
  by_cases e : y = x
  · exact .inl (e ▸ .head _)
  · exact (hn y (.inr ⟨hy, e⟩)).imp_left (.tail _)

private theorem Base.push {ctx : SpecCtx C} (hb : Base ctx N) (x : String) (p : PrimTy) :
    Base { ctx with locals := (x, p) :: ctx.locals } (x :: N) :=
  ⟨hb.1, hb.2, hb.3, hb.4, congrArg (x :: ·) hb.5⟩

private theorem cond_good {ctx : SpecCtx C} (hb : Base ctx N) {e : SpecExpr}
    (hq : Quiet F C N e) {φ : NRead C} (h : SpecExpr.fml.cond C ctx e = .ok φ) :
    GoodF F N φ := by
  simp only [SpecExpr.fml.cond, bind_eq_ok] at h
  obtain ⟨⟨v, t⟩, ht, h⟩ := h
  split at h
  · cases h
    exact GoodF.eq (term_good hb e hq ht) (good_app0 fun _ _ _ _ => rfl)
  · cases h

private theorem fml_good {ctx : SpecCtx C} {N : List String} (hb : Base ctx N) (e : SpecExpr)
    (hq : Quiet F C N e) {φ : NRead C} (h : e.fml C ctx = .ok φ) : GoodF F N φ := by
  have iff_good : ∀ {a b : SpecExpr}, sizeOf a < sizeOf e → sizeOf b < sizeOf e →
      Quiet F C N a → Quiet F C N b → ∀ {φ}, SpecExpr.fml.iff C ctx a b = .ok φ → GoodF F N φ := by
    intro a b ha hb' qa qb φ h
    simp only [SpecExpr.fml.iff, bind_eq_ok] at h
    obtain ⟨φ₁, h₁, φ₂, h₂, h⟩ := h
    cases h
    have g₁ := fml_good hb a qa h₁
    have g₂ := fml_good hb b qb h₂
    exact (g₁.imp g₂).and (g₂.imp g₁)
  match e with
  | .bool b =>
    rw [SpecExpr.fml_boolV1] at h
    cases h
    intro Γ Δ a _ h
    cases b <;> cases h <;> exact ⟨_, rfl, fun _ _ _ => Iff.rfl⟩
  | .unop .not a =>
    simp only [SpecExpr.fml, bind_eq_ok] at h
    obtain ⟨φ, h, e⟩ := h
    cases e; exact (fml_good hb a hq.unop h).not
  | .imp a b =>
    have hq := Quiet.index (a := a) (b := b)
      (by simpa only [Quiet, readsFunds, SpecExpr.names, SpecExpr.any, SpecExpr.foldMap] using hq)
    simp only [SpecExpr.fml, bind_eq_ok] at h
    obtain ⟨φ₁, h₁, φ₂, h₂, e⟩ := h
    cases e; exact (fml_good hb a hq.1 h₁).imp (fml_good hb b hq.2 h₂)
  | .iff a b =>
    have hq := Quiet.index (a := a) (b := b)
      (by simpa only [Quiet, readsFunds, SpecExpr.names, SpecExpr.any, SpecExpr.foldMap] using hq)
    simp only [SpecExpr.fml] at h
    exact iff_good (by simp only [SpecExpr.iff.sizeOf_spec]; omega)
      (by simp only [SpecExpr.iff.sizeOf_spec]; omega) hq.1 hq.2 h
  | .all p x a =>
    simp only [SpecExpr.fml] at h
    split at h
    · cases h
    · simp only [pure_bind, bind_eq_ok] at h
      obtain ⟨φ, h, e⟩ := h
      cases e; exact (fml_good (hb.push x p) a hq.all h).all
  | .ex p x a =>
    have hq := Quiet.all (p := p) (x := x) (e := a)
      (by simpa only [Quiet, readsFunds, SpecExpr.names, SpecExpr.any, SpecExpr.foldMap] using hq)
    simp only [SpecExpr.fml] at h
    split at h
    · cases h
    · simp only [pure_bind, bind_eq_ok] at h
      obtain ⟨φ, h, e⟩ := h
      cases e; exact (fml_good (hb.push x p) a hq h).not.all.not
  | .member p k items =>
    simp only [SpecExpr.fml, bind_eq_ok] at h
    obtain ⟨⟨v, t⟩, ht, ts, hts, e⟩ := h
    cases e
    intro Γ Δ a hs h
    simp only [bind_eq_ok] at h ⊢
    obtain ⟨x, hx, xs, hxs, e⟩ := h
    cases e
    obtain ⟨y, hy, r⟩ := (term_good hb k hq.member.1 ht).check hs hx
    obtain ⟨ys, hys, rs⟩ := checks_good hs (terms_good hb hq.member.2 hts) hxs
    refine ⟨_, ⟨y, hy, ys, hys, rfl⟩, fun σ τ s => ?_⟩
    have e : x.denote σ = y.denote τ := r σ τ s
    simp only [holds_finiteMember, e, rs σ τ s]
  | .memberFilter p k x items g =>
    simp only [SpecExpr.fml] at h
    split at h
    · cases h
    simp only [pure_bind, bind_eq_ok] at h
    obtain ⟨⟨v, t⟩, ht, vals, _, φ, hφ, e⟩ := h
    cases e
    intro Γ Δ a hs h
    simp only [bind_eq_ok] at h ⊢
    obtain ⟨u, hu, a, ha, e⟩ := h
    cases e
    obtain ⟨y, hy, r⟩ := (term_good hb k hq.memberFilter.1 ht).check hs hu
    obtain ⟨b, hb', rb⟩ := fml_good (hb.push x p) g hq.memberFilter.2 hφ (scope_push hs x p) ha
    refine ⟨_, ⟨y, hy, b, hb', rfl⟩, fun σ τ s => ?_⟩
    have e : u.denote σ = y.denote τ := r σ τ s
    simp only [holds_filteredMember, e]
    exact exists_congr fun v => and_congr_right fun _ => and_congr_right fun _ =>
      rb _ _ (agree_push hs s x v)
  | .old a => simp only [SpecExpr.fml, hb.ensures] at h; cases h
  | .binop op a b =>
    have ha : sizeOf a < sizeOf (SpecExpr.binop op a b) := by
      simp only [SpecExpr.binop.sizeOf_spec]; omega
    have hb' : sizeOf b < sizeOf (SpecExpr.binop op a b) := by
      simp only [SpecExpr.binop.sizeOf_spec]; omega
    by_cases o : op = .and
    · subst o
      simp only [SpecExpr.fml, bind_eq_ok] at h
      obtain ⟨φ₁, h₁, φ₂, h₂, e⟩ := h
      cases e; exact (fml_good hb a hq.binop.1 h₁).and (fml_good hb b hq.binop.2 h₂)
    by_cases o' : op = .or
    · subst o'
      simp only [SpecExpr.fml, bind_eq_ok] at h
      obtain ⟨φ₁, h₁, φ₂, h₂, e⟩ := h
      cases e; exact ((fml_good hb a hq.binop.1 h₁).not.and (fml_good hb b hq.binop.2 h₂).not).not
    rw [SpecExpr.fml] at h
    · split at h
      · simp only [SpecExpr.termPair, bind_eq_ok] at h
        obtain ⟨_, ⟨⟨pa, ta⟩, h₁, ⟨pb, tb⟩, h₂, e⟩, h⟩ := h
        cases e
        have fin : ∀ eq, GoodF F N eq →
            (pure (if op = .eqB then eq else .not eq) : Except String (NRead C)) = .ok φ →
              GoodF F N φ := by
          intro eq g h
          split at h <;> cases h
          · exact g
          · exact g.not
        split at h
        · obtain ⟨eq, he, h⟩ := bind_eq_ok.1 h
          exact fin eq (iff_good ha hb' hq.binop.1 hq.binop.2 he) h
        · exact fin _ (GoodF.eq (term_good hb a hq.binop.1 h₁) (term_good hb b hq.binop.2 h₂)) h
      · exact cond_good hb hq h
    · exact o
    · exact o'
  | .unop .neg a | .unop .bnot a | .unop .toInt a | .unop .toUint a =>
    simp only [SpecExpr.fml] at h; exact cond_good hb hq h
  | .num _ | .uintLit _ | .name _ | .result | .net _ | .field _ _ | .index _ _ =>
    simp only [SpecExpr.fml] at h; exact cond_good hb hq h
termination_by sizeOf e

end Clause

/-! ## What a persistent clause says -/

open Clause

private theorem get_reset {st st' : Storage C}
    (h : Storage.resetTransient st = Storage.resetTransient st') {x : Name} {T : Ty}
    (hx : lookupBy x C.vars = some T) (hn : x ∉ C.transientRoots) : st.get hx = st'.get hx := by
  have h := congrArg (fun st => SFields.get st hx) h
  simpa only [Storage.resetTransient_get, if_neg hn] using h

private theorem agree_reset {Γ Δ : NCtx} {σ : State C Γ.ctx} {τ : State C Δ.ctx}
    (storage : Storage.resetTransient σ.storage = Storage.resetTransient τ.storage)
    (address : σ.tx.selfAddress = τ.tx.selfAddress)
    (funds : F → σ.net = τ.net ∧ σ.selfBalance = τ.selfBalance) : Agree F [] σ τ where
  word r hr := by
    simp only [Storage.obs_word_ref, get_reset storage _ hr]
  len r hr := by
    simp only [Storage.obs_len_ref, get_reset storage _ hr]
  net h := (funds h).1
  balance h := (funds h).2
  address := address
  locals _ h := nomatch h

/-- **A persistent clause, compiled as an `invariant` is and read at any names
`Γ`**, compiles at no names, and has one truth value in two states that differ
in locals, memory, transient cells and transaction, at one contract address. The
ledger and the balance must agree only where the clause reads them. -/
theorem persistent_holds {e : SpecExpr} (hp : Persistent C e) {φ : NRead C}
    (hφ : e.fml C { storage := .storage, ensures := false, locals := [], result := none } = .ok φ)
    {Γ : NCtx} {ψ : Fml C Γ.ctx} (hψ : φ Γ = .ok ψ) :
    ∃ χ, stateFml C e = .ok χ ∧ ∀ (σ : State C Γ.ctx) (τ : State C []),
      Storage.resetTransient σ.storage = Storage.resetTransient τ.storage →
      σ.tx.selfAddress = τ.tx.selfAddress →
      (readsFunds e = true → σ.net = τ.net ∧ σ.selfBalance = τ.selfBalance) →
      (holds σ ψ ↔ holds τ χ) := by
  have hq : Quiet (readsFunds e = true) C [] e :=
    ⟨fun x hx => .inr (hp.1 x hx), hp.2, by cases readsFunds e <;> simp only [true_or, or_true]⟩
  obtain ⟨χ, hχ, r⟩ := fml_good (N := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ e hq hφ
    (Δ := []) (fun _ h => nomatch h) hψ
  refine ⟨χ, ?_, fun σ τ hs ha hf => r σ τ (agree_reset hs ha hf)⟩
  simp only [stateFml, hφ]
  exact hχ

/-- **Between transactions**: `Sat` of a persistent clause is one truth value in
two worlds at one address whose persistent storage is the same, whatever their
transient cells and timestamps, if their funds agree where the clause reads them. -/
theorem persistent_sat {e : SpecExpr} (hp : Persistent C e) {s t : World C}
    (storage : Storage.resetTransient s.storage = Storage.resetTransient t.storage)
    (address : s.address = t.address)
    (funds : readsFunds e = true → s.net = t.net ∧ s.balance = t.balance) :
    Sat s e ↔ Sat t e := by
  refine exists_congr fun ψ => and_congr_right fun h => ?_
  obtain ⟨φ, hφ, hψ⟩ := bind_eq_ok.1 h
  obtain ⟨χ, hχ, r⟩ := persistent_holds hp hφ (Γ := []) hψ
  cases hχ.symm.trans h
  exact r _ _ (congrArg Storage.resetTransient storage) address funds

/-- Waiting does not change a persistent clause. -/
theorem persistent_atTime {e : SpecExpr} (hp : Persistent C e) (s : World C)
    (t : PrimTy.uint.Denote) : Sat (s.atTime t) e ↔ Sat s e :=
  persistent_sat hp rfl rfl fun _ => ⟨rfl, rfl⟩

/-- Clearing the transient cells does not change a persistent clause. -/
theorem persistent_clear {e : SpecExpr} (hp : Persistent C e) (s : World C) :
    Sat { s with storage := Storage.resetTransient s.storage } e ↔ Sat s e :=
  persistent_sat hp (Storage.resetTransient_idem _) rfl fun _ => ⟨rfl, rfl⟩

/-- **In any state**, read at any names: the compiled clause holds where the
world the state commits satisfies the clause. -/
theorem persistent_ofState {e : SpecExpr} (hp : Persistent C e) {φ : NRead C}
    (hφ : e.fml C { storage := .storage, ensures := false, locals := [], result := none } = .ok φ)
    {Γ : NCtx} {ψ : Fml C Γ.ctx} (hψ : φ Γ = .ok ψ) (σ : State C Γ.ctx) :
    holds σ ψ ↔ Sat (World.ofState σ) e := by
  obtain ⟨χ, hχ, r⟩ := persistent_holds hp hφ hψ
  refine (r σ (World.ofState σ).observe ?_ rfl fun _ => ⟨rfl, rfl⟩).trans
    ⟨fun h => ⟨χ, hχ, h⟩, fun ⟨χ', hχ', h⟩ => by cases hχ.symm.trans hχ'; exact h⟩
  simp only [World.observe, World.ofState, Storage.resetTransient_idem]

section Enter

variable {e : SpecExpr} (hp : Persistent C e) {φ : NRead C}
  (hφ : e.fml C { storage := .storage, ensures := false, locals := [], result := none } = .ok φ)
  {Γ : NCtx} {ψ : Fml C Γ.ctx} (hψ : φ Γ = .ok ψ) {s : World C} {tx : TTx}
  (H : HTy) (heap : Heap H) (args : TEnv C H Γ.ctx)
include hp hφ hψ

/-- **Whatever transaction is observed** at the contract's address, over any
memory and arguments, before a payment is booked: the compiled clause holds
where the world satisfies the clause. -/
theorem persistent_tx (address : tx.selfAddress = s.address) :
    holds { s.observe with tx, H, heap, env := args } ψ ↔ Sat s e := by
  refine (persistent_ofState hp hφ hψ _).trans (persistent_sat hp ?_ address fun _ => ⟨rfl, rfl⟩)
  simp only [World.observe, World.ofState, Storage.resetTransient_idem]

variable {σ : State C []} (enter : s.enter tx = .ok σ) (address : tx.selfAddress = s.address)
include enter address

/-- **In the state a call is entered with**, over its arguments: the compiled
clause holds where the clause is satisfied by the world before the call with the
payment booked, that is with the entry state's ledger and balance. -/
theorem persistent_enter :
    holds { σ with H, heap, env := args } ψ ↔
      Sat { s with net := σ.net, balance := σ.selfBalance } e := by
  have hs := World.enter_storage enter
  have ha : σ.tx.selfAddress = s.address := by
    unfold World.enter at enter
    obtain ⟨_, _, h⟩ := bind_eq_ok.1 enter
    cases h
    exact address
  refine (persistent_ofState hp hφ hψ _).trans (persistent_sat hp ?_ ha fun _ => ⟨rfl, rfl⟩)
  simp only [World.ofState, hs, Storage.resetTransient_idem]

/-- Where the call pays nothing, or the clause reads neither `net(a)` nor
`this.balance`, it holds on entry exactly where it was satisfied before. A paid
call and a clause that reads the funds are not covered: see `persistent_enter`. -/
theorem persistent_enter_same (free : tx.msgValue.1 = 0 ∨ readsFunds e = false) :
    holds { σ with H, heap, env := args } ψ ↔ Sat s e := by
  refine (persistent_enter hp hφ hψ H heap args enter address).trans
    (persistent_sat hp rfl rfl fun h => ?_)
  have zero := free.resolve_right fun h' => nomatch h.symm.trans h'
  cases (World.enter_zero s tx zero).symm.trans enter
  exact ⟨rfl, rfl⟩

end Enter

/-- info: 'Solidity.MachineSpec.persistent_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms persistent_holds

/-- info: 'Solidity.MachineSpec.persistent_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms persistent_sat

/-- info: 'Solidity.MachineSpec.persistent_atTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms persistent_atTime

/-- info: 'Solidity.MachineSpec.persistent_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms persistent_clear

/-- info: 'Solidity.MachineSpec.persistent_ofState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms persistent_ofState

/-- info: 'Solidity.MachineSpec.persistent_tx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms persistent_tx

/-- info: 'Solidity.MachineSpec.persistent_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms persistent_enter

/-- info: 'Solidity.MachineSpec.persistent_enter_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms persistent_enter_same

end Solidity.MachineSpec
