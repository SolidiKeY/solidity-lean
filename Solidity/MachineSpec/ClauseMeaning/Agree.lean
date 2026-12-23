import Solidity.MachineSpec.ClauseMeaning

/-!
# Terms that read the same in two states

A named term is `Good` for the names `N` when it compiles in every context
that has them as soon as it compiles in one, and reads the same in any two
states that agree on the persistent storage, the contract's address, `N` and,
where `F` asks it, the ledger and the balance (`Agree`). One lemma for each term
a persistent clause is compiled to.
-/

namespace Solidity.MachineSpec.Clause

open Lifetime Semantics

variable {C : Contract}

/-! ## Two states a persistent clause cannot tell apart -/

/-- The names `N` are values in both contexts, at one type. -/
def Scope (N : List String) (Γ Δ : NCtx) : Prop :=
  ∀ x ∈ N, ∃ q i j, Γ.findAny (.ofName x) = .ok ⟨.val q, i⟩ ∧ Δ.findAny (.ofName x) = .ok ⟨.val q, j⟩

/-- The states agree on the persistent storage, the contract's address and the
locals `N`, and where `F` holds on the ledger and the contract's balance. -/
structure Agree (F : Prop) (N : List String) {Γ Δ : NCtx} (σ : State C Γ.ctx) (τ : State C Δ.ctx) : Prop where
  word : ∀ {p} (r : SRef C (.prim p)), r.root ∉ C.transientRoots →
    σ.storage.obs.word (.ref r) = τ.storage.obs.word (.ref r)
  len : ∀ {E} (r : SRef C (.ref (.array E))), r.root ∉ C.transientRoots →
    σ.storage.obs.len (.ref r) = τ.storage.obs.len (.ref r)
  net : F → σ.net = τ.net
  balance : F → σ.selfBalance = τ.selfBalance
  address : σ.tx.selfAddress = τ.tx.selfAddress
  locals : ∀ x ∈ N, ∀ q i j, Γ.findAny (.ofName x) = .ok ⟨.val q, i⟩ →
    Δ.findAny (.ofName x) = .ok ⟨.val q, j⟩ →
    (TEnv.get i σ.env : q.Denote) = (TEnv.get j τ.env : q.Denote)

/-- One reading at a sort of the clauses: a value, or a path from a persistent root. -/
def SameDen (C : Contract) : (s : Srt) → s.TDen C → s.TDen C → Prop
  | .val _, a, b => a = b
  | .kint, a, b => a = b
  | .path _, a, b => a = b ∧ ∃ r, a = .ref r ∧ r.root ∉ C.transientRoots
  | _, _, _ => True

variable {F : Prop} {N : List String} {Γ Δ : NCtx}

def Rel (F : Prop) (N : List String) {s : Srt} (x : Tm C Γ.ctx s) (y : Tm C Δ.ctx s) : Prop :=
  ∀ σ τ, Agree F N σ τ → SameDen C s (x.denote σ) (y.denote τ)

/-- The term reads the same wherever the names `N` do. -/
structure Good (F : Prop) (N : List String) {k : SrtK} (t : NTm C k) : Prop where
  resolve : ∀ {Γ Δ s x}, Scope N Γ Δ → t.resolve Γ = .ok ⟨s, x⟩ →
    ∃ y, t.resolve Δ = .ok ⟨s, y⟩ ∧ Rel F N x y
  checkAt : ∀ {f}, t.checkAt? = some f → ∀ {Γ Δ s x}, Scope N Γ Δ → f s Γ = .ok x →
    ∃ y, f s Δ = .ok y ∧ Rel F N x y

private theorem widen_self (text : String) : {s : Srt} → (x : Tm C Γ.ctx s) →
    NTm.widen text s s x = .ok x
  | .sv (.ref (.fixed _ _)), _ => by simp only [NTm.widen, dite_true]; rfl
  | .val .uint, _ | .val .int, _ | .val .bool, _ | .kint, _ | .path _, _ | .st, _ | .sts _, _
  | .spath _ _, _ | .ident _, _ | .addr _, _ | .mem, _ | .mv _, _ | .sv (.prim _), _
  | .sv (.ref (.struct _)), _ | .sv (.ref (.array _)), _ | .sv (.ref (.mapping _ _)), _ => by
    simp only [NTm.widen, dite_true]; rfl

theorem widen_good {text : String} {s' s : Srt} {x : Tm C Γ.ctx s'} {y : Tm C Δ.ctx s'}
    {x' : Tm C Γ.ctx s} (r : Rel F N x y) (h : NTm.widen text s' s x = .ok x') :
    ∃ y', NTm.widen text s' s y = .ok y' ∧ Rel F N x' y' := by
  unfold NTm.widen at h ⊢
  split at h
  · cases h
    exact ⟨_, rfl, fun σ τ a => congrArg (Option.map (Subtype.val)) (r σ τ a)⟩
  · split at h
    · rename_i e
      refine ⟨_, by simp only [dif_pos e]; rfl, fun _ _ _ => trivial⟩
    · rename_i e
      split at h
      · rename_i hf
        exact ⟨_, by simp only [dif_neg e]; rfl, fun _ _ _ => trivial⟩
      · cases h
  · split at h
    · subst_vars
      cases h
      exact ⟨_, widen_self _ _, r⟩
    · cases h

theorem Good.check {k : SrtK} {t : NTm C k} (g : Good F N t) (hs : Scope N Γ Δ) {s : Srt}
    {x : Tm C Γ.ctx s} (h : t.check s Γ = .ok x) : ∃ y, t.check s Δ = .ok y ∧ Rel F N x y := by
  unfold NTm.check at h ⊢
  cases hc : t.checkAt? with
  | some f => rw [hc] at h; exact g.checkAt hc hs h
  | none =>
    simp only [hc, bind_ok] at h
    obtain ⟨⟨s', x'⟩, hx, h⟩ := h
    obtain ⟨y', hy, r⟩ := g.resolve hs hx
    obtain ⟨y, hy', r'⟩ := widen_good r h
    exact ⟨y, by simp only [bind_ok]; exact ⟨_, hy, hy'⟩, r'⟩

theorem Good.resolveV {t : NTerm C} (g : Good F N t) (hs : Scope N Γ Δ) {v}
    {x : Tm C Γ.ctx v.srt} (h : t.resolveV Γ = .ok ⟨v, x⟩) :
    ∃ y, t.resolveV Δ = .ok ⟨v, y⟩ ∧ Rel F N x y := by
  simp only [NTm.resolveV, bind_ok] at h ⊢
  obtain ⟨⟨s, x'⟩, hx, h⟩ := h
  obtain ⟨y, hy, r⟩ := g.resolve hs hx
  cases s with
  | val p => cases h; exact ⟨y, ⟨_, hy, rfl⟩, r⟩
  | kint => cases h; exact ⟨y, ⟨_, hy, rfl⟩, r⟩
  | _ => cases h

theorem Good.pair {a b : NTerm C} (ga : Good F N a) (gb : Good F N b) (hs : Scope N Γ Δ) {v}
    {x x' : Tm C Γ.ctx v.srt} (h : NTm.resolvePairV a b Γ = .ok ⟨v, x, x'⟩) :
    ∃ y y', NTm.resolvePairV a b Δ = .ok ⟨v, y, y'⟩ ∧ Rel F N x y ∧ Rel F N x' y' := by
  unfold NTm.resolvePairV at h ⊢
  split at h
  · rename_i hc
    simp only [bind_ok] at h
    obtain ⟨⟨v', z⟩, hz, w, hw, h⟩ := h
    cases h
    obtain ⟨y', hy', r'⟩ := gb.resolveV hs hz
    obtain ⟨y, hy, r⟩ := ga.check hs hw
    refine ⟨y, y', ?_, r, r'⟩
    rw [if_pos hc]
    simp only [bind_ok]
    exact ⟨_, hy', _, hy, rfl⟩
  · rename_i hc
    simp only [bind_ok] at h
    obtain ⟨⟨v', z⟩, hz, h⟩ := h
    obtain ⟨y, hy, r⟩ := ga.resolveV hs hz
    simp only [if_neg hc]
    split at h
    · rename_i hb
      simp only [bind_ok] at h
      obtain ⟨w, hw, h⟩ := h
      cases h
      obtain ⟨y', hy', r'⟩ := gb.check hs hw
      refine ⟨y, y', ?_, r, r'⟩
      simp only [bind_ok]
      refine ⟨_, hy, ?_⟩
      rw [if_pos hb]
      simp only [bind_ok]
      exact ⟨_, hy', rfl⟩
    · rename_i hb
      simp only [bind_ok] at h
      obtain ⟨_, _, ⟨q, w⟩, hw, h⟩ := h
      obtain ⟨y', hy', r'⟩ := gb.resolve hs hw
      rw [hy]
      simp only [bind, Except.bind, if_neg hb, hy', pure, Except.pure] at h ⊢
      by_cases hk : v' = .prim .uint ∧ q = .kint
      · obtain ⟨rfl, rfl⟩ := hk
        cases h
        exact ⟨_, y', rfl, fun σ τ a => congrArg (Option.map (Subtype.val)) (r σ τ a), r'⟩
      · split at h
        · exact absurd ⟨rfl, rfl⟩ hk
        split at h
        · cases h
        cases h
        obtain ⟨y'', hy'', r''⟩ := widen_good r' ‹_›
        refine ⟨y, y'', ?_, r, r''⟩
        split
        · exact absurd ⟨rfl, rfl⟩ hk
        · simp only [hy'']

/-! ## The terms a clause is compiled to -/

theorem Good.syn {k : SrtK} {t : NTm C k} (h : t.checkAt? = none)
    (hr : ∀ {Γ Δ s x}, Scope N Γ Δ → t.resolve Γ = .ok ⟨s, x⟩ →
      ∃ y, t.resolve Δ = .ok ⟨s, y⟩ ∧ Rel F N x y) : Good F N t :=
  ⟨hr, fun hf => by cases h.symm.trans hf⟩

theorem good_app0 {s : Srt} {o : Op0 C s} {text : String}
    (h : ∀ g g' : State C [], (F → g.selfBalance = g'.selfBalance) → g.tx.selfAddress = g'.tx.selfAddress →
      SameDen C s (o.denote g) (o.denote g')) : Good F N (NTm.app0 o text) :=
  .syn rfl fun _ hx => by
    cases hx
    exact ⟨_, rfl, fun _ _ a => h _ _ a.balance a.address⟩

theorem good_num (n : Int) : Good F N (NTerm.num (C := C) n) where
  resolve _ hx := by
    simp only [NTerm.num, bind_ok] at hx ⊢
    obtain ⟨v, hv, hx⟩ := hx
    cases hx
    exact ⟨_, ⟨v, hv, rfl⟩, fun _ _ _ => rfl⟩
  checkAt hf _ _ s _ _ hx := by
    cases hf
    cases s with
    | val p =>
      simp only [bind_ok] at hx ⊢
      obtain ⟨v, hv, hx⟩ := hx
      cases hx
      exact ⟨_, ⟨v, hv, rfl⟩, fun _ _ _ => rfl⟩
    | kint => cases hx; exact ⟨_, rfl, fun _ _ _ => rfl⟩
    | _ => cases hx

theorem good_pv {x : String} (h : x ∈ N) : Good F N (NTerm.pv (C := C) (.ofName x)) :=
  .syn rfl fun hs hx => by
    obtain ⟨q, i, j, hi, hj⟩ := hs x h
    simp only [NTerm.pv, NTm.pvV, hi, hj, bind_ok] at hx ⊢
    obtain ⟨_, e, hx⟩ := hx
    cases e
    cases hx
    exact ⟨_, ⟨_, rfl, rfl⟩, fun _ _ a => congrArg some (a.locals x h q i j hi hj)⟩

theorem good_app1 {a s : Srt} {o : Op1 C a s} {x : NTm C a.kind} {text : String}
    (g : Good F N x) (hF : F)
    (h : ∀ g g' : State C [], g.net = g'.net → ∀ d d', SameDen C a d d' →
      SameDen C s (o.denote g d) (o.denote g' d')) : Good F N (NTm.app1 o x text) :=
  .syn rfl fun hs hx => by
    simp only [NTm.app1, NTm.syn, bind_ok] at hx ⊢
    obtain ⟨x', hx', hx⟩ := hx
    cases hx
    obtain ⟨y, hy, r⟩ := g.check hs hx'
    exact ⟨_, ⟨y, hy, rfl⟩, fun σ τ a => h _ _ (a.net hF) _ _ (r σ τ a)⟩

theorem good_sub {x y : NTerm C} {text : String} (gx : Good F N x) (gy : Good F N y) :
    Good F N (NTm.app2 (.zbin .sub rfl) x y text) :=
  .syn rfl fun hs hx => by
    simp only [NTm.app2, NTm.syn, bind_ok] at hx ⊢
    obtain ⟨x', hx', y', hy', hx⟩ := hx
    cases hx
    obtain ⟨u, hu, r⟩ := gx.check hs hx'
    obtain ⟨v, hv, r'⟩ := gy.check hs hy'
    refine ⟨_, ⟨u, hu, v, hv, rfl⟩, fun σ τ a => ?_⟩
    have e : x'.denote σ = u.denote τ := r σ τ a
    have e' : y'.denote σ = v.denote τ := r' σ τ a
    change Tm.denote _ _ = Tm.denote _ _
    simp only [Tm.denote, Op2.denote, e, e']

theorem good_binop {op : BinOp} {x y : NTerm C} (gx : Good F N x) (gy : Good F N y) :
    Good F N (NTerm.binop op x y) :=
  .syn rfl fun hs hx => by
    simp only [NTerm.binop, bind_ok] at hx ⊢
    obtain ⟨⟨v, a, b⟩, hp, hx⟩ := hx
    obtain ⟨a', b', hp', ra, rb⟩ := gx.pair gy hs hp
    cases v <;> simp only at hx <;> split at hx <;> rename_i h <;> (try split at hx) <;> cases hx
    all_goals
      first
        | refine ⟨_, ⟨_, hp', dif_pos h⟩, ?_⟩
        | refine ⟨_, ⟨_, hp', (dif_neg h).trans (dif_pos ‹_›)⟩, ?_⟩
      intro σ τ s
      have e : a.denote σ = a'.denote τ := ra σ τ s
      have e' : b.denote σ = b'.denote τ := rb σ τ s
      change Tm.denote _ _ = Tm.denote _ _
      simp only [Tm.denote, Op2.denote, e, e']

theorem good_unop {op : UnOp} {x : NTerm C} (gx : Good F N x) : Good F N (NTerm.unop op x) :=
  .syn rfl fun hs hx => by
    simp only [NTerm.unop, NTm.syn, NTm.resolveVal, bind_ok] at hx ⊢
    obtain ⟨⟨p, a⟩, ⟨⟨s, x'⟩, hx', ha⟩, hx⟩ := hx
    obtain ⟨y, hy, r⟩ := gx.resolve hs hx'
    cases s with
    | val q =>
      cases ha
      simp only at hx
      split at hx
      · rename_i h
        cases hx
        refine ⟨_, ⟨_, ⟨_, hy, rfl⟩, dif_pos h⟩, fun σ τ s => ?_⟩
        have e : a.denote σ = y.denote τ := r σ τ s
        change Tm.denote _ _ = Tm.denote _ _
        simp only [Tm.denote, Op1.denote, e]
      · cases hx
    | _ => cases ha

theorem good_root {r : Name} (h : r ∉ C.transientRoots) : Good F N (NPTerm.root (C := C) r) :=
  .syn rfl fun _ hx => by
    cases hT : C.rootType r with
    | some T =>
      cases (root_resolve hT).symm.trans hx
      exact ⟨_, root_resolve hT, fun _ _ _ => ⟨rfl, _, rfl, h⟩⟩
    | none =>
      simp only [NPTerm.root, NTm.syn] at hx
      split at hx
      · cases hT.symm.trans ‹C.rootType r = some _›
      · cases hx

/-- Below a persistent root every path stays below it. -/
private theorem same_app {U W : Ty} {d d' : SLoc C U} (h : SameDen C (.path U) d d')
    (q : Path U W) : SameDen C (.path W) (ObsLoc.app d q) (ObsLoc.app d' q) := by
  obtain ⟨rfl, r, rfl, hr⟩ := h
  exact ⟨rfl, _, rfl, hr⟩

theorem good_field {p : NPTerm C} {f : Name} (g : Good F N p) : Good F N (p.field f) :=
  .syn rfl fun hs hx => by
    simp only [NPTerm.field, NTm.syn, bind_ok] at hx ⊢
    obtain ⟨⟨s, x'⟩, hx', hx⟩ := hx
    obtain ⟨y, hy, r⟩ := g.resolve hs hx'
    cases s with
    | path T =>
      cases T with
      | ref R =>
        cases R with
        | struct s =>
          simp only [bind_ok] at hx
          obtain ⟨⟨T, ⟨h⟩⟩, hf, hx⟩ := hx
          cases hx
          refine ⟨.app1 (.field h) y, ⟨_, hy, by simp only [hf]; rfl⟩, fun σ τ a => ?_⟩
          change SameDen C (.path T) _ _
          simp only [Tm.denote, Op1.denote]
          exact same_app (r σ τ a) (.field h .nil)
        | _ => cases hx
      | prim => cases hx
    | spath S T =>
      cases T with
      | ref R =>
        cases R with
        | struct s =>
          simp only [bind_ok] at hx
          obtain ⟨⟨T, ⟨h⟩⟩, hf, hx⟩ := hx
          cases hx
          exact ⟨_, ⟨_, hy, by simp only [hf]; rfl⟩, fun _ _ _ => trivial⟩
        | _ => cases hx
      | prim => cases hx
    | _ => cases hx

theorem good_at {p : NPTerm C} {i : NTerm C} (g : Good F N p) (gi : Good F N i) :
    Good F N (p.at i) :=
  .syn rfl fun hs hx => by
    simp only [NPTerm.at, NTm.syn, bind_ok] at hx ⊢
    obtain ⟨⟨s, x'⟩, hx', hx⟩ := hx
    obtain ⟨y, hy, r⟩ := g.resolve hs hx'
    cases s with
    | path T =>
      cases T with
      | ref R =>
        simp only at hx
        cases hi : R.indexTy? with
        | none => simp only [hi] at hx; cases hx
        | some it =>
          simp only [hi, bind_ok] at hx
          obtain ⟨i', hi', hx⟩ := hx
          cases hx
          obtain ⟨j, hj, rj⟩ := gi.check hs hi'
          refine ⟨_, ⟨_, hy, by simp only [hi, NTm.idxAt, hj]; rfl⟩, fun σ τ a => ?_⟩
          have e : i'.denote σ = j.denote τ := rj σ τ a
          have := same_app (r σ τ a) (Path.index it.2.2 ((i'.denote σ).getD (PrimTy.dflt _)))
          simp only [Tm.denote, Op2.denote, ← e]
          exact this
      | prim => cases hx
    | _ => cases hx

theorem good_find {p : NPTerm C} (g : Good F N p) : Good F N (NTerm.find .storage p) :=
  .syn rfl fun hs hx => by
    simp only [NTerm.find, NTm.syn, bind_ok] at hx ⊢
    obtain ⟨_, e, ⟨s, x'⟩, hx', hx⟩ := hx
    cases e
    obtain ⟨y, hy, r⟩ := g.resolve hs hx'
    cases s with
    | path T =>
      cases T with
      | prim p =>
        cases hx
        refine ⟨_, ⟨_, rfl, _, hy, rfl⟩, fun σ τ a => ?_⟩
        obtain ⟨e, l, hl, hr⟩ := r σ τ a
        change some (σ.storage.obs.word _) = some (τ.storage.obs.word _)
        rw [← e, hl, a.word l hr]
      | ref => cases hx
    | _ => cases hx

theorem good_len {p : NPTerm C} (g : Good F N p) : Good F N (NTerm.len .storage p) :=
  .syn rfl fun hs hx => by
    simp only [NTerm.len, NTm.syn, NTm.topStorage, NTm.arrayPath, bind_ok] at hx ⊢
    obtain ⟨_, e, ⟨E, p'⟩, ⟨⟨s, x'⟩, hx', hp⟩, hx⟩ := hx
    cases e
    obtain ⟨y, hy, r⟩ := g.resolve hs hx'
    cases s with
    | path T =>
      cases T with
      | ref R =>
        cases R with
        | array E =>
          cases hp
          cases hx
          refine ⟨_, ⟨_, rfl, _, ⟨_, hy, rfl⟩, rfl⟩, fun σ τ a => ?_⟩
          obtain ⟨e, l, hl, hr⟩ := r σ τ a
          change lenW (σ.storage.obs.len _) = lenW (τ.storage.obs.len _)
          rw [← e, hl, a.len l hr]
        | _ => cases hp
      | prim => cases hp
    | _ => cases hp

end Solidity.MachineSpec.Clause
