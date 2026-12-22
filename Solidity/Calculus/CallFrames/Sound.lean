import Solidity.Calculus.CallFrames.Check
import Solidity.Semantics.RunFrame

/-!
# A checked callee writes its location set only

`Prog.flow_sound`: a program the check follows (`Prog.flow`) ends, if it
ends, in a storage framed by the locations `A` (`FramedBy`), the ledger, the
balance and the transaction as they were, and its locals hold what the check
says they do.  The locations are read where the callee is entered (`σ₀`), so
`assignable balances[to]` is the entry of the argument, whatever the body
assigns to `to` later.
-/

namespace Solidity.CallFrames

open Semantics (Selector lookupBy structDef)

variable {C : Contract} {ps : Ctx}

/-! ## What the locals hold -/

/-- What is known of a local is true of its value `v`, the parameters read
in `σ₀`. -/
def Abs.Holds (σ₀ : State C ps) {H : HTy} : (t : LTy) → Abs C ps t → t.TDenote C H → Prop
  | .val _, a, v => ∀ s, a = some s → v = s.evalT σ₀
  | .alias _, a, v => ∀ y r, a = some y → v = some r → ∃ s, y.shape σ₀ = some s ∧ s.Fits r
  | .mem _, _, _ => True
  | .old, _, _ => True
  | .oldNet, _, _ => True
  | .kint, _, _ => True

/-- What is known of the locals of `Γ` is true of them. -/
def Agree (σ₀ : State C ps) {H : HTy} : (Γ : Ctx) → AbsEnv C ps Γ → TEnv C H Γ → Prop
  | [], _, _ => True
  | t :: Γ, a, e => Abs.Holds σ₀ t a.1 e.1 ∧ Agree σ₀ Γ a.2 e.2

variable {σ₀ : State C ps} {H : HTy}

theorem Abs.holds_unk : (t : LTy) → (v : t.TDenote C H) → Abs.Holds σ₀ t (Abs.unk t) v
  | .val _, _ => fun _ h => by cases h
  | .alias _, _ => fun _ _ h => by cases h
  | .mem _, _ | .old, _ | .oldNet, _ | .kint, _ => trivial

/-- An unset storage local holds whatever is claimed of what it names. -/
theorem Abs.holds_unset {R : RefTy} (a : Abs C ps (.alias R)) :
    Abs.Holds σ₀ (H := H) (.alias R) a none := fun _ _ _ h => by cases h

theorem Abs.holds_wk {H' : HTy} (e : H <+: H') : (t : LTy) → {a : Abs C ps t} →
    {v : t.TDenote C H} → Abs.Holds σ₀ t a v → Abs.Holds σ₀ t a (LTy.TDenote.wk e t v)
  | .val _, _, _, h => h
  | .alias _, _, _, h => h
  | .mem _, _, _, _ | .old, _, _, _ | .oldNet, _, _, _ | .kint, _, _, _ => trivial

/-- The comparison `Abs.le` keeps what holds. -/
theorem Abs.holds_le : (t : LTy) → {a b : Abs C ps t} → {v : t.TDenote C H} →
    Abs.le t a b = true → Abs.Holds σ₀ t b v → Abs.Holds σ₀ t a v
  | .val _, a, b, v, h, hb => by
    intro s hs
    subst hs
    cases b with
    | none => cases h
    | some s' =>
      have h := of_decide_eq_true h
      cases keyCode_inj _ _ h
      exact hb s rfl
  | .alias _, a, b, v, h, hb => by
    intro y r hy hr
    subst hy
    cases b with
    | none => cases h
    | some z =>
      have h : (y.covers z && Nat.beq y.steps.length z.steps.length) = true := h
      rw [Bool.and_eq_true] at h
      obtain ⟨s, hs, hf⟩ := hb z r rfl hr
      cases hbs : z.base.shape σ₀ with
      | none => unfold Sym.shape at hs; rw [hbs] at hs; cases hs
      | some b =>
        obtain ⟨l, m, hl, hbl, hroot, hm⟩ := fits_split hs hbs hf
        have hc := h.1
        simp only [Sym.covers, Bool.and_eq_true] at hc
        refine ⟨⟨b.root, b.steps ++ y.steps.map (Step.label σ₀)⟩, ?_, hroot, ?_⟩
        · unfold Sym.shape; rw [Base.same_sound hc.1, hbs]; rfl
        · rw [hl]
          refine fitsL_append (by rw [hbl]; exact (fitsL_some l l).2 rfl) ?_
          exact prefixes_fits _ _ _ hc.2 (Nat.eq_of_beq_eq_true h.2) hm
  | .mem _, _, _, _, _, _ | .old, _, _, _, _, _ | .oldNet, _, _, _, _, _
  | .kint, _, _, _, _, _ => trivial
where
  prefixes_fits : (ds ws : List (Step C ps)) → (l : List Selector) →
      Step.prefixes ds ws = true → ds.length = ws.length → FitsL (ws.map (Step.label σ₀)) l →
      FitsL (ds.map (Step.label σ₀)) l
    | [], [], _, _, _, h => h
    | [], _ :: _, _, _, h, _ => by cases h
    | _ :: _, [], _, h, _, _ => by cases h
    | _ :: _, _ :: _, [], _, _, h => h.elim
    | d :: ds, w :: ws, b :: l, h, hn, hf => by
      simp only [Step.prefixes, Bool.and_eq_true] at h
      exact ⟨Step.le_sound σ₀ h.1 hf.1,
        prefixes_fits ds ws l h.2 (Nat.succ.inj hn) hf.2⟩

namespace Agree

theorem get : {Γ : Ctx} → {t : LTy} → (i : Idx Γ t) → {α : AbsEnv C ps Γ} → {e : TEnv C H Γ} →
    Agree σ₀ Γ α e → Abs.Holds σ₀ t (AbsEnv.get i α) (TEnv.get i e)
  | _, _, .here, _, _, h => h.1
  | _, _, .there i, _, _, h => get i h.2

theorem set : {Γ : Ctx} → {t : LTy} → (i : Idx Γ t) → {α : AbsEnv C ps Γ} → {e : TEnv C H Γ} →
    {a : Abs C ps t} → {v : t.TDenote C H} → Abs.Holds σ₀ t a v → Agree σ₀ Γ α e →
    Agree σ₀ Γ (AbsEnv.set i a α) (TEnv.set i v e)
  | _, _, .here, _, _, _, _, ha, h => ⟨ha, h.2⟩
  | _, _, .there i, _, _, _, _, ha, h => ⟨h.1, set i ha h.2⟩

theorem drop {Γ : Ctx} : {Δ : Ctx} → (h : Ext Γ Δ) → {α : AbsEnv C ps Δ} → {e : TEnv C H Δ} →
    Agree σ₀ Δ α e → Agree σ₀ Γ (AbsEnv.drop h α) (TEnv.drop h e)
  | _, .refl, _, _, ha => ha
  | _, .push h, _, _, ha => drop h ha.2

theorem append {Γ : Ctx} : (ρ : Ctx) → {β : AbsEnv C ps ρ} → {r : TEnv C H ρ} →
    {α : AbsEnv C ps Γ} → {e : TEnv C H Γ} → Agree σ₀ ρ β r → Agree σ₀ Γ α e →
    Agree σ₀ (ρ ++ Γ) (AbsEnv.append ρ β α) (TEnv.append ρ r e)
  | [], _, _, _, _, _, h => h
  | _ :: ρ, _, _, _, _, hr, h => ⟨hr.1, append ρ hr.2 h⟩

theorem take {Γ : Ctx} : (ρ : Ctx) → {α : AbsEnv C ps (ρ ++ Γ)} → {e : TEnv C H (ρ ++ Γ)} →
    Agree σ₀ (ρ ++ Γ) α e → Agree σ₀ ρ (AbsEnv.take ρ α) (TEnv.take ρ e)
  | [], _, _, _ => trivial
  | _ :: ρ, _, _, h => ⟨h.1, take ρ h.2⟩

theorem unk : (Γ : Ctx) → (e : TEnv C H Γ) → Agree σ₀ Γ (AbsEnv.unk Γ) e
  | [], _ => trivial
  | t :: Γ, e => ⟨Abs.holds_unk t e.1, unk Γ e.2⟩

theorem wk {H' : HTy} (h : H <+: H') : (Γ : Ctx) → {α : AbsEnv C ps Γ} → {e : TEnv C H Γ} →
    Agree σ₀ Γ α e → Agree σ₀ Γ α (TEnv.wk h Γ e)
  | [], _, _, _ => trivial
  | t :: Γ, _, _, ha => ⟨Abs.holds_wk h t ha.1, wk h Γ ha.2⟩

theorem le : (Γ : Ctx) → {α β : AbsEnv C ps Γ} → {e : TEnv C H Γ} →
    AbsEnv.le Γ α β = true → Agree σ₀ Γ β e → Agree σ₀ Γ α e
  | [], _, _, _, _, _ => trivial
  | t :: Γ, α, β, _, h, hb => by
    have h : (Abs.le t α.1 β.1 && AbsEnv.le Γ α.2 β.2) = true := h
    rw [Bool.and_eq_true] at h
    exact ⟨Abs.holds_le t h.1 hb.1, le Γ h.2 hb.2⟩

theorem meetL : (Γ : Ctx) → {α β : AbsEnv C ps Γ} → {e : TEnv C H Γ} →
    Agree σ₀ Γ α e → Agree σ₀ Γ (AbsEnv.meet Γ α β) e
  | [], _, _, _, _ => trivial
  | t :: Γ, α, β, e, h => by
    refine ⟨?_, meetL Γ h.2⟩
    show Abs.Holds σ₀ t (if Abs.le t α.1 β.1 then α.1 else Abs.unk t) e.1
    split
    · exact h.1
    · exact Abs.holds_unk t _

theorem meetR : (Γ : Ctx) → {α β : AbsEnv C ps Γ} → {e : TEnv C H Γ} →
    Agree σ₀ Γ β e → Agree σ₀ Γ (AbsEnv.meet Γ α β) e
  | [], _, _, _, _ => trivial
  | t :: Γ, α, β, e, h => by
    refine ⟨?_, meetR Γ h.2⟩
    show Abs.Holds σ₀ t (if Abs.le t α.1 β.1 then α.1 else Abs.unk t) e.1
    split
    · exact Abs.holds_le t (by assumption) h.1
    · exact Abs.holds_unk t _

/-- Where the callee is entered, each parameter is itself. -/
theorem selfOf : (Γ : Ctx) → (f : (t : LTy) → Idx Γ t → Idx ps t) → (e : TEnv C σ₀.H Γ) →
    (∀ t i, TEnv.get i e = TEnv.get (f t i) σ₀.env) → Agree σ₀ Γ (AbsEnv.selfOf Γ f) e
  | [], _, _, _ => trivial
  | t :: Γ, f, e, h => by
    refine ⟨?_, selfOf Γ _ e.2 fun u i => h u (.there i)⟩
    have h0 : e.1 = TEnv.get (f t .here) σ₀.env := h t .here
    show Abs.Holds σ₀ t (Abs.self t (f t .here)) e.1
    rw [h0]
    cases t with
    | val p => intro s hs; cases hs; rfl
    | alias R =>
      intro y r hy hr
      cases hy
      refine ⟨⟨r.root, r.path.labels.map some ++ []⟩, ?_, rfl, ?_⟩
      · simp only [Sym.shape, Base.shape, hr, Option.map_some, List.map_nil]
      · rw [List.append_nil]; exact (fitsL_some _ _).2 rfl
    | mem | old | oldNet | kint => trivial

theorem self (σ₀ : State C ps) : Agree σ₀ ps (AbsEnv.self C ps) σ₀.env :=
  selfOf ps _ _ fun _ _ => rfl

end Agree

/-! ## Expressions -/

section Exprs

variable {Γ : Ctx} {σ : State C Γ} {α : AbsEnv C ps Γ}

/-- The transaction and the balance are the ones the callee was entered
with, so `msg.sender` is. -/
def Sync (σ₀ : State C ps) (σ : State C Γ) : Prop :=
  σ.tx = σ₀.tx ∧ σ.selfBalance = σ₀.selfBalance

theorem Sync.envVal (h : Sync σ₀ σ) (k : EnvKey) : σ.envVal k = σ₀.envVal k := by
  cases k <;> simp only [State.envVal, h.1, h.2]

theorem keyOf_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {p : PrimTy} (s : Simple C Γ p) :
    Abs.Holds σ₀ (H := σ.H) (.val p) (keyOf α s) (s.evalT σ) := by
  cases s with
  | lit n h => intro s' h'; cases h'; rfl
  | bool b => intro s' h'; cases h'; rfl
  | «local» i => exact ha.get i
  | env k hp =>
    subst hp
    intro s' h'
    cases h'
    exact hs.envVal k

theorem valOf_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {p : PrimTy} (v : Val C Γ p)
    {x : p.Denote} (hx : v.evalT σ = .ok x) :
    Abs.Holds σ₀ (H := σ.H) (.val p) (valOf α v) x := by
  cases v with
  | simple s => cases hx; exact keyOf_sound hs ha s
  | _ => intro s h; cases h

/-- An index's step denotes its label. -/
theorem stepAt_sound {R : RefTy} {k : PrimTy} {V : Ty} (it : IndexTy R k V)
    {i : Option (Simple C ps k)} {x : k.Denote} (h : ∀ s, i = some s → x = s.evalT σ₀) :
    Hit ((stepAt it i).label σ₀) (it.label x) := by
  cases i with
  | none => intro _ h; cases h
  | some s =>
    cases h s rfl
    cases it <;> (intro _ h; cases h; rfl)

/-- A location one step further fits the reference one step further. -/
theorem fits_snoc {y : Sym C ps} {st : Step C ps} {U W : Ty} {r : SRef C U} {q : Path U W}
    {b : Selector} (hq : q.labels = [b]) (hb : Hit (st.label σ₀) b)
    (h : ∃ s, y.shape σ₀ = some s ∧ s.Fits r) :
    ∃ s, (y.snoc st).shape σ₀ = some s ∧ s.Fits (r.append q) := by
  obtain ⟨s, hs, hr, hf⟩ := h
  refine ⟨⟨s.root, s.steps ++ [st.label σ₀]⟩, ?_, hr, ?_⟩
  · unfold Sym.shape at hs ⊢
    show (y.base.shape σ₀).map _ = _
    cases hbs : y.base.shape σ₀ with
    | none => rw [hbs] at hs; cases hs
    | some b' =>
      rw [hbs] at hs
      cases hs
      simp only [Sym.snoc, Option.map_some, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc]
  · show FitsL _ (r.path.append q).labels
    rw [Path.labels_append, hq]
    exact fitsL_append hf ⟨hb, trivial⟩

mutual

/-- **The location a path names, it resolves to**: `p.age` with `p` known to
be `persons[i]` is `persons[i].age`. -/
theorem symP_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) : {T : Ty} → (b : SPath C Γ T) →
    {r : SRef C T} → b.resolveT σ = .ok r → ∀ y, symP α b = some y →
    ∃ s, y.shape σ₀ = some s ∧ s.Fits r
  | _, .alias i, r, h, y, hy => by
    simp only [SPath.resolveT] at h
    split at h
    · rename_i r' hr'
      cases h
      exact ha.get i y _ hy hr'
    · cases h
  | _, .loc l, _, h, y, hy => symL_sound hs ha l h y hy

theorem symL_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) : {T : Ty} → (l : Loc C Γ T) →
    {r : SRef C T} → l.resolveT σ = .ok r → ∀ y, symL α l = some y →
    ∃ s, y.shape σ₀ = some s ∧ s.Fits r
  | _, .root n h', r, h, y, hy => by
    cases h
    simp only [symL, Option.some.injEq] at hy
    subst hy
    refine ⟨⟨n, []⟩, rfl, rfl, ?_⟩
    show FitsL [] (Path.nil (T := _)).labels
    rw [Path.labels_nil]
    trivial
  | _, .field b f hf, r, h, y, hy => by
    simp only [Loc.resolveT] at h
    obtain ⟨r', hr', h⟩ := tbind_ok_inv h
    cases h
    simp only [symL, Option.map_eq_some_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact fits_snoc (b := .field f) (by rw [Path.labels_field, Path.labels_nil])
      (fun _ h => by cases h; rfl) (symP_sound hs ha b hr' z hz)
  | _, .index it b i, r, h, y, hy => by
    simp only [Loc.resolveT] at h
    obtain ⟨r', hr', h⟩ := tbind_ok_inv h
    obtain ⟨k, hk, h⟩ := tbind_ok_inv h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    simp only [symL, Option.map_eq_some_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact fits_snoc (Path.labels_index it k) (stepAt_sound it (valOf_sound hs ha i hk))
      (symP_sound hs ha b hr' z hz)

end

/-- A location the check finds in `A` is covered by `A`'s shapes. -/
theorem inSet_sound {A : List (Sym C ps)} {y : Option (Sym C ps)} (h : inSet A y = true)
    {U : Ty} {r : SRef C U} (hy : ∀ z, y = some z → ∃ s, z.shape σ₀ = some s ∧ s.Fits r) :
    ∃ s ∈ shapesOf σ₀ A, s.Covers r := by
  cases y with
  | none => cases h
  | some y =>
    obtain ⟨d, hd, hc⟩ := List.any_eq_true.1 (show (A.any fun d => d.covers y) = true from h)
    obtain ⟨s, hs, hf⟩ := hy y rfl
    obtain ⟨s', hs', hc'⟩ := Sym.covers_sound hc hs hf
    exact ⟨s', List.mem_filterMap.2 ⟨d, hd, hs'⟩, hc'⟩

theorem absArgs_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) : {qs : Ctx} →
    (as : Args C Γ qs) → {a : TEnv C σ.H qs} → as.evalT σ = .ok a → Agree σ₀ qs (absArgs α as) a
  | _, .nil, _, _ => trivial
  | _, .snoc as p _ e, a, h => by
    obtain ⟨r, hr, h⟩ := tbind_ok_inv (show (do
      let r ← as.evalT σ; let v ← e.evalT σ; pure (v, r)) = Except.ok a from h)
    obtain ⟨v, hv, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨valOf_sound hs ha e hv, absArgs_sound hs ha as hr⟩
  | _, .snocStorage as R _ e, a, h => by
    obtain ⟨r, hr, h⟩ := tbind_ok_inv (show (do
      let r ← as.evalT σ; let v ← e.resolveT σ; pure (some v, r)) = Except.ok a from h)
    obtain ⟨v, hv, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨fun y r hy hr => by cases hr; exact symP_sound hs ha e hv y hy,
      absArgs_sound hs ha as hr⟩
  | _, .snocMemory as R _ e, a, h => by
    obtain ⟨r, hr, h⟩ := tbind_ok_inv (show (do
      let r ← as.evalT σ; let v ← e.mvalT σ; pure (some v, r)) = Except.ok a from h)
    obtain ⟨v, hv, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨trivial, absArgs_sound hs ha as hr⟩

end Exprs

/-! ## The frame of a state -/

/-- **`τ` is `σ` outside the locations `S`** and the locals: the storage
framed, the ledger, the balance and the transaction the same. -/
structure Kept (S : List Shape) {Γ Δ : Ctx} (σ : State C Γ) (τ : State C Δ) : Prop where
  storage : FramedBy S σ.storage τ.storage
  net : τ.net = σ.net
  selfBalance : τ.selfBalance = σ.selfBalance
  tx : τ.tx = σ.tx

namespace Kept

variable {S : List Shape} {Γ Δ Ε : Ctx}

theorem trans {σ : State C Γ} {τ : State C Δ} {υ : State C Ε} (h : Kept S σ τ)
    (h' : Kept S τ υ) : Kept S σ υ :=
  ⟨h.storage.trans h'.storage, h'.net.trans h.net, h'.selfBalance.trans h.selfBalance,
    h'.tx.trans h.tx⟩

/-- The global part unchanged. -/
theorem same {σ : State C Γ} {τ : State C Δ} (hs : τ.storage = σ.storage) (hn : τ.net = σ.net)
    (hb : τ.selfBalance = σ.selfBalance) (ht : τ.tx = σ.tx) : Kept S σ τ :=
  ⟨hs ▸ FramedBy.refl _ _, hn, hb, ht⟩

theorem withStorage {σ : State C Γ} {st : Storage C} (h : FramedBy S σ.storage st) :
    Kept S σ (σ.withStorage st) := ⟨h, rfl, rfl, rfl⟩

theorem sync {σ : State C Γ} {τ : State C Δ} (h : Kept S σ τ) (hs : Sync σ₀ σ) : Sync σ₀ τ :=
  ⟨h.tx.trans hs.1, h.selfBalance.trans hs.2⟩

/-- The locals replaced on the right. -/
theorem envR {σ : State C Γ} {τ : State C Δ} (h : Kept S σ τ) (e : TEnv C τ.H Ε) :
    Kept S σ (τ.withEnv e) := ⟨h.storage, h.net, h.selfBalance, h.tx⟩

/-- The locals replaced on the left. -/
theorem envL {σ : State C Γ} {τ : State C Δ} (e : TEnv C σ.H Ε) (h : Kept S (σ.withEnv e) τ) :
    Kept S σ τ := ⟨h.storage, h.net, h.selfBalance, h.tx⟩

end Kept

/-! ## Statements -/

section Stmts

variable {A : List (Sym C ps)} {R : Option (List (Sym C ps))} {Γ : Ctx} {σ : State C Γ}
  {α : AbsEnv C ps Γ}

theorem check_some {β : Type} {b : Bool} {k : Option β} {x : β} (h : check b k = some x) :
    b = true ∧ k = some x := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, h⟩

theorem opStoreT_sound (op : BinOp) {p : PrimTy} {r : SRef C (.prim p)}
    {v : p.Denote} {o : Out C σ.H Γ} (ha : Agree σ₀ Γ α σ.env)
    (hr : ∃ s ∈ shapesOf σ₀ A, s.Covers r) (h : opStoreT σ op r v = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ α o.st.env := by
  unfold opStoreT at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨st, hs, h⟩ := tbind_ok_inv h
  cases h
  exact ⟨.withStorage (.save hr (TRes.ofOpt_ok hs)), ha⟩

theorem bumpStoreT_sound (op : IncDec) {p : PrimTy} {r : SRef C (.prim p)}
    {o : Out C σ.H Γ} {w : p.Denote} (ha : Agree σ₀ Γ α σ.env)
    (hr : ∃ s ∈ shapesOf σ₀ A, s.Covers r) (h : bumpStoreT σ op r = .ok (o, w)) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ α o.st.env := by
  unfold bumpStoreT at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨st, hs, h⟩ := tbind_ok_inv h
  cases h
  exact ⟨.withStorage (.save hr (TRes.ofOpt_ok hs)), ha⟩

/-- A compound target's location is the location it writes. -/
theorem symO_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) :
    (∀ {p : PrimTy} (n : Name) (h : C.rootType n = some (.prim p)),
      ∀ z, symO α (.root n h) = some z →
        ∃ s, z.shape σ₀ = some s ∧ s.Fits (SRef.ofRoot (C := C) n h)) ∧
    (∀ {p : PrimTy} {s : Name} (b : SPath C Γ (.struct s)) (f : Name)
      (h : C.fieldType s f = some (.prim p)) {r}, (Loc.field b f h).resolveT σ = .ok r →
      ∀ z, symO α (.field b f h) = some z → ∃ s, z.shape σ₀ = some s ∧ s.Fits r) ∧
    (∀ {p k : PrimTy} {T : RefTy} (it : IndexTy T k (.prim p)) (b : SPath C Γ (.ref T))
      (i : Simple C Γ k) {r}, (Loc.index it b (.simple i)).resolveT σ = .ok r →
      ∀ z, symO α (.index it b i) = some z → ∃ s, z.shape σ₀ = some s ∧ s.Fits r) :=
  ⟨fun n h z hz => symL_sound hs ha (.root n h) rfl z hz,
    fun b f h _ hr z hz => symL_sound hs ha (.field b f h) hr z hz,
    fun it b i _ hr z hz => symL_sound hs ha (.index it b (.simple i)) hr z hz⟩

theorem flowO_store (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) (op : BinOp) {p : PrimTy}
    (l : OpLoc C Γ p) {β : AbsEnv C ps Γ} (hf : flowO A α l = some β) {v : p.Denote}
    {o : Out C σ.H Γ} (h : l.storeT σ op v = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ β o.st.env := by
  cases l with
  | «local» i =>
    cases hf
    simp only [OpLoc.storeT] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.same rfl rfl rfl rfl, ha.set i (Abs.holds_unk (.val _) _)⟩
  | root r h' =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    exact opStoreT_sound op ha (inSet_sound hc ((symO_sound hs ha).1 r h')) h
  | field b f h' =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    simp only [OpLoc.storeT] at h
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    exact opStoreT_sound op ha (inSet_sound hc ((symO_sound hs ha).2.1 b f h' hr)) h
  | index it b i =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    simp only [OpLoc.storeT] at h
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    exact opStoreT_sound op ha (inSet_sound hc ((symO_sound hs ha).2.2 it b i hr)) h
  | mfield => cases hf
  | mindex => cases hf

theorem flowO_bump (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) (op : IncDec) {p : PrimTy}
    (l : OpLoc C Γ p) {β : AbsEnv C ps Γ} (hf : flowO A α l = some β) {w : p.Denote}
    {o : Out C σ.H Γ} (h : l.bumpT σ op = .ok (o, w)) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ β o.st.env := by
  cases l with
  | «local» i =>
    cases hf
    simp only [OpLoc.bumpT] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.same rfl rfl rfl rfl, ha.set i (Abs.holds_unk (.val _) _)⟩
  | root r h' =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    exact bumpStoreT_sound op ha (inSet_sound hc ((symO_sound hs ha).1 r h')) h
  | field b f h' =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    simp only [OpLoc.bumpT] at h
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    exact bumpStoreT_sound op ha (inSet_sound hc ((symO_sound hs ha).2.1 b f h' hr)) h
  | index it b i =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    simp only [OpLoc.bumpT] at h
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    exact bumpStoreT_sound op ha (inSet_sound hc ((symO_sound hs ha).2.2 it b i hr)) h
  | mfield => cases hf
  | mindex => cases hf

/-- What a storage local's right-hand side leaves, and the location it
names. -/
theorem flowRhs_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {T : RefTy} (r : ARhs C Γ T)
    {y : Option (Sym C ps)} (hf : flowRhs A R α r = some y) {st : Storage C}
    {ref : SRef C (.ref T)} (h : r.evalT σ = .ok (st, ref)) :
    FramedBy (shapesOf σ₀ A) σ.storage st ∧
      Abs.Holds σ₀ (H := σ.H) (.alias T) y (some ref) := by
  cases r with
  | path p =>
    obtain ⟨_, hf⟩ := check_some hf
    cases hf
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.refl _ _, fun y r hy hr' => by cases hr'; exact symP_sound hs ha p hr y hy⟩
  | push b hd =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    simp only [ARhs.evalT] at h
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    split at h
    · cases h
    · obtain ⟨⟨st', n⟩, hp, h⟩ := tbind_ok_inv h
      cases h
      refine ⟨.pushPlace (inSet_sound hc (symP_sound hs ha b hr)) (TRes.ofOpt_ok hp),
        fun y r' hy hr' => ?_⟩
      cases hr'
      simp only [Option.map_eq_some_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact fits_snoc (Path.labels_index _ n) (fun _ h => by cases h)
        (symP_sound hs ha b hr z hz)

/-- `b.push(…)` into a covered array. -/
theorem push_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {E : Ty}
    (b : SPath C Γ (.array E)) (v : Option (Src C Γ E)) (hc : inSet A (symP α b) = true)
    {o : Out C σ.H Γ} (h : TRun.push b v σ = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ α o.st.env := by
  simp only [TRun.push] at h
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h
  have key : ∀ x : Option (SVal E), (if σ.storage.full r then .error .exhausted else do
      let st ← TRes.ofOpt (σ.storage.push r fun slot => some (x.getD slot))
      pure ⟨σ.withStorage st, List.prefix_refl _⟩ : TRes (Out C σ.H Γ)) = .ok o →
      Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ α o.st.env := by
    intro x h
    split at h
    · cases h
    obtain ⟨st, hst, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.withStorage (.push (inSet_sound hc (symP_sound hs ha b hr)) (TRes.ofOpt_ok hst)), ha⟩
  cases v with
  | none => exact key none h
  | some s =>
    obtain ⟨x, _, h⟩ := tbind_ok_inv h
    exact key (some x.strip) h

/-- The location of the slot a push appends is in the array. -/
theorem covers_slot {S : List Shape} {E : Ty} {r : SRef C (.ref (.array E))}
    (h : ∃ s ∈ S, s.Covers r) (n : PrimTy.uint.Denote) :
    ∃ s ∈ S, s.Covers (r.index (.arr .dyn) n) := by
  obtain ⟨s, hs, hr, hc⟩ := h
  refine ⟨s, hs, hr, ?_⟩
  show CoversL _ (r.path.append _).labels
  rw [Path.labels_append]
  exact go _ _ _ hc
where
  go : (s : List (Option Selector)) → (l m : List Selector) → CoversL s l → CoversL s (l ++ m)
    | [], _, _, _ => trivial
    | _ :: s, _ :: l, m, h => ⟨h.1, go s l m h.2⟩

theorem enterT_sound {qs : Ctx} {rs Γ' : Ctx} (ret : CallRet Γ rs Γ') (hm : ret.noMem = true)
    (τ : State C qs) (S : List Shape) : Kept S τ (ret.enterT τ).st ∧
      ∀ {β : AbsEnv C ps qs}, Agree σ₀ qs β τ.env →
        Agree σ₀ (rs ++ qs) (AbsEnv.append rs (AbsEnv.unk rs) β) (ret.enterT τ).st.env := by
  cases ret with
  | none => exact ⟨.same rfl rfl rfl rfl, id⟩
  | val p r res => exact ⟨.same rfl rfl rfl rfl, fun h => ⟨Abs.holds_unk (.val p) _, h⟩⟩
  | mem => cases hm
  | storage R r => exact ⟨.same rfl rfl rfl rfl, fun h => ⟨Abs.holds_unk (.alias R) _, h⟩⟩
  | rets bs =>
    refine ⟨rets bs hm, ?_⟩
    intro β h
    exact go bs hm h
where
  rets : {ρ : Ctx} → (bs : RetBinders ρ) → bs.noMem = true → Kept S τ (bs.enterT τ).st
    | _, .nil, _ => .same rfl rfl rfl rfl
    | _, .snoc bs _ _, h => ⟨(rets bs h).1, (rets bs h).2, (rets bs h).3, (rets bs h).4⟩
    | _, .snocMem .., h => by cases h
  go : {ρ : Ctx} → (bs : RetBinders ρ) → bs.noMem = true → {β : AbsEnv C ps qs} →
      Agree σ₀ qs β τ.env → Agree σ₀ (ρ ++ qs) (AbsEnv.append ρ (AbsEnv.unk ρ) β)
        (bs.enterT τ).st.env
    | _, .nil, _, _, h => h
    | _, .snoc bs p _, hb, _, h => ⟨Abs.holds_unk (.val p) _, go bs hb h⟩
    | _, .snocMem .., hb, _, _ => by cases hb

theorem leaveT_sound {rs Γ' : Ctx} (ret : CallRet Γ rs Γ') {H : HTy} {e : TEnv C H Γ}
    (h : Agree σ₀ Γ α e) {ρ : AbsEnv C ps rs} {r : TEnv C H rs} (hr : Agree σ₀ rs ρ r) :
    Agree σ₀ Γ' (absLeave α ret ρ) (ret.leaveT e r) := by
  cases ret with
  | none => exact h
  | val p x res => cases res with
    | none => exact h
    | some i => exact h.set i hr.1
  | rets bs => exact Agree.append _ hr h
  | mem => exact ⟨trivial, h⟩
  | storage => exact ⟨hr.1, h⟩

/-- A call followed: its body entered with what the arguments hold. -/
theorem call_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {Γ' qs rs Γf : Ctx}
    (args : Args C Γ qs) (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ qs) Γf)
    (hm : ret.noMem = true) {β : AbsEnv C ps Γf}
    (ih : ∀ {τ : State C (rs ++ qs)} {o : Out C τ.H Γf}, Sync σ₀ τ →
      Agree σ₀ _ (AbsEnv.append rs (AbsEnv.unk rs) (absArgs α args)) τ.env →
      Prog.run τ body = .ok o → Kept (shapesOf σ₀ A) τ o.st ∧ Agree σ₀ Γf β o.st.env)
    {o : Out C σ.H Γ'} (h : TRun.call args ret body.ext body.runR σ = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧
      Agree σ₀ Γ' (absLeave α ret (AbsEnv.take rs (β.drop body.ext))) o.st.env := by
  rw [TRun.call_eq] at h
  obtain ⟨a, haa, h⟩ := tbind_ok_inv h
  unfold TRun.callFrom at h
  obtain ⟨o', hb, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨hk, hag⟩ := enterT_sound (σ₀ := σ₀) ret hm (σ.withEnv a) (shapesOf σ₀ A)
  obtain ⟨hk', hag'⟩ := ih (hk.sync hs) (hag (absArgs_sound hs ha args haa)) hb
  exact ⟨((hk.trans hk').envL a).envR _,
    leaveT_sound ret (ha.wk _ _) (Agree.take rs (hag'.drop body.ext))⟩

/-- `uint x = e;` followed. -/
theorem declLocal_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) (p : PrimTy) (x : Var)
    (init : Option (Val C Γ p))
    {β : AbsEnv C ps (.val p :: Γ)} (hf : Stmt.flow A R (.declLocal p x init) α = some β)
    {o : Out C σ.H (.val p :: Γ)} (h : Stmt.run σ (.declLocal p x init) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (.val p :: Γ) β o.st.env := by
  change TRun.declLocal p init σ = .ok o at h
  cases init with
  | none =>
    cases hf
    cases h
    exact ⟨.same rfl rfl rfl rfl, Abs.holds_unk (.val p) _, ha⟩
  | some e =>
    obtain ⟨_, hf⟩ := check_some hf
    cases hf
    simp only [TRun.declLocal] at h
    obtain ⟨_, hv, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.same rfl rfl rfl rfl, valOf_sound hs ha e hv, ha⟩

/-- `p = q;` followed. -/
theorem rebind_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {T : RefTy} (i : Idx Γ (.alias T))
    (r : ARhs C Γ T)
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow A R (.rebind i r) α = some β)
    {o : Out C σ.H (Γ)} (h : Stmt.run σ (.rebind i r) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (Γ) β o.st.env := by
  change TRun.rebind i r σ = .ok o at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (show (flowRhs A R α r).map _ = some β from hf)
  simp only [TRun.rebind] at h
  obtain ⟨⟨st, ref⟩, hr, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨hk, hv⟩ := flowRhs_sound hs ha r hy hr
  exact ⟨⟨hk, rfl, rfl, rfl⟩, ha.set i hv⟩

/-- `Person storage p = q;` followed. -/
theorem declStorage_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) (T : RefTy) (x : Var)
    (init : Option (ARhs C Γ T))
    {β : AbsEnv C ps (.alias T :: Γ)} (hf : Stmt.flow A R (.declStorage T x init) α = some β)
    {o : Out C σ.H (.alias T :: Γ)} (h : Stmt.run σ (.declStorage T x init) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (.alias T :: Γ) β o.st.env := by
  change TRun.declStorage T init σ = .ok o at h
  cases init with
  | none =>
    cases hf
    cases h
    exact ⟨.same rfl rfl rfl rfl, Abs.holds_unset _, ha⟩
  | some r =>
    obtain ⟨y, hy, rfl⟩ :=
      Option.map_eq_some_iff.1 (show (flowRhs A R α r).map _ = some β from hf)
    simp only [TRun.declStorage] at h
    obtain ⟨⟨st, ref⟩, hr, h⟩ := tbind_ok_inv h
    cases h
    obtain ⟨hk, hv⟩ := flowRhs_sound hs ha r hy hr
    exact ⟨⟨hk, rfl, rfl, rfl⟩, hv, ha⟩

/-- `y = x++;` followed. -/
theorem assignIncDec_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {p : PrimTy} (i : Idx Γ (.val p))
    (op : IncDec) {hp : p.isNumeric = true} (l : OpLoc C Γ p) {hl : l.recvSimple = true}
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow A R (.assignIncDec i op hp l hl) α = some β)
    {o : Out C σ.H (Γ)} (h : Stmt.run σ (.assignIncDec i op hp l hl) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (Γ) β o.st.env := by
  change TRun.assignIncDec i op l σ = .ok o at h
  obtain ⟨γ, hg, rfl⟩ := Option.map_eq_some_iff.1 (show (flowO A α l).map _ = some β from hf)
  simp only [TRun.assignIncDec] at h
  obtain ⟨⟨o', w⟩, hb, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨hk, hag⟩ := flowO_bump hs ha op l hg hb
  exact ⟨⟨hk.1, hk.2, hk.3, hk.4⟩, hag.set i (Abs.holds_unk (.val _) _)⟩

/-- `y = xs.push();` followed. -/
theorem assignLocalPush_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {p : PrimTy} (i : Idx Γ (.val p))
    (b : SPath C Γ (.array (.prim p)))
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow A R (.assignLocalPush i b) α = some β)
    {o : Out C σ.H (Γ)} (h : Stmt.run σ (.assignLocalPush i b) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (Γ) β o.st.env := by
  obtain ⟨hc, hf⟩ := check_some hf
  cases hf
  change TRun.assignLocalPush i b σ = .ok o at h
  simp only [TRun.assignLocalPush] at h
  obtain ⟨o', hp, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨hk, hag⟩ := push_sound hs ha b none hc hp
  exact ⟨⟨hk.1, hk.2, hk.3, hk.4⟩, hag.set i (Abs.holds_unk (.val _) _)⟩

/-- `xs.push() += e;` followed. -/
theorem pushOpAssign_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {p : PrimTy} (op : BinOp)
    {hop : op.hasCompoundAssign = true} {hp : p.isNumeric = true}
    (b : SPath C Γ (.array (.prim p))) (r : Val C Γ p)
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow A R (.pushOpAssign op hop hp b r) α = some β)
    {o : Out C σ.H (Γ)} (h : Stmt.run σ (.pushOpAssign op hop hp b r) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (Γ) β o.st.env := by
  obtain ⟨hc, hf⟩ := check_some hf
  cases hf
  change TRun.pushOpAssign op b r σ = .ok o at h
  simp only [TRun.pushOpAssign] at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨ref, hr, h⟩ := tbind_ok_inv h
  split at h
  · cases h
  · obtain ⟨⟨st, n⟩, hp, h⟩ := tbind_ok_inv h
    have hcov := inSet_sound hc (symP_sound hs ha b hr)
    obtain ⟨hk, hag⟩ := opStoreT_sound (σ := σ.withStorage st) op ha (covers_slot hcov n) h
    exact ⟨(Kept.withStorage (.pushPlace hcov (TRes.ofOpt_ok hp))).trans hk, hag⟩

/-- `xs.push()++;` followed. -/
theorem pushIncDec_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {p : PrimTy} (op : IncDec)
    {hp : p.isNumeric = true} (b : SPath C Γ (.array (.prim p)))
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow A R (.pushIncDec op hp b) α = some β)
    {o : Out C σ.H (Γ)} (h : Stmt.run σ (.pushIncDec op hp b) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (Γ) β o.st.env := by
  obtain ⟨hc, hf⟩ := check_some hf
  cases hf
  change TRun.pushIncDec op b σ = .ok o at h
  simp only [TRun.pushIncDec] at h
  obtain ⟨ref, hr, h⟩ := tbind_ok_inv h
  split at h
  · cases h
  · obtain ⟨⟨st, n⟩, hp, h⟩ := tbind_ok_inv h
    obtain ⟨⟨o', w⟩, hb, h⟩ := tbind_ok_inv h
    cases h
    have hcov := inSet_sound hc (symP_sound hs ha b hr)
    obtain ⟨hk, hag⟩ := bumpStoreT_sound (σ := σ.withStorage st) op ha (covers_slot hcov n) hb
    exact ⟨(Kept.withStorage (.pushPlace hcov (TRes.ofOpt_ok hp))).trans hk, hag⟩

/-- A loop followed, given its body. -/
theorem loop_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {Γ₁ : Ctx} (a : LoopAnn C Γ)
    (c : Val C Γ .bool) (body : Prog C Γ Γ₁)
    (ih : ∀ {α : AbsEnv C ps Γ} {β : AbsEnv C ps Γ₁}, Prog.flow A R body α = some β →
      ∀ {τ : State C Γ} {o : Out C τ.H Γ₁}, Sync σ₀ τ → Agree σ₀ Γ α τ.env →
      Prog.run τ body = .ok o → Kept (shapesOf σ₀ A) τ o.st ∧ Agree σ₀ Γ₁ β o.st.env)
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow A R (.loop a c body) α = some β)
    {o : Out C σ.H (Γ)} (h : Stmt.run σ (.loop a c body) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (Γ) β o.st.env := by
  obtain ⟨hc, hf⟩ := check_some hf
  rw [Bool.and_eq_true] at hc
  obtain ⟨β', hb, hf⟩ := Option.bind_eq_some_iff.1 hf
  obtain ⟨hle, hf⟩ := check_some hf
  cases hf
  change TLoop.run (fun o : Out C σ.H _ => (body.runR o.st).map
      fun o' => ⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩) (fun o => c.evalT o.st)
      ⟨σ, List.prefix_refl _⟩ = .ok o at h
  refine TLoop.run_induct
    (P := fun a : Out C σ.H _ => Kept (shapesOf σ₀ A) σ a.st ∧ Agree σ₀ Γ _ a.st.env)
    (Q := fun r => ∀ o, r = .ok o → Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ _ o.st.env)
    ⟨.same rfl rfl rfl rfl, Agree.le Γ hc.1 ha⟩ (fun a hP => ?_) (fun _ h => by cases h) o h
  unfold TLoop.step
  dsimp only
  cases c.evalT a.st with
  | error => dsimp only; intro _ h; cases h
  | ok v =>
    cases v with
    | false => dsimp only; intro _ h; cases h; exact hP
    | true =>
      dsimp only
      cases hr : (body.runR a.st).map
          (fun o' => (⟨o'.st.drop body.ext, a.ext.trans o'.ext⟩ : Out C σ.H _)) with
      | error => dsimp only; intro _ h; cases h
      | ok a' =>
        dsimp only
        obtain ⟨o', hr', rfl⟩ := tmap_ok_inv hr
        obtain ⟨hk, hag⟩ := ih hb (hP.1.sync hs) hP.2 hr'
        exact ⟨hP.1.trans (hk.envR _), Agree.le Γ hle (hag.drop body.ext)⟩

end Stmts

mutual

/-- **A followed statement is framed** by the locations `A`, and leaves the
locals as the check says. -/
theorem Stmt.flow_sound {A : List (Sym C ps)} {R : Option (List (Sym C ps))} :
    {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → {α : AbsEnv C ps Γ} → {β : AbsEnv C ps Γ'} →
    Stmt.flow A R s α = some β → {σ : State C Γ} → Sync σ₀ σ → Agree σ₀ Γ α σ.env →
    {o : Out C σ.H Γ'} → s.run σ = .ok o →
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ' β o.st.env
  | _, _, .assign l r, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    change TRun.assign l r σ = .ok o at h
    simp only [TRun.assign] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    obtain ⟨ref, href, h⟩ := tbind_ok_inv h
    obtain ⟨st, hst, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.withStorage (.write (inSet_sound hc (symL_sound hs ha l href)) (TRes.ofOpt_ok hst)), ha⟩
  | _, _, .delete l, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    change TRun.delete l σ = .ok o at h
    simp only [TRun.delete] at h
    obtain ⟨ref, href, h⟩ := tbind_ok_inv h
    obtain ⟨st, hst, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.withStorage (.delete (inSet_sound hc (symL_sound hs ha l href)) (TRes.ofOpt_ok hst)), ha⟩
  | _, _, .assignLocal i r, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨_, hf⟩ := check_some hf
    cases hf
    change TRun.assignLocal i r σ = .ok o at h
    simp only [TRun.assignLocal] at h
    obtain ⟨_, hv, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.same rfl rfl rfl rfl, ha.set i (valOf_sound hs ha r hv)⟩
  | _, _, .declLocal p _ init, α, β, hf, σ, hs, ha, o, h =>
    declLocal_sound hs ha p _ init hf h
  | _, _, .rebind i r, α, β, hf, σ, hs, ha, o, h =>
    rebind_sound hs ha i r hf h
  | _, _, .declStorage T _ init, α, β, hf, σ, hs, ha, o, h =>
    declStorage_sound hs ha T _ init hf h
  | _, _, .opAssign op _ _ l r, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨_, hf⟩ := check_some hf
    change TRun.opAssign op l r σ = .ok o at h
    simp only [TRun.opAssign] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    exact flowO_store hs ha op l hf h
  | _, _, .incDec op _ l, α, β, hf, σ, hs, ha, o, h => by
    change TRun.incDec op l σ = .ok o at h
    simp only [TRun.incDec] at h
    obtain ⟨⟨o', w⟩, hb, h⟩ := tbind_ok_inv h
    cases h
    exact flowO_bump hs ha op l hf hb
  | _, _, .assignIncDec i op _ l _, α, β, hf, σ, hs, ha, o, h =>
    assignIncDec_sound hs ha i op l hf h
  | _, _, .assignLocalPush i b, α, β, hf, σ, hs, ha, o, h =>
    assignLocalPush_sound hs ha i b hf h
  | _, _, .push b v _, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    exact push_sound hs ha b v hc h
  | _, _, .pop b, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    change TRun.pop b σ = .ok o at h
    simp only [TRun.pop] at h
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    obtain ⟨st, hst, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.withStorage (.pop (inSet_sound hc (symP_sound hs ha b hr)) (TRes.ofOpt_ok hst)), ha⟩
  | _, _, .pushOpAssign op _ _ b r, α, β, hf, σ, hs, ha, o, h =>
    pushOpAssign_sound hs ha op b r hf h
  | _, _, .pushIncDec op _ b, α, β, hf, σ, hs, ha, o, h =>
    pushIncDec_sound hs ha op b hf h
  | Γ, _, .ite c thn els, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨_, hf⟩ := check_some hf
    obtain ⟨β₁, h₁, hf⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨β₂, h₂, rfl⟩ := Option.map_eq_some_iff.1 hf
    change TRun.ite c thn.ext thn.runR els.ext els.runR σ = .ok o at h
    simp only [TRun.ite] at h
    obtain ⟨v, _, h⟩ := tbind_ok_inv h
    split at h
    · obtain ⟨o', h', rfl⟩ := tmap_ok_inv h
      obtain ⟨hk, hag⟩ := Prog.flow_sound thn h₁ hs ha h'
      exact ⟨hk.envR _, (hag.drop thn.ext).meetL Γ⟩
    · obtain ⟨o', h', rfl⟩ := tmap_ok_inv h
      obtain ⟨hk, hag⟩ := Prog.flow_sound els h₂ hs ha h'
      exact ⟨hk.envR _, (hag.drop els.ext).meetR Γ⟩
  | _, _, .require c, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨_, hf⟩ := check_some hf
    cases hf
    change TRun.require c σ = .ok o at h
    simp only [TRun.require] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    split at h
    · cases h; exact ⟨.same rfl rfl rfl rfl, ha⟩
    · cases h
  | _, _, .assert c, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨_, hf⟩ := check_some hf
    cases hf
    change TRun.assert c σ = .ok o at h
    simp only [TRun.assert] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    split at h
    · cases h; exact ⟨.same rfl rfl rfl rfl, ha⟩
    · cases h
  | _, _, .revert, _, _, _, _, _, _, _, h | _, _, .assumeFalse, _, _, _, _, _, _, _, h => by cases h
  | _, _, .call _ args ret body, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨hc, hf⟩ := check_some hf
    rw [Bool.and_eq_true] at hc
    obtain ⟨β', hb, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact call_sound hs ha args ret body hc.1 (Prog.flow_sound body hb) h
  | _, _, .callRec _ _ args ret body, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨hc, hf⟩ := check_some hf
    rw [Bool.and_eq_true] at hc
    obtain ⟨β', hb, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact call_sound hs ha args ret (body ()) hc.1 (Prog.flow_sound (body ()) hb) h
  | Γ, _, .loop _ c body, α, β, hf, σ, hs, ha, o, h =>
    loop_sound hs ha _ c body (Prog.flow_sound body) hf h
  | _, _, .block body, α, β, hf, σ, hs, ha, o, h => by
    obtain ⟨β', hb, rfl⟩ := Option.map_eq_some_iff.1 hf
    change (body.runR σ).map (fun o => ⟨o.st.drop body.ext, o.ext⟩) = .ok o at h
    obtain ⟨o', h', rfl⟩ := tmap_ok_inv h
    obtain ⟨hk, hag⟩ := Prog.flow_sound body hb hs ha h'
    exact ⟨hk.envR _, hag.drop body.ext⟩
  | _, _, .revertData ps, _, _, _, σ, _, _, o, h => by
    change TRun.revertData ps σ = .ok o at h
    unfold TRun.revertData at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
  | _, _, .transfer .., _, _, hf, _, _, _, _, _ | _, _, .send .., _, _, hf, _, _, _, _, _
  | _, _, .declMem .., _, _, hf, _, _, _, _, _ | _, _, .rebindMem .., _, _, hf, _, _, _, _, _
  | _, _, .assignFromMem .., _, _, hf, _, _, _, _, _
  | _, _, .assignMem .., _, _, hf, _, _, _, _, _
  | _, _, .deleteMem .., _, _, hf, _, _, _, _, _ | _, _, .assignNew .., _, _, hf, _, _, _, _, _
  | _, _, .tryCall .., _, _, hf, _, _, _, _, _ | _, _, .callReceiver .., _, _, hf, _, _, _, _, _
  | _, _, .callReceiverPush .., _, _, hf, _, _, _, _, _
  | _, _, .catchData .., _, _, hf, _, _, _, _, _ => by cases hf

/-- **A followed program is framed** by the locations `A`. -/
theorem Prog.flow_sound {A : List (Sym C ps)} {R : Option (List (Sym C ps))} :
    {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → {α : AbsEnv C ps Γ} → {β : AbsEnv C ps Γ'} →
    Prog.flow A R P α = some β → {σ : State C Γ} → {o : Out C σ.H Γ'} → Sync σ₀ σ →
    Agree σ₀ Γ α σ.env → Prog.run σ P = .ok o →
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ' β o.st.env
  | _, _, .nil, α, β, hf, σ, o, hs, ha, h => by
    cases hf; cases h; exact ⟨.same rfl rfl rfl rfl, ha⟩
  | _, _, .cons s P, α, β, hf, σ, o, hs, ha, h => by
    obtain ⟨γ, hg, hf⟩ := Option.bind_eq_some_iff.1 hf
    change TRun.seq s.runR P.runR σ = .ok o at h
    unfold TRun.seq at h
    split at h
    · rename_i o₁ h₁
      obtain ⟨o₂, h₂, rfl⟩ := tmap_ok_inv h
      obtain ⟨hk, hag⟩ := Stmt.flow_sound s hg hs ha h₁
      obtain ⟨hk', hag'⟩ := Prog.flow_sound P hf (hk.sync hs) hag h₂
      exact ⟨hk.trans hk', hag'⟩
    · cases h

end

/-- **A callee checked against `assignable A` leaves every other storage
location unchanged**: from any state `σ` of its parameters, entered as a call
enters it, a run that ends keeps every value apart from `A`, the length of
every array `A` does not cover, the ledger and the balance.  `function mint(…)
assignable balances[to], total;` keeps `balances[c]` for every `c != to`. -/
theorem assigns_sound {A : LocSet C ps} {rs Γf Γ Γ' : Ctx} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} (hc : assigns A body = true) (hm : ret.noMem = true)
    (σ : State C ps) {o : Out C (ret.enterT σ).st.H Γf}
    (h : Prog.run (ret.enterT σ).st body = .ok o) : Kept (A.shapes σ) σ o.st := by
  obtain ⟨β, hf⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨hk, hag⟩ := enterT_sound (σ₀ := σ) ret hm σ (A.shapes σ)
  exact hk.trans (Prog.flow_sound body hf (hk.sync ⟨rfl, rfl⟩) (hag (Agree.self σ)) h).1

end Solidity.CallFrames
