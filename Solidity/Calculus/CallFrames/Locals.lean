import Solidity.Calculus.CallFrames.Check
import Solidity.Calculus.CallFrames.Frame
import Solidity.Semantics.RunFrame

/-!
# What the check knows of the locals is true

`Agree σ₀ Γ α e`: the locals `e` hold what the check says they do (`α`), read
where the callee is entered (`σ₀`).  The expressions of a body then name the
locations the check compares (`symP_sound`, `symL_sound`).  `Kept S σ τ` is the
frame of a state: its storage, the ledger and the balance.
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

end Solidity.CallFrames
