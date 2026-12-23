import Solidity.Taclets.Remaining.Cube.Run
import Solidity.Taclets.Remaining.Cube.Shift

/-!
# A leaf run in its own memory

A leaf that reads and writes only the memory it makes, and runs to `true` from
the empty heap, does so from every heap (`chk_noMem`), its identities shifted
by the objects already there (`Heap.Over`).  `Fml.elemMem` is the test for
such a leaf: it assigns locals, the storage and the memory only, addresses
memory by array elements, no struct member, and neither hashes nor pushes a
value.
-/

namespace Solidity.Taclets.Cube

open Solidity

variable {C : Contract} {Γ : Ctx} {n : Nat}

/-! ## What a sort's values are over -/

/-- One reading over the other: a memory by its heap, an identity or address
`n` on, any other value the same. -/
def SOver (n : Nat) {K H : HTy} : (s : Srt) → s.Den C K → s.Den C H → Prop
  | .val _, a, b => a = b
  | .path _, a, b => a = b
  | .st, a, b => a = b
  | .sv _, a, b => a = b
  | .ident _, a, b => (b : Nat) = n + (a : Nat)
  | .addr _, a, b => MAddrT.Over n a b
  | .mem, a, b => Heap.Over n (a : Grown K fun _ => Unit).heap (b : Grown H fun _ => Unit).heap
  | .mv T, a, b => MvT.Over n T a b
  | .sts _, a, b => a = b
  | .spath _ _, a, b => a = b
  | .kint, a, b => a = b

/-- Where the first returns, the second returns a value over it. -/
def OOver (n : Nat) {K H : HTy} (s : Srt) (x : Option (s.Den C K)) (y : Option (s.Den C H)) :
    Prop :=
  ∀ a, x = some a → ∃ b, y = some b ∧ SOver n s a b

/-- One local's bare value over the other. -/
def LOver (n : Nat) : (t : LTy) → t.VDen C → t.VDen C → Prop
  | .mem _, a, b => ∀ i, (a : Option Nat) = some i → (b : Option Nat) = some (n + i)
  | .val _, a, b => a = b
  | .alias _, a, b => a = b
  | .old, a, b => a = b
  | .oldNet, a, b => a = b
  | .kint, a, b => a = b

/-- One global part over the other. -/
structure GOver (n : Nat) (k g : State C []) : Prop where
  storage : g.storage = k.storage
  net : g.net = k.net
  selfBalance : g.selfBalance = k.selfBalance
  tx : g.tx = k.tx
  heap : Heap.Over n k.heap g.heap

/-- One state over the other. -/
structure StOver (n : Nat) (κ σ : State C Γ) : Prop where
  glob : GOver n κ.glob σ.glob
  loc : ∀ {t : LTy} (i : Idx Γ t), LOver n t (κ.getV i) (σ.getV i)

/-! ## Symbols -/

/-- No struct member of memory. -/
def _root_.Solidity.Op1.elemMem {a s : Srt} : Op1 C a s → Bool
  | .mfield _ => false
  | _ => true

/-- No hash. -/
def _root_.Solidity.Op2.elemMem {a b s : Srt} : Op2 C a b s → Bool
  | .hash _ => false
  | _ => true

/-- No push of a value, which reads it only where the array is not full. -/
def _root_.Solidity.Op3.elemMem {a b c s : Srt} : Op3 C a b c s → Bool
  | .push => false
  | _ => true

theorem Op0.over {k g : State C []} (hg : GOver n k g) {s : Srt} (o : Op0 C s) :
    OOver n s (o.eval k) (o.eval g) := by
  obtain ⟨hst, hnet, hsb, htx, hh⟩ := hg
  rw [Op0.eval_eq_evalM, Op0.eval_eq_evalM]
  intro a ha
  cases o with
  | memory => cases ha; exact ⟨_, rfl, hh⟩
  | storage => cases ha; exact ⟨_, rfl, hst.symm⟩
  | env e => cases ha; exact ⟨_, rfl, by cases e <;> simp only [SOver, State.envVal, hsb, htx]⟩
  | _ => cases ha; exact ⟨_, rfl, rfl⟩

theorem Op1.over {k g : State C []} (hg : GOver n k g) {a s : Srt} (o : Op1 C a s)
    (ho : o.elemMem = true) {x : Option (a.Den C k.H)} {y : Option (a.Den C g.H)}
    (hx : OOver n a x y) : OOver n s (o.eval k x) (o.eval g y) := by
  rw [Op1.eval_eq_evalM, Op1.eval_eq_evalM]
  cases x with
  | none => intro v hv; cases o <;> cases hv
  | some x =>
    obtain ⟨y, rfl, hxy⟩ := hx x rfl
    intro v hv
    cases o with
    | mfield => cases ho
    | alloc R h => cases hv; exact ⟨_, rfl, (SVal.over_copyStToM _ h hxy).2⟩
    | addM R h => cases hv; exact ⟨_, rfl, (SVal.over_copyStToM _ h hxy).1⟩
    | mval => cases hv; exact ⟨_, rfl, hxy⟩
    | ref => cases hv; exact ⟨_, rfl, hxy⟩
    | net => cases hxy; cases hv; exact ⟨_, rfl, by rw [hg.net]; rfl⟩
    | next => cases hxy; exact ⟨v, by rw [← hv]; simp only [Op1.evalM, hg.storage], rfl⟩
    | _ => cases hxy; exact ⟨v, hv, rfl⟩

theorem Op2.over {k g : State C []} (hg : GOver n k g) {a b s : Srt} (o : Op2 C a b s)
    (ho : o.elemMem = true) {x : Option (a.Den C k.H)} {x' : Option (a.Den C g.H)}
    {y : Option (b.Den C k.H)} {y' : Option (b.Den C g.H)}
    (hx : OOver n a x x') (hy : OOver n b y y') : OOver n s (o.eval k x y) (o.eval g x' y') := by
  rw [Op2.eval_eq_evalM, Op2.eval_eq_evalM]
  cases x with
  | none => intro v hv; cases o <;> cases hv
  | some x =>
    obtain ⟨x', rfl, hxx⟩ := hx x rfl
    cases y with
    | none =>
      intro v hv
      cases o with
      | binop op h =>
        cases hxx
        change binopT op h x none = some v at hv
        refine ⟨v, ?_, rfl⟩
        change binopT op h x y' = some v
        unfold binopT at hv ⊢
        split at hv
        · exact hv
        · cases hv
      | _ => cases hv
    | some y =>
      obtain ⟨y', rfl, hyy⟩ := hy y rfl
      intro v hv
      cases o with
      | hash => cases ho
      | read => exact Grown.over_readT hxx hyy hv
      | @mlen E =>
        obtain ⟨r, hr, hv⟩ := Option.bind_eq_some_iff.1 hv
        cases hv
        obtain ⟨s, hs, hid⟩ := Heap.Over.ofId? hxx hr
        cases hyy
        exact ⟨_, Option.bind_eq_some_iff.2 ⟨s, hs, rfl⟩, Heap.Over.lenU hxx hid⟩
      | «at» it =>
        cases hxx; cases hyy
        exact ⟨v, by rw [← hv]; simp only [Op2.evalM, hg.storage], rfl⟩
      | @copyMem R =>
        obtain ⟨r, hr, hv⟩ := Option.bind_eq_some_iff.1 hv
        cases hv
        obtain ⟨s, hs, hid⟩ := Heap.Over.ofId? hxx hr
        cases hyy
        exact ⟨_, Option.bind_eq_some_iff.2 ⟨s, hs, rfl⟩,
          MVal.over_copyMToSt (T := .ref R) hxx hid⟩
      | iread =>
        obtain ⟨r, hr, hv⟩ := Option.bind_eq_some_iff.1 hv
        cases hv
        obtain ⟨s, hs, hid⟩ := Grown.over_readT hxx hyy hr
        exact ⟨_, Option.bind_eq_some_iff.2 ⟨s, hs, rfl⟩, hid⟩
      | copy h => cases hyy; cases hv; exact ⟨_, rfl, (SVal.over_copyStToM y h hxx).2⟩
      | mat ar => cases hyy; cases hxx; cases hv; exact ⟨_, rfl, rfl⟩
      | copySt h => cases hyy; cases hv; exact ⟨_, rfl, (SVal.over_copyStToM y h hxx).1⟩
      | _ => cases hxx; cases hyy; exact ⟨v, hv, rfl⟩

theorem Op3.over {k g : State C []} {a b c s : Srt} (o : Op3 C a b c s)
    (ho : o.elemMem = true) {x : Option (a.Den C k.H)} {x' : Option (a.Den C g.H)}
    {y : Option (b.Den C k.H)} {y' : Option (b.Den C g.H)}
    {z : Option (c.Den C k.H)} {z' : Option (c.Den C g.H)}
    (hx : OOver n a x x') (hy : OOver n b y y') (hz : OOver n c z z') :
    OOver n s (o.eval k x y z) (o.eval g x' y' z') := by
  rw [Op3.eval_eq_evalM, Op3.eval_eq_evalM]
  cases x with
  | none => intro v hv; cases o <;> cases hv
  | some x =>
    obtain ⟨x', rfl, hxx⟩ := hx x rfl
    intro v hv
    cases o with
    | push => cases ho
    | ite =>
      cases hxx
      change cond x y z = some v at hv
      show ∃ b, cond x y' z' = some b ∧ _
      cases x with
      | true => exact hy v hv
      | false => exact hz v hv
    | write =>
      cases y with
      | none => cases hv
      | some y =>
        obtain ⟨y', rfl, hyy⟩ := hy y rfl
        cases z with
        | none => cases hv
        | some z =>
          obtain ⟨z', rfl, hzz⟩ := hz z rfl
          exact Grown.over_writeT hxx hyy hzz hv
    | _ =>
      cases y with
      | none => cases hv
      | some y =>
        obtain ⟨y', rfl, hyy⟩ := hy y rfl
        cases z with
        | none => cases hv
        | some z =>
          obtain ⟨z', rfl, hzz⟩ := hz z rfl
          cases hxx; cases hyy; cases hzz
          exact ⟨v, hv, rfl⟩

/-! ## Terms -/

/-- Memory addressed by elements, and none hashed. -/
def _root_.Solidity.Tm.elemMem : {s : Srt} → Tm C Γ s → Bool
  | _, .app1 o x => o.elemMem && x.elemMem
  | _, .app2 o x y => o.elemMem && x.elemMem && y.elemMem
  | _, .app3 o x y z => o.elemMem && x.elemMem && y.elemMem && z.elemMem
  | _, .netOf _ a => a.elemMem
  | _, _ => true

theorem Tm.over {κ σ : State C Γ} (h : StOver n κ σ) : {s : Srt} → (t : Tm C Γ s) →
    t.elemMem = true → OOver n s (t.eval κ) (t.eval σ)
  | _, .pvV i, _ => fun a ha => by cases ha; exact ⟨_, rfl, h.loc i⟩
  | _, .pvP i, _ => fun a ha => by
    have e : TEnv.get i κ.env = TEnv.get i σ.env := h.loc i
    exact ⟨a, by rw [← ha]; exact e.symm, rfl⟩
  | _, .pvS i, _ => fun a ha => by cases ha; exact ⟨_, rfl, h.loc i⟩
  | _, .pvZ i, _ => fun a ha => by cases ha; exact ⟨_, rfl, h.loc i⟩
  | _, .pvI i, _ => fun a ha => ⟨_, h.loc i a ha, rfl⟩
  | _, .netOf i a, ht => fun v hv => by
    have e : TEnv.get i κ.env = TEnv.get i σ.env := h.loc i
    rw [Tm.eval_eq_evalM] at hv ⊢
    obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.1 hv
    rw [← Tm.eval_eq_evalM] at hw
    obtain ⟨w', hw', e'⟩ := Tm.over h a ht w hw
    cases e'
    refine ⟨v, Option.bind_eq_some_iff.2 ⟨w, by rw [← Tm.eval_eq_evalM]; exact hw', ?_⟩, rfl⟩
    rw [← hv, e]
  | _, .app0 o, _ => Op0.over h.glob o
  | _, .app1 o x, ht => by
    simp only [Tm.elemMem, Bool.and_eq_true] at ht
    exact Op1.over h.glob o ht.1 (Tm.over h x ht.2)
  | _, .app2 o x y, ht => by
    simp only [Tm.elemMem, Bool.and_eq_true] at ht
    exact Op2.over h.glob o ht.1.1 (Tm.over h x ht.1.2) (Tm.over h y ht.2)
  | _, .app3 o x y z, ht => by
    simp only [Tm.elemMem, Bool.and_eq_true] at ht
    exact Op3.over o ht.1.1.1 (Tm.over h x ht.1.1.2) (Tm.over h y ht.1.2) (Tm.over h z ht.2)

/-! ## Updates and leaves -/

/-- A right-hand side whose terms pass `Tm.elemMem`. -/
def _root_.Solidity.Rhs.elemMem : {t : LTy} → Rhs C Γ t → Bool
  | _, .val t => t.elemMem
  | _, .path t => t.elemMem
  | _, .mref t => t.elemMem
  | _, .store t => t.elemMem
  | _, .zint t => t.elemMem
  | _, _ => true

theorem Rhs.over {κ σ : State C Γ} (h : StOver n κ σ) {t : LTy} (r : Rhs C Γ t)
    (hr : r.elemMem = true) {v : t.VDen C} (hv : r.eval κ = some v) :
    ∃ w, r.eval σ = some w ∧ LOver n t v w := by
  cases r with
  | val t => exact Tm.over h t hr v hv
  | zint t => exact Tm.over h t hr v hv
  | unset => cases hv; exact ⟨_, rfl, rfl⟩
  | saveNet => cases hv; exact ⟨_, rfl, h.glob.net.symm⟩
  | saveNetMt => cases hv; exact ⟨_, rfl, rfl⟩
  | path t =>
    obtain ⟨a, ha, hv⟩ := Option.bind_eq_some_iff.1 hv
    cases hv
    obtain ⟨b, hb, e⟩ := Tm.over h t hr _ ha
    cases e
    exact ⟨_, Option.bind_eq_some_iff.2 ⟨_, hb, rfl⟩, rfl⟩
  | store t =>
    obtain ⟨a, ha, hv⟩ := Option.bind_eq_some_iff.1 hv
    cases hv
    obtain ⟨b, hb, e⟩ := Tm.over h t hr _ ha
    cases e
    exact ⟨_, Option.bind_eq_some_iff.2 ⟨_, hb, rfl⟩, rfl⟩
  | mref t =>
    obtain ⟨a, ha, hv⟩ := Option.bind_eq_some_iff.1 hv
    cases hv
    obtain ⟨b, hb, e⟩ := Tm.over h t hr _ ha
    refine ⟨_, Option.bind_eq_some_iff.2 ⟨b, hb, rfl⟩, fun i hi => ?_⟩
    cases hi
    exact congrArg some e

/-- An assignment to a local, the storage or the memory whose terms pass. -/
def _root_.Solidity.UpdElem.elemMem {Δ : Ctx} : UpdElem C Γ Δ → Bool
  | .local _ r => r.elemMem
  | .storage t => t.elemMem
  | .memory t => t.elemMem
  | _ => false

/-- An update of those. -/
def _root_.Solidity.Upd.elemMem : {Δ : Ctx} → Upd C Γ Δ → Bool
  | _, .nil => true
  | _, .snoc U e => U.elemMem && e.elemMem
  | _, .decl U _ r => U.elemMem && r.elemMem
  | _, .pop U _ => U.elemMem
  | _, .drop U _ => U.elemMem

/-- What an update leaves in one state over what it leaves in the other. -/
def AOver (n : Nat) {K H : HTy} {Δ : Ctx} (p : GlobT C K × LocsV C Δ)
    (q : GlobT C H × LocsV C Δ) : Prop :=
  GOver n p.1.1 q.1.1 ∧ ∀ (t : LTy) (i : Idx Δ t), LOver n t (p.2 t i) (q.2 t i)

theorem UpdElem.over {κ σ : State C Γ} (h : StOver n κ σ) {Δ : Ctx} (e : UpdElem C Γ Δ)
    (he : e.elemMem = true) {p p' : GlobT C κ.H × LocsV C Δ} {q : GlobT C σ.H × LocsV C Δ}
    (hpq : AOver n p q) (hp : e.applyV κ p.1 p.2 = some p') :
    ∃ q', e.applyV σ q.1 q.2 = some q' ∧ AOver n p' q' := by
  rw [UpdElem.applyV_eq_applyVM] at hp
  simp only [UpdElem.applyV_eq_applyVM]
  obtain ⟨⟨hst, hnet, hsb, htx, hh⟩, hl⟩ := hpq
  cases e with
  | «local» i r =>
    obtain ⟨v, hv, hp⟩ := Option.bind_eq_some_iff.1 hp
    cases hp
    obtain ⟨w, hw, hvw⟩ := Rhs.over h r he hv
    refine ⟨_, Option.bind_eq_some_iff.2 ⟨w, hw, rfl⟩, ⟨hst, hnet, hsb, htx, hh⟩, fun u j => ?_⟩
    by_cases hij : i.toNat = j.toNat
    · obtain rfl := Idx.ty_eq_of_toNat hij
      obtain rfl := Idx.toNat_inj i j hij
      show LOver n _ (p.2.set i v _ i) (q.2.set i w _ i)
      rw [LocsV.set_same, LocsV.set_same]
      exact hvw
    · show LOver n _ (p.2.set i v _ j) (q.2.set i w _ j)
      rw [LocsV.set_ne _ i j hij, LocsV.set_ne _ i j hij]
      exact hl u j
  | storage t =>
    obtain ⟨g, hg, hp⟩ := Option.bind_eq_some_iff.1 hp
    cases hp
    obtain ⟨v, hv, hg⟩ := Option.bind_eq_some_iff.1 hg
    cases hg
    obtain ⟨w, hw, hvw⟩ := Tm.over h t he v hv
    cases hvw
    exact ⟨_, Option.bind_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨v, hw, rfl⟩, rfl⟩,
      ⟨rfl, hnet, hsb, htx, hh⟩, hl⟩
  | memory t =>
    obtain ⟨g, hg, hp⟩ := Option.bind_eq_some_iff.1 hp
    cases hp
    obtain ⟨v, hv, hg⟩ := Option.bind_eq_some_iff.1 hg
    cases hg
    obtain ⟨w, hw, hvw⟩ := Tm.over h t he v hv
    exact ⟨_, Option.bind_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨w, hw, rfl⟩, rfl⟩,
      ⟨hst, hnet, hsb, htx, hvw⟩, hl⟩
  | _ => cases he

theorem Upd.over {κ σ : State C Γ} (h : StOver n κ σ) : {Δ : Ctx} → (U : Upd C Γ Δ) →
    U.elemMem = true → {p : GlobT C κ.H × LocsV C Δ} → U.applyV κ = some p →
    ∃ q, U.applyV σ = some q ∧ AOver n p q
  | _, .nil, _, _, hp => by cases hp; exact ⟨_, rfl, h.glob, fun _ i => h.loc i⟩
  | _, .snoc U e, hU, _, hp => by
    simp only [Upd.elemMem, Bool.and_eq_true] at hU
    obtain ⟨p₁, h₁, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨q₁, hq₁, ho⟩ := Upd.over h U hU.1 h₁
    obtain ⟨q, hq, ho⟩ := UpdElem.over h e hU.2 ho hp
    exact ⟨q, Option.bind_eq_some_iff.2 ⟨q₁, hq₁, hq⟩, ho⟩
  | _, .decl U _ r, hU, _, hp => by
    simp only [Upd.elemMem, Bool.and_eq_true] at hU
    obtain ⟨p₁, h₁, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨v, hv, hp⟩ := Option.bind_eq_some_iff.1 hp
    cases hp
    obtain ⟨q₁, hq₁, ho⟩ := Upd.over h U hU.1 h₁
    obtain ⟨w, hw, hvw⟩ := Rhs.over h r hU.2 hv
    refine ⟨_, Option.bind_eq_some_iff.2 ⟨q₁, hq₁, Option.bind_eq_some_iff.2 ⟨w, hw, rfl⟩⟩,
      ho.1, fun t i => ?_⟩
    cases i with
    | here => exact hvw
    | there i => exact ho.2 t i
  | _, .pop U hx, hU, _, hp => by
    obtain ⟨p₁, h₁, hp⟩ := Option.bind_eq_some_iff.1 hp
    cases hp
    obtain ⟨q₁, hq₁, ho⟩ := Upd.over h U hU h₁
    exact ⟨_, Option.bind_eq_some_iff.2 ⟨q₁, hq₁, rfl⟩, ho.1, fun t i => ho.2 t (i.ext hx)⟩
  | _, .drop U hx, hU, _, hp => by
    obtain ⟨p₁, h₁, hp⟩ := Option.bind_eq_some_iff.1 hp
    cases hp
    obtain ⟨q₁, hq₁, ho⟩ := Upd.over h U hU h₁
    exact ⟨_, Option.bind_eq_some_iff.2 ⟨q₁, hq₁, rfl⟩, ho.1, fun t i => ho.2 t (i.wk hx)⟩

/-- A bare value typed again keeps the relation. -/
theorem LOver.ofV {k g : State C []} (hg : GOver n k g) {t : LTy} {a b : t.VDen C}
    (h : LOver n t a b) :
    LOver n t (LTy.VDen.ofT t (ofV k.H t a)) (LTy.VDen.ofT t (ofV g.H t b)) := by
  cases t with
  | mem R =>
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hi
    obtain ⟨j, hj, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨s, hs, hid⟩ := hg.heap.ofId? hr
    exact Option.map_eq_some_iff.2 ⟨s, Option.bind_eq_some_iff.2 ⟨n + j, h j hj, hs⟩, hid⟩
  | _ => exact h

theorem getV_land {Δ : Ctx} (g : State C []) (ℓ : LocsV C Δ) {t : LTy} (i : Idx Δ t) :
    (land g ℓ).getV i = LTy.VDen.ofT t (ofV g.H t (ℓ t i)) := by
  show LTy.VDen.ofT t (TEnv.get i (envOf g.H Δ ℓ)) = _
  induction i with
  | here => rfl
  | there i ih => exact ih _

theorem StOver.land {Δ : Ctx} {k g : State C []} {ℓ ℓ' : LocsV C Δ} (hg : GOver n k g)
    (hl : ∀ (t : LTy) (i : Idx Δ t), LOver n t (ℓ t i) (ℓ' t i)) :
    StOver n (land k ℓ) (land g ℓ') :=
  ⟨hg, fun i => by rw [getV_land, getV_land]; exact (hl _ i).ofV hg⟩

/-- A leaf whose updates and last equation pass. -/
def _root_.Solidity.Fml.elemMem : {Γ : Ctx} → Fml C Γ → Bool
  | _, .tt => true
  | _, .eq a b => a.elemMem && b.elemMem
  | _, .imp _ ψ => ψ.elemMem
  | _, .upd _ U φ => U.elemMem && φ.elemMem
  | _, .bind _ _ _ φ => φ.elemMem
  | _, _ => false

theorem chk_over {Γ : Ctx} (φ : Fml C Γ) : φ.elemMem = true → {κ σ : State C Γ} →
    StOver n κ σ → {ω ω' : Vals C} → (∀ k t, LOver n t (ω k t) (ω' k t)) →
    chk φ κ ω = true → chk φ σ ω' = true := by
  induction φ with
  | tt => exact fun _ _ _ _ _ _ _ _ => rfl
  | eq a b =>
    intro hφ κ σ h ω ω' _ hc
    simp only [Fml.elemMem, Bool.and_eq_true] at hφ
    change eqB (a.eval κ) (b.eval κ) = true at hc
    show eqB (a.eval σ) (b.eval σ) = true
    cases ha : a.eval κ with
    | none => rw [ha] at hc; cases hc
    | some x =>
      cases hb : b.eval κ with
      | none => rw [ha, hb] at hc; cases hc
      | some y =>
        obtain ⟨x', hx, ex⟩ := Tm.over h a hφ.1 x ha
        obtain ⟨y', hy, ey⟩ := Tm.over h b hφ.2 y hb
        cases ex
        cases ey
        rw [hx, hy]
        rw [ha, hb] at hc
        exact hc
  | imp _ ψ _ ih => exact fun hφ _ _ h _ _ hω hc => ih hφ h hω hc
  | upd m U φ ih =>
    intro hφ κ σ h ω ω' hω hc
    simp only [Fml.elemMem, Bool.and_eq_true] at hφ
    change ((U.applyV κ).map fun q => chk φ (land q.1.1 q.2) ω).getD false = true at hc
    show ((U.applyV σ).map fun q => chk φ (land q.1.1 q.2) ω').getD false = true
    cases hp : U.applyV κ with
    | none => rw [hp] at hc; cases hc
    | some p =>
      obtain ⟨q, hq, ho⟩ := Upd.over h U hφ.1 hp
      rw [hp] at hc
      rw [hq]
      exact ih hφ.2 (.land ho.1 ho.2) hω hc
  | bind m x t φ ih =>
    intro hφ κ σ h ω ω' hω hc
    refine ih hφ (κ := κ.push (ofV κ.H t (ω 0 t))) (σ := σ.push (ofV σ.H t (ω' 0 t)))
      ⟨h.glob, fun i => ?_⟩ (fun k => hω (k + 1)) hc
    cases i with
    | here => exact LOver.ofV (k := κ.glob) (g := σ.glob) h.glob (hω 0 t)
    | there i => exact h.loc i
  | _ => intro hφ; cases hφ

/-! ## From no memory -/

/-- The state with no memory. -/
def noMem (σ : State C []) : State C [] :=
  ⟨σ.storage, [], Heap.empty, (), σ.net, σ.selfBalance, σ.tx⟩

theorem StOver.noMem (σ : State C []) : StOver σ.H.length (noMem σ) σ :=
  ⟨⟨rfl, rfl, rfl, rfl, .empty σ.heap⟩, fun i => by cases i⟩

/-- **A word a term has with no memory, it has in any.** -/
theorem Tm.eval_noMem {p : PrimTy} (t : Tm C [] (.val p)) (ht : t.elemMem = true)
    (σ : State C []) {v : p.Denote} (h : t.eval (Cube.noMem σ) = some v) : t.eval σ = some v := by
  obtain ⟨w, hw, e⟩ := Tm.over (.noMem σ) t ht v h
  cases e
  exact hw

/-- The values, each memory local unset. -/
def Vals.unset (ω : Vals C) : Vals C := fun k t =>
  match t with
  | .mem _ => none
  | .val p => ω k (.val p)
  | .alias R => ω k (.alias R)
  | .old => ω k .old
  | .oldNet => ω k .oldNet
  | .kint => ω k .kint

/-- **A leaf that runs to `true` with no memory does so over any.** -/
theorem chk_noMem (φ : Fml C []) (hφ : φ.elemMem = true) (σ : State C []) (ω : Vals C)
    (h : chk φ (Cube.noMem σ) ω.unset = true) : chk φ σ ω = true := by
  refine chk_over φ hφ (.noMem σ) (fun k t => ?_) h
  cases t with
  | mem R => intro i hi; cases hi
  | _ => rfl

end Solidity.Taclets.Cube
