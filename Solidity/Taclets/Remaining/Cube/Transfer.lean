import Solidity.Taclets.Remaining.Cube.Run
import Solidity.Taclets.Remaining.Cube.Shift

/-!
# A term evaluated in its own memory

A term that reads and writes only the memory it makes, and has a value from
the empty heap, has it from every heap (`Tm.eval_noMem`), its identities
shifted by the objects already there (`Heap.Over`).  `Tm.elemMem` is the test
for such a term: it addresses memory by array elements, no struct member, and
neither hashes nor pushes a value.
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

end Solidity.Taclets.Cube
