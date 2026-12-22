import Solidity.Calculus.SpecCollections.Views

/-!
# Runs that end

`Ends s P Q`: the step `P` ends from `s`, in a state `Q` holds of.  One rule for
each statement of the examples; the loop rule takes an invariant and a measure,
so a run that ends does so under both modalities.
-/

namespace Solidity.Examples.SpecCollections

open Solidity.SpecCollections

variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {s : State C Γ}

/-- `P` ends from `s`, in a state `Q` holds of. -/
def Ends (s : State C Γ) (P : TStep C Γ Γ₁) (Q : State C Γ₁ → Prop) : Prop :=
  ∃ o, P s = .ok o ∧ Q o.st

/-- A run that ends satisfies both modalities. -/
theorem Ends.modal {P : Prog C Γ Γ₁} {Q : State C Γ₁ → Prop} (h : Ends s P.runC Q)
    (m : Modality) : m.afterRunTR (fun o => Q o.st) (Prog.run s P) := by
  obtain ⟨o, h, hq⟩ := h
  have e : Prog.run s P = .ok o := by unfold Prog.run; rw [Prog.runR_eq]; exact h
  rw [e]
  exact ⟨hq, fun h => (nomatch h)⟩

theorem Ends.sat {Δ : List CSrt} {P : Prog C Γ Γ₁} {φ : CFml C Γ₁ Δ} {ρ : CEnv Δ}
    (h : Ends s P.runC fun t => φ.sat t ρ) (m : Modality) : (CFml.modal m P φ).sat s ρ := h.modal m

theorem Ends.mono {P : TStep C Γ Γ₁} {Q R : State C Γ₁ → Prop} (h : Ends s P Q)
    (hq : ∀ t, Q t → R t) : Ends s P R := let ⟨o, e, h⟩ := h; ⟨o, e, hq _ h⟩

theorem Ends.nil {Q : State C Γ → Prop} (h : Q s) : Ends s TRun.nil Q := ⟨_, rfl, h⟩

theorem Ends.seq {P : TStep C Γ Γ₁} {P' : TStep C Γ₁ Γ₂} {Q : State C Γ₂ → Prop}
    (h : Ends s P fun t => Ends t P' Q) : Ends s (TRun.seq P P') Q := by
  obtain ⟨o, e, o', e', h⟩ := h
  refine ⟨⟨o'.st, o.ext.trans o'.ext⟩, ?_, h⟩
  unfold TRun.seq
  rw [e]
  show (P' o.st).map _ = _
  rw [e']; rfl

theorem Ends.declLocal {p : PrimTy} {e : Val C Γ p} {v : p.Denote}
    {Q : State C (.val p :: Γ) → Prop} (he : e.evalT s = .ok v) (h : Q (s.push (t := .val p) v)) :
    Ends s (TRun.declLocal p (some e)) Q := by
  refine ⟨⟨s.push (t := .val p) v, List.prefix_refl _⟩, ?_, h⟩
  show (e.evalT s >>= fun v => _) = _
  rw [he]; rfl

theorem Ends.ite {c : Val C Γ .bool} {b : Bool} {h₁ : Ext Γ Γ₁} {h₂ : Ext Γ Γ₂}
    {P : TStep C Γ Γ₁} {P' : TStep C Γ Γ₂} {Q : State C Γ → Prop} (hc : c.evalT s = .ok b)
    (h : if b then Ends s P (fun t => Q (t.drop h₁)) else Ends s P' (fun t => Q (t.drop h₂))) :
    Ends s (TRun.ite c h₁ P h₂ P') Q := by
  unfold Ends TRun.ite
  rw [hc]
  cases b with
  | true =>
    obtain ⟨o, e, h⟩ := h
    exact ⟨_, congrArg (Except.map _) e, h⟩
  | false =>
    obtain ⟨o, e, h⟩ := h
    exact ⟨_, congrArg (Except.map _) e, h⟩

/-- A loop that keeps an invariant and decreases a measure ends, with the
invariant and its condition false. -/
theorem run_variant {α : Type} {body : α → TRes α} {c : α → TRes Bool} {P Q : α → Prop}
    (μ : α → Nat) (hstep : ∀ a, P a → (c a = .ok false ∧ Q a) ∨
      (c a = .ok true ∧ ∃ b, body a = .ok b ∧ P b ∧ μ b < μ a)) :
    ∀ a, P a → ∃ b, TLoop.run body c a = .ok b ∧ Q b := by
  have key : ∀ (k : Nat) a, μ a < k → P a → ∃ n b, TLoop.iterN body c n a = .inr (.ok b) ∧ Q b := by
    intro k
    induction k with
    | zero => intro a h; exact absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro a hk ha
      rcases hstep a ha with ⟨hc, hq⟩ | ⟨hc, b, hb, hp, hlt⟩
      · refine ⟨1, a, ?_, hq⟩
        simp only [TLoop.iterN, TLoop.step, hc]
      · obtain ⟨n, b', h, hq⟩ := ih b (by omega) hp
        refine ⟨n + 1, b', ?_, hq⟩
        simp only [TLoop.iterN, TLoop.step, hc, hb, h]
  intro a ha
  obtain ⟨n, b, h, hq⟩ := key _ a (Nat.lt_succ_self _) ha
  exact ⟨b, TLoop.run_of_iterN h, hq⟩

theorem Ends.loop {c : Val C Γ .bool} {hx : Ext Γ Γ₁} {body : TStep C Γ Γ₁}
    (P : State C Γ → Prop) (μ : State C Γ → Nat) {Q : State C Γ → Prop} (h0 : P s)
    (h : ∀ t, P t → (c.evalT t = .ok (false : Bool) ∧ Q t) ∨ (c.evalT t = .ok (true : Bool) ∧
      Ends t body fun u => P (u.drop hx) ∧ μ (u.drop hx) < μ t)) :
    Ends s (TRun.loop c hx body) Q := by
  refine run_variant (P := fun a : Out C s.H Γ => P a.st) (Q := fun a => Q a.st)
    (μ := fun a => μ a.st) (fun a ha => ?_) ⟨s, List.prefix_refl _⟩ h0
  rcases h a.st ha with ⟨hc, hq⟩ | ⟨hc, o, e, hp, hlt⟩
  · exact .inl ⟨hc, hq⟩
  · exact .inr ⟨hc, _, congrArg (Except.map _) e, hp, hlt⟩

/-! ## Memory words -/

/-- Values of a `uint[]`. -/
abbrev U := PrimTy.uint.Denote
abbrev Words : RefTy := .array (.prim .uint)

/-- The memory local `m` is the array `k`, of the words `l`. -/
def Holds (s : State C Γ) (m : Idx Γ (.mem Words)) (k : Nat) (l : List U) : Prop :=
  ∃ o : HRef s.H Words, TEnv.get m s.env = some o ∧ o.id = k ∧
    MObj.elems .dyn (s.heap.get o) = l

theorem holds_iff {m : Idx Γ (.mem Words)} {l : List U} {Δ : List CSrt} {ρ : CEnv Δ} :
    (dl{cterm memory2seq[.dyn](.app0 .memory, .pvI m)}).eval ρ s = some l ↔
      ∃ k, Holds s m k l := by
  refine eval_memSeq.trans ?_
  constructor
  · rintro ⟨_, hg, id, hid, h⟩
    cases hg
    obtain ⟨o', ho', e⟩ := Option.map_eq_some_iff.1
      (show (TEnv.get m s.env : Option (HRef s.H Words)).map HRef.id = some id from hid)
    subst e
    have h : memSeqV .dyn s.heap o'.id = some l := h
    obtain ⟨o, ho, h⟩ := memSeqV_eq.1 h
    cases (HRef.ofId?_self o').symm.trans ho
    exact ⟨_, _, ho', rfl, h⟩
  · rintro ⟨_, o, ho, rfl, rfl⟩
    exact ⟨_, rfl, o.id, congrArg (Option.map _) ho, memSeqV_eq.2 ⟨o, HRef.ofId?_self o, rfl⟩⟩

theorem Holds.length_lt {m : Idx Γ (.mem Words)} {k : Nat} {l : List U} (h : Holds s m k l) :
    l.length < 2 ^ 256 := by
  obtain ⟨o, _, _, rfl⟩ := h
  exact s.heap.len_dyn_lt o

section Eval

theorem ofInt_pos {n : Int} (h : PrimTy.uint.inRange n = true) :
    PrimTy.uint.ofInt? n = some (⟨n, h⟩ : U) := by
  show (if h : PrimTy.uint.inRange n = true then some (⟨n, h⟩ : U) else none) = _
  exact dif_pos h

variable {m : Idx Γ (.mem Words)} {k : Nat} {l : List U}

theorem eval_mlen {hm hp} (h : Holds s m k l) :
    ∃ n : U, (Val.mlen (C := C) (MPath.var m hm) hp).evalT s = .ok n ∧ n.1 = l.length := by
  obtain ⟨o, ho, hk, rfl⟩ := h
  refine ⟨s.heap.lenU o, ?_, rfl⟩
  simp only [Val.evalT, MPath.mvalT, ho]; rfl

theorem eval_elem {hm} {i : Simple C Γ .uint} {x : U} (h : Holds s m k l)
    (hx : l[(i.evalT s).1.toNat]? = some x) :
    (Val.readMem (MLoc.index .dyn (MPath.var m hm) (.simple i))).evalT s = .ok x := by
  obtain ⟨o, ho, hk, rfl⟩ := h
  simp only [Val.evalT, MLoc.addrT, MPath.mvalT, ho]
  exact congrArg TRes.ofOpt hx

theorem eval_lt {ha hr} {a b : Val C Γ .uint} {x y : U} (hx : a.evalT s = .ok x)
    (hy : b.evalT s = .ok y) :
    (Val.binop .lt ha hr a b : Val C Γ .bool).evalT s = .ok (decide (x.1 < y.1) : Bool) := by
  simp only [Val.evalT, hx, hy]; rfl

theorem eval_addOne {ha hr} {a b : Val C Γ .uint} {x y : U} (hx : a.evalT s = .ok x)
    (hy : b.evalT s = .ok y) (hb : x.1 + y.1 < 2 ^ 256) : ∃ z : U,
    (Val.binop .add ha hr a b : Val C Γ .uint).evalT s = .ok z ∧ z.1 = x.1 + y.1 := by
  have h0 := PrimTy.uint_nonneg x
  have h1 := PrimTy.uint_nonneg y
  have hr' : PrimTy.uint.inRange (x.1 + y.1) = true := by
    simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  refine ⟨⟨x.1 + y.1, hr'⟩, ?_, rfl⟩
  simp only [Val.evalT, hx, hy]
  exact congrArg TRes.ofOpt (ofInt_pos hr')

/-- An element written. -/
theorem Ends.assignElem {hm} {i : Simple C Γ .uint} {v : Val C Γ .uint} {x : U}
    {Q : State C Γ → Prop} (h : Holds s m k l) (hi : (i.evalT s).1.toNat < l.length)
    (hv : v.evalT s = .ok x)
    (hq : ∀ hp : Heap s.H, Holds (s.withHeap hp) m k (l.set (i.evalT s).1.toNat x) →
      Q (s.withHeap hp)) :
    Ends s (TRun.assignMem (MLoc.index .dyn (MPath.var m hm) (.simple i)) (.val v)) Q := by
  obtain ⟨o, ho, hk, rfl⟩ := h
  refine ⟨⟨s.withHeap (s.heap.set o (MObj.setElem .dyn (s.heap.get o)
    (i.evalT s).1.toNat x)), List.prefix_refl _⟩,
    ?_, hq _ ⟨o, ho, hk, ?_⟩⟩
  · unfold TRun.assignMem
    simp only [MSrc.mvalT, hv, MLoc.addrT, MPath.mvalT, ho, Val.evalT]
    show (TRes.ofOpt (s.heap.setIndex o .dyn (i.evalT s) x) >>= _) = _
    unfold Heap.setIndex
    rw [if_pos hi]; rfl
  · show MObj.elems _ ((s.heap.set o _).get o) = _
    rw [Heap.get_set_same, MObj.elems_setElem]

/-- `x++` on a local below the bound. -/
theorem Ends.incLocal {i : Idx Γ (.val .uint)} {Q : State C Γ → Prop}
    (hb : (TEnv.get i s.env : U).1 + 1 < 2 ^ 256)
    (h : ∀ n : U, n.1 = (TEnv.get i s.env : U).1 + 1 → Q (s.setLocal i n)) :
    Ends s (TRun.incDec .postInc (.local i)) Q := by
  have h0 := PrimTy.uint_nonneg (TEnv.get i s.env)
  have hr : PrimTy.uint.inRange ((TEnv.get i s.env : U).1 + 1) = true := by
    simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  refine ⟨⟨s.setLocal i ⟨_, hr⟩, List.prefix_refl _⟩, ?_, h ⟨_, hr⟩ rfl⟩
  have e : bumpT .postInc .uint (TEnv.get i s.env : U).1 = some ⟨_, hr⟩ := ofInt_pos hr
  show ((TRes.ofOpt (bumpT .postInc .uint (TEnv.get i s.env : U).1) >>= _) >>= _) = _
  rw [e]; rfl

/-- `T memory x = m;`: an alias of the same array. -/
theorem Ends.declAlias {hm hm'} {Q : State C (.mem Words :: Γ) → Prop} (h : Holds s m k l)
    (hq : ∀ t : State C (.mem Words :: Γ), Holds t .here k l → Holds t (.there m) k l → Q t) :
    Ends s (TRun.declMem Words (some (.alias (.var m hm))) hm') Q := by
  obtain ⟨o, ho, hk, hl⟩ := h
  refine ⟨⟨s.push (t := .mem Words) (some o), List.prefix_refl _⟩, ?_,
    hq _ ⟨o, rfl, hk, hl⟩ ⟨o, ho, hk, hl⟩⟩
  unfold TRun.declMem
  simp only [MRhs.evalT, MPath.mvalT, ho]; rfl

/-- A call `f(m)` that returns nothing: a caller's local `m'` that is the array `k`
reads what the body leaves in it. -/
theorem Ends.callWords {hm x} {m' : Idx Γ (.mem Words)} {hb : Ext [.mem Words] Γ₁}
    {body : TStep C [.mem Words] Γ₁} {R : List U → Prop} (h : Holds s m k l)
    (h' : Holds s m' k l) (hbody : ∀ t : State C [.mem Words], Holds t .here k l →
      Ends t body fun u => ∃ l', Holds (u.drop hb) .here k l' ∧ R l') :
    Ends s (TRun.call (Args.nil.snocMemory Words x (.var m hm)) (.rets .nil) hb body)
      fun u => ∃ l', Holds u m' k l' ∧ R l' := by
  obtain ⟨o, ho, hk, hl⟩ := h
  obtain ⟨o₁, ho₁, hk₁, _⟩ := h'
  obtain ⟨u, hu, l', ⟨o', ho', hk', hl'⟩, hr⟩ :=
    hbody (s.withEnv ((some o, ()) : TEnv C s.H [.mem Words])) ⟨o, rfl, hk, hl⟩
  have hx : s.H <+: u.st.H := u.ext
  refine ⟨⟨u.st.withEnv (TEnv.wk hx Γ s.env), hx⟩, ?_, l', ⟨o₁.wk hx, ?_, hk₁, ?_⟩, hr⟩
  · unfold TRun.call
    have ha : (Args.nil.snocMemory Words x (.var m hm) : Args C Γ _).evalT s =
        .ok ((some o, ()) : TEnv C s.H [.mem Words]) := by
      simp only [Args.evalT, MPath.mvalT, ho]; rfl
    rw [ha]
    show (body (s.withEnv ((some o, ()) : TEnv C s.H [.mem Words])) >>= _) = _
    rw [hu]; rfl
  · show TEnv.get m' (TEnv.wk hx Γ s.env) = _
    rw [TEnv.get_wk, ho₁]; rfl
  · have e : o₁.wk hx = o' := by
      have h₁ := HRef.ofId?_self (o₁.wk hx)
      have h₂ := HRef.ofId?_self o'
      rw [show (o₁.wk hx).id = o'.id from hk₁.trans hk'.symm] at h₁
      exact Option.some.inj (h₁.symm.trans h₂)
    show MObj.elems .dyn (u.st.heap.get (o₁.wk hx)) = l'
    rw [e]; exact hl'

end Eval

end Solidity.Examples.SpecCollections
