import Solidity.Calculus.LoopFrames.Rule
import Solidity.Calculus.ProvesSound

/-!
# Facts a frame keeps

A condition that reads nothing in the frame of a loop needs no place in the
loop's invariant: it holds at every head because it held at the first
(`Val.kept`, `keptFact`).  With

`while (i < n) { bank.balances[i] = 0; i++; }`

`bank.total == t` is kept, as `bank.total` is apart from `bank.balances[*]`;
`bank.balances[0] == 0` is not.

So the rules get premises in the formulas of the calculus
(`loopFrameBox_kept`, `loopFrameDiamond_kept`): the root anonymisation
`{anon(xs)} {storage := anon(storage, roots, ·)}`, with the kept fact assumed
past it, for nothing.
-/

namespace Solidity.LoopFrames

variable {C : Contract} {Γ Γ₁ : Ctx}

/-! ## What a value reads, compared with a frame -/

section Kept

variable (F : LoopFrame C Γ) (xs : List ((t : LTy) × Idx Γ t))

/-- A local the loop does not write. -/
def keptLocal {t : LTy} (i : Idx Γ t) : Bool := xs.all fun x => !(x.2.toNat == i.toNat)

/-- A storage location `F` has no place in common with. -/
def apartS {T : Ty} (l : Option (FLoc C Γ T)) : Bool :=
  match l with
  | some l => F.store.all fun x => x.2.apart l
  | none => false

/-- A storage object whose length and bounds `F` keeps. -/
def belowS {T : Ty} (l : Option (FLoc C Γ T)) : Bool :=
  match l with
  | some l => F.store.all fun x => x.2.strictlyBelow l
  | none => false

/-- A memory location `F` has no place in common with. -/
def apartM (m : FMem C Γ) : Bool := F.mem.all fun x => x.apart m

/-- A simple value that is no local of `xs`. -/
def _root_.Solidity.Simple.kept {p : PrimTy} : Simple C Γ p → Bool
  | .local i => keptLocal xs i
  | _ => true

mutual

/-- A storage path that resolves alike: its alias is not one of `xs`. -/
def _root_.Solidity.SPath.kept : {T : Ty} → SPath C Γ T → Bool
  | _, .alias i => keptLocal xs i
  | _, .loc l => l.kept

/-- A location that resolves alike: its aliases, its keys and the bounds it checks kept. -/
def _root_.Solidity.Loc.kept : {T : Ty} → Loc C Γ T → Bool
  | _, .root _ _ => true
  | _, .field b _ _ => b.kept
  | _, .index _ b i => b.kept && i.kept && belowS F (absSPath AEnv.start b)

/-- A memory path that points to the same object. -/
def _root_.Solidity.MPath.kept : {T : Ty} → MPath C Γ T → Bool
  | _, .var i _ => keptLocal xs i
  | _, .loc l => l.kept && apartM F (absMLoc AEnv.start l)

/-- A memory location at the same address. -/
def _root_.Solidity.MLoc.kept : {T : Ty} → MLoc C Γ T → Bool
  | _, .field b _ _ => b.kept
  | _, .index _ b i => b.kept && i.kept

/-- **`v` reads nothing `F` or `xs` may change**: `bank.total == t` under
`bank.balances[*]`. -/
def _root_.Solidity.Val.kept : {p : PrimTy} → Val C Γ p → Bool
  | _, .simple s => s.kept xs
  | _, .read l => l.kept && apartS F (absLoc AEnv.start l)
  | _, .binop _ _ _ a b => a.kept && b.kept
  | _, .unop _ _ _ a => a.kept
  | _, .ternary c a b => c.kept && a.kept && b.kept
  | _, .readMem l => l.kept && apartM F (absMLoc AEnv.start l)
  | _, .len b _ => b.kept && belowS F (absSPath AEnv.start b)
  | _, .mlen b _ => b.kept
  | _, .modular _ a b k => a.kept && b.kept && k.kept
  | _, .hash _ b _ => b.kept && F.mem.isEmpty

end

end Kept

/-! ## A kept value is the same past the frame -/

section Sound

/-- Two runs alike in their first step and in the rest. -/
theorem tbind_congr {α β : Type} {x y : TRes α} {f g : α → TRes β} (h : x = y)
    (hf : ∀ a, y = .ok a → f a = g a) : (x >>= f) = (y >>= g) := by
  subst h
  cases x with
  | error => rfl
  | ok a => exact hf a rfl

variable {F : LoopFrame C Γ} {xs : List ((t : LTy) × Idx Γ t)} {σ : State C Γ}
  {st : Storage C} {hp : Heap σ.H} {e : TEnv C σ.H Γ}

/-- A local that is not one of `xs` has its value. -/
theorem keptLocal_sound (he : Outside xs σ.env e) {t : LTy} {i : Idx Γ t}
    (h : keptLocal xs i = true) : TEnv.get i e = TEnv.get i σ.env := by
  refine eq_of_heq (he t i fun hm => ?_)
  have := List.all_eq_true.1 h _ hm
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true] at this

/-- A read apart from `F` finds what it did. -/
theorem apartS_find (hs : KeptSt σ F σ.storage st) {T : Ty} {l : Option (FLoc C Γ T)}
    (h : apartS F l = true) {r : SRef C T} (hr : ∀ l', l = some l' → l'.At σ r.labels) :
    st.find r = σ.storage.find r := by
  cases l with
  | none => cases h
  | some l => exact hs.find r fun x hx p hp =>
      FLoc.apart_sound (List.all_eq_true.1 h x hx) hp (hr l rfl)

/-- Writes strictly below an array leave the path of its length. -/
theorem belowS_labels {T : Ty} {l : Option (FLoc C Γ T)} (h : belowS F l = true) {r : SRef C T}
    (hr : ∀ l', l = some l' → l'.At σ r.labels) :
    ∀ x ∈ F.store, ∀ p, x.2.At σ p →
      Theory.diverges p (r.labels ++ [Theory.lengthSeg]) = true := by
  cases l with
  | none => cases h
  | some l => exact fun x hx p hp =>
      FLoc.strictlyBelow_sound (List.all_eq_true.1 h x hx) hp (hr l rfl)

/-- A memory read apart from `F` reads what it did. -/
theorem apartM_read (hm : KeptMem σ F σ.heap hp) {T : Ty} {m : FMem C Γ} (h : apartM F m = true)
    {a : MAddr σ.H T} (ha : m.Is σ a) : hp.readAddr a = σ.heap.readAddr a :=
  hm.read a fun x hx hi => FMem.apart_sound (List.all_eq_true.1 h x hx) hi ha

/-- A kept simple value has its value. -/
theorem Simple.kept_sound (he : Outside xs σ.env e) {p : PrimTy} {s : Simple C Γ p}
    (h : s.kept xs = true) : s.evalT (σ.reframe st hp e) = s.evalT σ := by
  cases s with
  | «local» i => exact keptLocal_sound he h
  | _ => rfl

/-- An array's length as a number, from the lengths being equal. -/
theorem lenU_eq {H : HTy} {a b : Heap H}
    (h : ∀ {R : RefTy} {E : Ty} (r : HRef H R) (x : ArrTy R E), b.len r x = a.len r x)
    {E : Ty} (r : HRef H (.array E)) : b.lenU r = a.lenU r := by
  unfold Heap.lenU
  simp only [h r .dyn]

/-- `σ.reframe st hp e` is past `{anon(F; xs)}` from `σ`. -/
structure Past (F : LoopFrame C Γ) (xs : List ((t : LTy) × Idx Γ t)) (σ : State C Γ)
    (st : Storage C) (hp : Heap σ.H) (e : TEnv C σ.H Γ) : Prop where
  store : KeptSt σ F σ.storage st
  mem : KeptMem σ F σ.heap hp
  env : Outside xs σ.env e

mutual

/-- A kept storage path resolves alike. -/
theorem _root_.Solidity.SPath.kept_sound (w : Past F xs σ st hp e) :
    {T : Ty} → (b : SPath C Γ T) → b.kept F xs = true →
    b.resolveT (σ.reframe st hp e) = b.resolveT σ
  | _, .alias (R := R) i, h => by
    have hi := keptLocal_sound w.env h
    cases hx : (TEnv.get i σ.env : Option (SRef C (.ref R))) <;>
      simp only [SPath.resolveT, State.reframe, hi, hx]
  | _, .loc l, h => Loc.kept_sound w l h

/-- A kept location resolves alike. -/
theorem _root_.Solidity.Loc.kept_sound (w : Past F xs σ st hp e) :
    {T : Ty} → (l : Loc C Γ T) → l.kept F xs = true →
    l.resolveT (σ.reframe st hp e) = l.resolveT σ
  | _, .root _ _, _ => rfl
  | _, .field b _ _, h => by
    simp only [Loc.resolveT]
    exact tbind_congr (SPath.kept_sound w b h) fun _ _ => rfl
  | _, .index it b i, h => by
    simp only [Loc.kept, Bool.and_eq_true] at h
    simp only [Loc.resolveT]
    refine tbind_congr (SPath.kept_sound w b h.1.1) fun r hr => ?_
    refine tbind_congr (Val.kept_sound w i h.1.2) fun k _ => ?_
    rw [show (σ.reframe st hp e).storage.checkIndex r it k = σ.storage.checkIndex r it k from
      w.store.bounds r it k (belowS_labels h.2 fun _ hl =>
        absSPath_sound (Rep.start σ) (Fixed.refl σ) b hl hr)]

/-- A kept memory path points to the same object. -/
theorem _root_.Solidity.MPath.kept_sound (w : Past F xs σ st hp e) :
    {T : Ty} → (b : MPath C Γ T) → b.kept F xs = true →
    b.mvalT (σ.reframe st hp e) = b.mvalT σ
  | _, .var (R := R) i _, h => by
    have hi := keptLocal_sound w.env h
    cases hx : (TEnv.get i σ.env : Option (HRef σ.H R)) <;>
      simp only [MPath.mvalT, State.reframe, hi, hx]
  | _, .loc l, h => by
    simp only [MPath.kept, Bool.and_eq_true] at h
    simp only [MPath.mvalT]
    refine tbind_congr (MLoc.kept_sound w l h.1) fun a ha => ?_
    exact congrArg TRes.ofOpt
      (apartM_read w.mem h.2 (absMLoc_sound (Rep.start σ) (Fixed.refl σ) ha))

/-- A kept memory location is at the same address. -/
theorem _root_.Solidity.MLoc.kept_sound (w : Past F xs σ st hp e) :
    {T : Ty} → (l : MLoc C Γ T) → l.kept F xs = true →
    l.addrT (σ.reframe st hp e) = l.addrT σ
  | _, .field b _ _, h => by
    simp only [MLoc.addrT]
    exact tbind_congr (MPath.kept_sound w b h) fun _ _ => rfl
  | _, .index a b i, h => by
    simp only [MLoc.kept, Bool.and_eq_true] at h
    simp only [MLoc.addrT]
    exact tbind_congr (MPath.kept_sound w b h.1) fun _ _ =>
      tbind_congr (Val.kept_sound w i h.2) fun _ _ => rfl

/-- **A kept value evaluates as it did.** -/
theorem _root_.Solidity.Val.kept_sound (w : Past F xs σ st hp e) :
    {p : PrimTy} → (v : Val C Γ p) → v.kept F xs = true →
    v.evalT (σ.reframe st hp e) = v.evalT σ
  | _, .simple s, h => by
    simp only [Val.evalT]
    rw [Simple.kept_sound w.env h]
  | _, .read l, h => by
    simp only [Val.kept, Bool.and_eq_true] at h
    simp only [Val.evalT]
    refine tbind_congr (Loc.kept_sound w l h.1) fun r hr => ?_
    rw [show (σ.reframe st hp e).storage.find r = σ.storage.find r from
      apartS_find w.store h.2 fun _ hl => absLoc_sound (Rep.start σ) (Fixed.refl σ) l hl hr]
  | _, .binop op _ _ a b, h => by
    simp only [Val.kept, Bool.and_eq_true] at h
    simp only [Val.evalT]
    refine tbind_congr (Val.kept_sound w a h.1) fun x _ => ?_
    rw [Val.kept_sound w b h.2]
  | _, .unop _ _ _ a, h => by
    simp only [Val.evalT]
    rw [Val.kept_sound w a h]
  | _, .ternary c a b, h => by
    simp only [Val.kept, Bool.and_eq_true] at h
    simp only [Val.evalT]
    rw [Val.kept_sound w c h.1.1, Val.kept_sound w a h.1.2, Val.kept_sound w b h.2]
  | _, .readMem l, h => by
    simp only [Val.kept, Bool.and_eq_true] at h
    simp only [Val.evalT]
    refine tbind_congr (MLoc.kept_sound w l h.1) fun a ha => ?_
    exact congrArg TRes.ofOpt
      (apartM_read w.mem h.2 (absMLoc_sound (Rep.start σ) (Fixed.refl σ) ha))
  | _, .len b _, h => by
    simp only [Val.kept, Bool.and_eq_true] at h
    simp only [Val.evalT]
    refine tbind_congr (SPath.kept_sound w b h.1) fun r hr => ?_
    rw [show (σ.reframe st hp e).storage.len r = σ.storage.len r from
      w.store.len r (belowS_labels h.2 fun _ hl =>
        absSPath_sound (Rep.start σ) (Fixed.refl σ) b hl hr)]
  | _, .mlen b hq, h => by
    simp only [Val.evalT]
    refine tbind_congr (MPath.kept_sound w b h) fun r _ => ?_
    show pure (hq ▸ hp.lenU r) = pure (hq ▸ σ.heap.lenU r)
    rw [lenU_eq w.mem.len r]
  | _, .modular _ a b k, h => by
    simp only [Val.kept, Bool.and_eq_true] at h
    simp only [Val.evalT]
    rw [Val.kept_sound w a h.1.1, Val.kept_sound w b h.1.2, Val.kept_sound w k h.2]
  | _, .hash _ b hq, h => by
    simp only [Val.kept, Bool.and_eq_true, List.isEmpty_iff] at h
    simp only [Val.evalT]
    refine tbind_congr (MPath.kept_sound w b h.1) fun r _ => ?_
    show pure (hq ▸ hp.hash _ r) = pure (hq ▸ σ.heap.hash _ r)
    rw [w.mem.same h.2]

end

/-! ## The facts kept -/

/-- `v`, assumed of a state: `bank.total == t`, as an invariant is. -/
abbrev fact (K : Val C Γ .bool) : Fml C Γ := .isBool K.lower true

/-- `v`, to be shown of a state: it evaluates, to `true`
(`{se1 := bank.total == t} se1 = TRUE`). -/
def factNow (k : Nat) (K : Val C Γ .bool) : Fml C Γ :=
  .upd .diamond (Upd.nil.decl (fse k) (.val (p := .bool) K.lower))
    (.isBool (.pvV (p := .bool) .here) true)

/-- `factNow` says that the value evaluates to `true`. -/
theorem factNow_eval {k : Nat} {K : Val C Γ .bool} {σ : State C Γ} (h : holds σ (factNow k K)) :
    K.evalT σ = .ok true := by
  have hglob : (Upd.nil.decl (fse k) (.val (p := .bool) K.lower)).globT σ =
      (K.lower.eval σ).bind fun _ => some σ.globG := rfl
  cases hK : K.evalT σ with
  | error e =>
    rw [Val.lower_eval_error K σ hK] at hglob
    exact (Upd.afterT.of_noExh h hglob (Upd.exh_of_pushFree (by
      simp only [Upd.pushFree, Rhs.pushFree, Val.lower_pushFree, Bool.and_self]))).elim
  | ok b =>
    have hl : (Rhs.val (p := .bool) K.lower).eval σ =
        some (LTy.VDen.ofT (H := σ.H) (.val .bool) b) := by
      show K.lower.eval σ = _
      exact Val.lower_eval_ok K σ hK
    have := h.of_lands (Upd.lands_decl (Upd.lands_nil σ) (fse k) hl)
    exact congrArg Except.ok ((holds_isBool_pvV _ _ _).1 this)

/-- **A kept fact goes past the anonymisation for free**, in no invariant:
`bank.total == t` over a loop that writes `bank.balances[*]`. -/
theorem keptFact {F : LoopFrame C Γ} {xs : List ((t : LTy) × Idx Γ t)} {K : Val C Γ .bool}
    (hK : K.kept F xs = true) {σ τ : State C Γ} (hk : Keeps σ F σ τ)
    (ho : Outside xs σ.env τ.env) (h : K.evalT σ = .ok true) : holds τ (fact K) := by
  refine holds_isBool_lower K τ ?_
  obtain ⟨st, hp, e, rfl, hs, hm⟩ := hk
  rw [Val.kept_sound (e := e) ⟨hs, hm, ho⟩ K hK]
  exact h

end Sound

/-! ## The premises in the formulas of the calculus -/

/-- The state variables a frame is in, as the root anonymisation takes them:
`none`, any storage, where a location starts at an alias. -/
def LoopFrame.roots (F : LoopFrame C Γ) : Option (List Name) :=
  F.store.foldr (fun l acc => match l.2.base, acc with
    | .root r, some L => some (if r ∈ L then L else r :: L)
    | _, _ => none) (some [])

/-- Every storage location of the frame starts at one of its roots. -/
theorem roots_mem {F : LoopFrame C Γ} {L : List Name} (h : F.roots = some L) :
    ∀ l ∈ F.store, ∃ r ∈ L, l.2.base = .root r := by
  obtain ⟨S, M⟩ := F
  unfold LoopFrame.roots at h
  dsimp only at h ⊢
  induction S generalizing L with
  | nil => intro l hl; cases hl
  | cons x S ih =>
    rw [List.foldr_cons] at h
    split at h
    · rename_i r L' hb hL'
      cases h
      have sub : ∀ q ∈ L', q ∈ (if r ∈ L' then L' else r :: L') := by
        intro q hq; split
        · exact hq
        · exact List.mem_cons_of_mem _ hq
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · refine ⟨r, ?_, hb⟩
        split
        · assumption
        · exact List.mem_cons_self
      · obtain ⟨q, hq, e⟩ := ih hL' l hl
        exact ⟨q, sub q hq, e⟩
    · cases h

/-- What the root anonymisation reaches, a frame with no memory location
reaches. -/
theorem holds_of_roots {F : LoopFrame C Γ} (hM : F.mem = []) {xs : List ((t : LTy) × Idx Γ t)}
    {σ τ : State C Γ} (hk : Keeps σ F σ τ) (ho : Outside xs σ.env τ.env) {ψ : Fml C Γ}
    (h : holds σ (Fml.anonHavoc xs F.roots ψ)) : holds τ ψ := by
  obtain ⟨st, hp, e, rfl, hs, hm⟩ := hk
  obtain rfl := hm.same hM
  refine holds_anonHavoc (σ := σ) (τ := σ.reframe st σ.heap e) (μ := .nonpayable)
    (W := xs.map fun x => (x.1, x.2.toNat))
    (fun t i hi => ?_) ⟨rfl, HEq.rfl, fun h => absurd rfl h, rfl, fun h => absurd rfl h⟩
    (fun t i _ hi => ho t i fun hx => hi (List.mem_map.2 ⟨_, hx, rfl⟩)) ?_ h
  · obtain ⟨⟨u, j⟩, hj, hji⟩ := List.mem_map.1 hi
    obtain ⟨rfl, hji⟩ := Prod.mk.inj hji
    exact Idx.toNat_inj j i hji ▸ hj
  · cases hr : F.roots with
    | none => trivial
    | some L => exact ⟨hs.framed L (roots_mem hr), rfl, rfl⟩

/-- **`{anon(F; xs)} ψ` from the root anonymisation**, a kept fact assumed
past it. -/
theorem holds_anon_of_roots {F : LoopFrame C Γ} (hM : F.mem = [])
    {xs : List ((t : LTy) × Idx Γ t)} {K : Val C Γ .bool} (hK : K.kept F xs = true)
    {σ : State C Γ} (h₀ : K.evalT σ = .ok true) {ψ : Fml C Γ}
    (h : holds σ (Fml.anonHavoc xs F.roots (.imp (fact K) ψ))) :
    (FrameFml.anon F xs ψ).holds σ :=
  fun _ hk ho => holds_of_roots hM hk ho h (keptFact hK hk ho h₀)

/-- **`{anon(F; xs)} ψ` from `ψ` in every state where the kept fact holds**:
for a frame with memory locations too. -/
theorem holds_anon_of_valid {F : LoopFrame C Γ} {xs : List ((t : LTy) × Idx Γ t)}
    {K : Val C Γ .bool} (hK : K.kept F xs = true) {σ : State C Γ} (h₀ : K.evalT σ = .ok true)
    {ψ : Fml C Γ} (h : ∀ τ, holds τ (.imp (fact K) ψ)) : (FrameFml.anon F xs ψ).holds σ :=
  fun τ hk ho => h τ (keptFact hK hk ho h₀)

section Rules

variable {Γ₂ Γ₀ : Ctx} {H : Hyps C [] Γ} {I c : Val C Γ .bool} {dec : Option (Val C Γ .uint)}
  {d : Val C Γ .uint} {brk : Bool} {qs : List (LoopQ C Γ)} {body : Prog C Γ Γ₁}
  {ω : Prog C Γ Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀}

/-- **The box rule with a kept fact**, its premise a formula of the calculus:
the fact and the invariant now, and past the root anonymisation the turn,
with the fact assumed and not to be shown again. -/
theorem loopFrameBox_kept (k : Nat) (F : LoopFrame C Γ) (K : Val C Γ .bool)
    (h : Fml.Valid (H.wrap (.and (.and (factNow k K) ((invFml I qs).invHyp (loopBreak brk c)))
      (Fml.anonHavoc body.locals F.roots
        (.imp (fact K) (boxTurn k (invFml I qs) (loopBreak brk c) c body ω κ φ))))))
    (hF : body.admits F = true := by rfl) (hK : K.kept F body.locals = true := by rfl)
    (hM : F.mem = [] := by rfl) :
    Fml.Valid (H.wrap (.modal .box (.cons (.loop (.inv I dec brk qs) c body) ω) κ φ)) := by
  intro σ
  refine H.wrap_mono (fun τ hτ => ?_) σ (h σ)
  exact loopFrameBox k _ (invFml I qs) c (breakTest_loopBreak brk c) body hF ω κ φ τ
    ⟨hτ.1.2, holds_anon_of_roots hM hK (factNow_eval hτ.1.1) hτ.2⟩

/-- **The diamond rule with a kept fact**, its premise a formula of the
calculus. -/
theorem loopFrameDiamond_kept (k : Nat) (F : LoopFrame C Γ) (K : Val C Γ .bool)
    (h : Fml.Valid (H.wrap (.and (.and (factNow k K) (invFml I qs))
      (Fml.anonHavoc body.locals F.roots
        (.imp (fact K) (diamondTurn k I c d qs body ω κ φ))))))
    (hF : body.admits F = true := by rfl) (hK : K.kept F body.locals = true := by rfl)
    (hM : F.mem = [] := by rfl) :
    Fml.Valid (H.wrap
      (.modal .diamond (.cons (.loop (.inv I (some d) brk qs) c body) ω) κ φ)) := by
  intro σ
  refine H.wrap_mono (fun τ hτ => ?_) σ (h σ)
  exact loopFrameDiamond k _ I c d qs body hF ω κ φ τ
    ⟨hτ.1.2, holds_anon_of_roots hM hK (factNow_eval hτ.1.1) hτ.2⟩

/-- **The box rule with a kept fact, for any frame**, memory locations in it
too: the turn shown in every state where the fact holds
(`Fml.allCtx` closes it, `holds_allCtx`). -/
theorem loopFrameBox_mem (k : Nat) (F : LoopFrame C Γ) (K : Val C Γ .bool)
    (h₀ : Fml.Valid (H.wrap (.and (factNow k K) ((invFml I qs).invHyp (loopBreak brk c)))))
    (h : ∀ τ, holds τ (.imp (fact K) (boxTurn k (invFml I qs) (loopBreak brk c) c body ω κ φ)))
    (hF : body.admits F = true := by rfl) (hK : K.kept F body.locals = true := by rfl) :
    Fml.Valid (H.wrap (.modal .box (.cons (.loop (.inv I dec brk qs) c body) ω) κ φ)) := by
  intro σ
  refine H.wrap_mono (fun τ hτ => ?_) σ (h₀ σ)
  exact loopFrameBox k _ (invFml I qs) c (breakTest_loopBreak brk c) body hF ω κ φ τ
    ⟨hτ.2, holds_anon_of_valid hK (factNow_eval hτ.1) h⟩

/-- **The diamond rule with a kept fact, for any frame.** -/
theorem loopFrameDiamond_mem (k : Nat) (F : LoopFrame C Γ) (K : Val C Γ .bool)
    (h₀ : Fml.Valid (H.wrap (.and (factNow k K) (invFml I qs))))
    (h : ∀ τ, holds τ (.imp (fact K) (diamondTurn k I c d qs body ω κ φ)))
    (hF : body.admits F = true := by rfl) (hK : K.kept F body.locals = true := by rfl) :
    Fml.Valid (H.wrap
      (.modal .diamond (.cons (.loop (.inv I (some d) brk qs) c body) ω) κ φ)) := by
  intro σ
  refine H.wrap_mono (fun τ hτ => ?_) σ (h₀ σ)
  exact loopFrameDiamond k _ I c d qs body hF ω κ φ τ
    ⟨hτ.2, holds_anon_of_valid hK (factNow_eval hτ.1) h⟩

end Rules

end Solidity.LoopFrames
