import Solidity.Calculus.LoopFrames.Run
import Solidity.Calculus.SoundLoops

/-!
# Facts a frame keeps

A condition that is true initially and passes `Val.kept` reads neither the
locations in the frame nor the listed locals. It remains true in any state
that differs only at those locations and locals (`keptFact`). Under the frame
`bank.balances[*]` and the local `i` of

`while (i < n) { bank.balances[i] = 0; i = i + 1; }`

`bank.total == t` is kept, as `bank.total` is apart from `bank.balances[*]`;
`bank.balances[0] == 0` is not. A successful run of an admitted body from a
loop head preserves the frame and agreement on the unwritten locals
(`head_step`).
-/

namespace Solidity.LoopFrames

variable {C : Contract} {Γ Γ₁ : Ctx}

/-- The locals outside `xs` hold in `e'` what they hold in `e`: the agreement of
`Prog.run_foot`, for a list of locals. -/
abbrev Outside {H H' : HTy} (xs : List ((t : LTy) × Idx Γ t)) (e : TEnv C H Γ) (e' : TEnv C H' Γ) :
    Prop := TLocAgree 0 (xs.map fun x => (x.1, x.2.toNat)) e e'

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
  refine eq_of_heq (he t i (Nat.zero_le _) fun hm => ?_)
  obtain ⟨x, hx, hxi⟩ := List.mem_map.1 hm
  have := List.all_eq_true.1 h x hx
  simp only [(Prod.mk.inj hxi).2, Nat.sub_zero, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true] at this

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

/-- `σ.reframe st hp e` differs from `σ` only at places of `F` and in `xs`. -/
structure Past (F : LoopFrame C Γ) (xs : List ((t : LTy) × Idx Γ t)) (σ : State C Γ)
    (st : Storage C) (hp : Heap σ.H) (e : TEnv C σ.H Γ) : Prop where
  store : KeptSt σ F σ.storage st
  mem : KeptMem σ F σ.heap hp
  env : Outside xs σ.env e

/-- A read at a kept address, apart from `F`, reads what it did. -/
theorem readT_kept (w : Past F xs σ st hp e) {T : Ty} {l : MLoc C Γ T}
    (hl : l.addrT (σ.reframe st hp e) = l.addrT σ) (h : apartM F (absMLoc AEnv.start l) = true) :
    (l.addrT (σ.reframe st hp e) >>= fun a => TRes.ofOpt (hp.readAddr a)) =
      l.addrT σ >>= fun a => TRes.ofOpt (σ.heap.readAddr a) :=
  tbind_congr hl fun _ ha => congrArg TRes.ofOpt
    (apartM_read w.mem h (absMLoc_sound (Rep.start σ) (Fixed.refl σ) ha))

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
    exact readT_kept w (MLoc.kept_sound w l h.1) h.2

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
    exact readT_kept w (MLoc.kept_sound w l h.1) h.2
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
    rw [Heap.lenU_eq (w.mem.len r .dyn)]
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

/-- **A kept fact still holds** in every state that `F` and `xs` allow:
`bank.total == t` past changes of `bank.balances[*]`. -/
theorem keptFact {F : LoopFrame C Γ} {xs : List ((t : LTy) × Idx Γ t)} {K : Val C Γ .bool}
    (hK : K.kept F xs = true) {σ τ : State C Γ} (hk : Keeps σ F σ τ)
    (ho : Outside xs σ.env τ.env) (h : K.evalT σ = .ok true) : holds τ (fact K) := by
  refine holds_isBool_lower K τ ?_
  obtain ⟨st, hp, e, rfl, hs, hm⟩ := hk
  rw [Val.kept_sound (e := e) ⟨hs, hm, ho⟩ K hK]
  exact h

end Sound

/-! ## A run of a loop's body stays in the frame -/

/-- The locals the body does not write, as `Prog.locals` lists the others. -/
theorem Outside.of_agree {body : Prog C Γ Γ₁} {H H' : HTy} {e : TEnv C H Γ} {e' : TEnv C H' Γ}
    (h : TLocAgree 0 (Prog.writesAt 0 body) e e') : Outside body.locals e e' := by
  refine fun t i hd hi => h t i hd fun hw => hi (List.mem_map.2 ⟨⟨t, i⟩, ?_, rfl⟩)
  rw [Nat.sub_zero] at hw
  exact List.mem_filterMap.2 ⟨(t, i.toNat), hw, by simp only [Ctx.idx?_toNat, Option.map_some]⟩

/-- **A successful turn of an admitted body preserves the loop-head agreement**:
only places of `F`, read where the loop starts, and the locals the body writes
can change. -/
theorem head_step {F : LoopFrame C Γ} {body : Prog C Γ Γ₁} (hF : body.admits F = true)
    {σ a : State C Γ} (hk : Keeps σ F σ a)
    (ha : TLocAgree 0 (Prog.writesAt 0 body) σ.env a.env) {o : Out C a.H Γ₁}
    (hb : Prog.run a body = .ok o) :
    Keeps σ F σ (o.st.drop body.ext) ∧
      TLocAgree 0 (Prog.writesAt 0 body) σ.env (o.st.drop body.ext).env := by
  unfold Prog.admits at hF
  split at hF
  · rename_i G hG
    obtain ⟨hk', ha'⟩ := Prog.run_foot body hG
      ((Rep.start σ).forget hk.heq_H ha) ((Fixed.refl σ).keeps hk) hb
    exact ⟨hk.trans ((hk'.of_covers hF).withEnv _), ha.trans (ha' 0)⟩
  · cases hF

end Solidity.LoopFrames
