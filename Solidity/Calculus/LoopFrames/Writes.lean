import Solidity.Calculus.LoopFrames.Keeps
import Solidity.Semantics.RunWk

/-!
# Each write is at a place of its footprint

`Rep σ₀ ρ e` says that `ρ` tells the truth of the locals `e`: what it says a
local held where the loop started, the local holds.  Under it the location
computed for a path (`absLoc`) is where the path resolves, so in

`Account storage a = accounts[k]; a.balance = 1;`

the write is at `accounts[k].balance`, and each store of the interpreter
changes only the place its frame names.
-/

namespace Solidity.LoopFrames

variable {C : Contract} {Γ₀ Γ Δ : Ctx} {σ₀ : State C Γ₀}

/-! ## What the locals hold -/

/-- What `x` says of a local is true of its value `v`. -/
def AVal.True (σ₀ : State C Γ₀) {H : HTy} : (t : LTy) → AVal C Γ₀ t → t.TDenote C H → Prop
  | .val _, x, v => ∀ s : Simple C Γ₀ _, x = some s → v = s.evalT σ₀
  | .alias R, x, v => ∀ l : FLoc C Γ₀ (.ref R), x = some l → ∀ r : SRef C (.ref R),
      v = some r → l.At σ₀ r.labels
  | .mem R, x, v => ∀ j : Idx Γ₀ (.mem R), x = some j → ∀ r : HRef H R, v = some r →
      ∃ r₀ : HRef σ₀.H R, (TEnv.get j σ₀.env : Option (HRef σ₀.H R)) = some r₀ ∧ r₀.id = r.id
  | .old, _, _ | .oldNet, _, _ | .kint, _, _ => _root_.True

/-- **What `ρ` says of the locals is true.** -/
def Rep (σ₀ : State C Γ₀) (ρ : AEnv C Γ₀ Γ) {H : HTy} (e : TEnv C H Γ) : Prop :=
  ∀ (t : LTy) (i : Idx Γ t), (ρ t i).True σ₀ t (TEnv.get i e)

/-- The parts of a state no admitted statement writes are the loop start's. -/
structure Fixed (σ₀ : State C Γ₀) (σ : State C Γ) : Prop where
  tx : σ.tx = σ₀.tx
  bal : σ.selfBalance = σ₀.selfBalance

/-- A state has its own surroundings. -/
theorem Fixed.refl (σ : State C Γ) : Fixed σ σ := ⟨rfl, rfl⟩

/-- Nothing known is true of any value. -/
theorem AVal.true_unknown {H : HTy} : (t : LTy) → (v : t.TDenote C H) →
    AVal.True σ₀ t (AVal.unknown t) v
  | .val _, _ | .alias _, _ | .mem _, _ => fun _ h => by cases h
  | .old, _ | .oldNet, _ | .kint, _ => trivial

/-- What is known of a value, over an equal heap typing. -/
theorem AVal.True.heq {H H' : HTy} (hH : H' = H) {t : LTy} {x : AVal C Γ₀ t}
    {v : t.TDenote C H} {v' : t.TDenote C H'} (h : HEq v' v) (hx : x.True σ₀ t v) :
    x.True σ₀ t v' := by
  subst hH; cases h; exact hx

namespace Rep

/-- Where the loop starts, every local is itself. -/
theorem start (σ : State C Γ) : Rep σ AEnv.start σ.env := by
  intro t i
  cases t with
  | val p => intro s h; cases h; rfl
  | «alias» R =>
    intro l h r hr
    cases h
    exact ⟨r.labels, [], ⟨r, hr, rfl⟩, trivial, (List.append_nil _).symm⟩
  | mem R => intro j h r hr; cases h; exact ⟨r, hr, rfl⟩
  | old | oldNet | kint => trivial

variable {ρ : AEnv C Γ₀ Γ} {H H' : HTy}

/-- The locals a run writes forgotten, the rest is still true. -/
theorem forget {W : List (LTy × Nat)} {e : TEnv C H Γ} {e' : TEnv C H' Γ} (hH : H' = H)
    (h : Rep σ₀ ρ e) (ha : TLocAgree 0 W e e') : Rep σ₀ (ρ.forget W) e' := by
  intro t i
  unfold AEnv.forget
  split
  · exact AVal.true_unknown t _
  · rename_i hi
    exact (h t i).heq hH (ha t i (Nat.zero_le _) hi)

/-- A declared local, known by its initial value. -/
theorem push {t : LTy} {x : AVal C Γ₀ t} {v : t.TDenote C H} {e : TEnv C H Γ}
    (hx : x.True σ₀ t v) (h : Rep σ₀ ρ e) :
    Rep σ₀ (ρ.push x) (show TEnv C H (t :: Γ) from (v, e)) := by
  intro u i
  cases i with
  | here => exact hx
  | there i => exact h u i

/-- A local assigned, known by its new value. -/
theorem set {t : LTy} (i : Idx Γ t) {x : AVal C Γ₀ t} {v : t.TDenote C H} {e : TEnv C H Γ}
    (hx : x.True σ₀ t v) (h : Rep σ₀ ρ e) : Rep σ₀ (ρ.set i x) (TEnv.set i v e) := by
  intro u j
  unfold AEnv.set
  split
  · rename_i htu
    subst htu
    split
    · rename_i hij
      obtain rfl := Idx.toNat_inj i j hij
      rw [TEnv.get_set]; exact hx
    · rename_i hij
      rw [TEnv.get_set_ne i j v e hij]; exact h _ j
  · rename_i htu
    rw [TEnv.get_set_ne i j v e fun hij => htu (Idx.ty_eq_of_toNat hij)]; exact h _ j

/-- A scope entered: `{ uint x; … }` knows what is outside it. -/
theorem under : {Δ : Ctx} → (h : Ext Γ Δ) → {e : TEnv C H Δ} → Rep σ₀ ρ (TEnv.drop h e) →
    Rep σ₀ (ρ.under h) e
  | _, .refl, _, hr => hr
  | _, .push h, e, hr => Rep.push (e := e.2) (v := e.1) (AVal.true_unknown _ _) (under h hr)

end Rep

/-! ## Values and paths -/

section Paths

variable {ρ : AEnv C Γ₀ Γ} {σ : State C Γ}

/-- `msg.sender` is the same all through the loop. -/
theorem envVal_fixed (hf : Fixed σ₀ σ) (k : EnvKey) : σ.envVal k = σ₀.envVal k := by
  unfold State.envVal
  rw [hf.tx, hf.bal]

/-- A simple value reads what it did where the loop starts. -/
theorem absSimple_sound (hr : Rep σ₀ ρ σ.env) (hf : Fixed σ₀ σ) {p : PrimTy} {s : Simple C Γ p}
    {v : Simple C Γ₀ p} (h : absSimple ρ s = some v) : s.evalT σ = v.evalT σ₀ := by
  cases s with
  | lit n hn => cases h; rfl
  | bool b => cases h; rfl
  | «local» i => exact hr _ i v h
  | env k hk =>
    cases h
    subst hk
    exact envVal_fixed hf k

/-- A value found to be one read where the loop starts evaluates to it. -/
theorem absVal_sound (hr : Rep σ₀ ρ σ.env) (hf : Fixed σ₀ σ) {p : PrimTy} {e : Val C Γ p}
    {v : Simple C Γ₀ p} {x : p.Denote} (h : absVal ρ e = some v) (hx : e.evalT σ = .ok x) :
    x = v.evalT σ₀ := by
  cases e with
  | simple s =>
    simp only [Val.evalT] at hx
    cases hx
    exact absSimple_sound hr hf h
  | _ => cases h

/-- The index computed for a value names what it evaluates to. -/
theorem ofO_is (hr : Rep σ₀ ρ σ.env) (hf : Fixed σ₀ σ) {p : PrimTy} {e : Val C Γ p}
    {x : p.Denote} (hx : e.evalT σ = .ok x) (v : Simple C Γ₀ p)
    (h : FKey.ofO (absVal ρ e) = .at v) : x = v.evalT σ₀ := by
  cases ha : absVal ρ e with
  | none => rw [ha] at h; cases h
  | some w => rw [ha] at h; cases h; exact absVal_sound hr hf ha hx

mutual

/-- **The location of a path is where it resolves**, its aliases followed. -/
theorem absSPath_sound (hr : Rep σ₀ ρ σ.env) (hf : Fixed σ₀ σ) : {T : Ty} → (b : SPath C Γ T) →
    {l : FLoc C Γ₀ T} → {r : SRef C T} → absSPath ρ b = some l → b.resolveT σ = .ok r →
      l.At σ₀ r.labels
  | _, .alias i, l, r, hl, h => by
    simp only [SPath.resolveT] at h
    split at h
    · rename_i r' hi; cases h; exact hr _ i l hl _ hi
    · cases h
  | _, .loc l, _, _, hl, h => absLoc_sound hr hf l hl h

/-- **The location computed for a path is where it resolves**, alias or not. -/
theorem absLoc_sound (hr : Rep σ₀ ρ σ.env) (hf : Fixed σ₀ σ) : {T : Ty} → (b : Loc C Γ T) →
    {l : FLoc C Γ₀ T} → {r : SRef C T} → absLoc ρ b = some l → b.resolveT σ = .ok r →
      l.At σ₀ r.labels
  | _, .root r h, _, _, hl, hr' => by
    cases hl; cases hr'
    exact ⟨[.root r], [], rfl, trivial, CloseS.labels_ofRoot r h⟩
  | _, .field b f h, _, _, hl, h' => by
    simp only [absLoc, Option.map_eq_some_iff] at hl
    obtain ⟨l', hb, rfl⟩ := hl
    simp only [Loc.resolveT] at h'
    obtain ⟨r', hr', h'⟩ := tbind_ok_inv h'
    cases h'
    exact (absSPath_sound hr hf b hb hr').field
  | _, .index it b i, _, _, hl, h' => by
    simp only [absLoc, Option.map_eq_some_iff] at hl
    obtain ⟨l', hb, rfl⟩ := hl
    simp only [Loc.resolveT] at h'
    obtain ⟨r', hr', h'⟩ := tbind_ok_inv h'
    obtain ⟨x, hx, h'⟩ := tbind_ok_inv h'
    obtain ⟨_, _, h'⟩ := tbind_ok_inv h'
    cases h'
    exact (absSPath_sound hr hf b hb hr').index (ofO_is hr hf hx)

end

/-- The local computed for a memory path points to its object. -/
theorem absMPath_sound (hr : Rep σ₀ ρ σ.env) {R : RefTy} {p : MPath C Γ (.ref R)}
    {r : HRef σ.H R} (h : p.mvalT σ = .ok r) {j : Idx Γ₀ (.mem R)} (hj : absMPath ρ p = some j) :
    ∃ r₀ : HRef σ₀.H R, (TEnv.get j σ₀.env : Option (HRef σ₀.H R)) = some r₀ ∧ r₀.id = r.id := by
  cases p with
  | var i hm =>
    simp only [MPath.mvalT] at h
    split at h
    · rename_i r' hi; cases h; exact hr _ i j hj _ hi
    · cases h
  | loc => cases hj

/-- The object computed for a memory path names its identity. -/
theorem absObj_sound (hr : Rep σ₀ ρ σ.env) {R : RefTy} {p : MPath C Γ (.ref R)}
    {r : HRef σ.H R} (h : p.mvalT σ = .ok r) : (absObj ρ p).Is σ₀ r.id := by
  cases p with
  | var i hm =>
    unfold absObj
    dsimp only
    split
    · rename_i j hj; exact absMPath_sound hr h hj
    · trivial
  | loc => trivial

/-- **The memory location of a path is its address.** -/
theorem absMLoc_sound (hr : Rep σ₀ ρ σ.env) (hf : Fixed σ₀ σ) {T : Ty} {l : MLoc C Γ T}
    {a : MAddr σ.H T} (h : l.addrT σ = .ok a) : (absMLoc ρ l).Is σ₀ a := by
  cases l with
  | field b f hh =>
    simp only [MLoc.addrT] at h
    obtain ⟨r, hb, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨rfl, absObj_sound hr hb, rfl⟩
  | index a b i =>
    simp only [MLoc.addrT] at h
    obtain ⟨r, hb, h⟩ := tbind_ok_inv h
    obtain ⟨x, hx, h⟩ := tbind_ok_inv h
    cases h
    refine ⟨rfl, absObj_sound hr hb, ?_⟩
    show FKey.Is σ₀ (.ofO (absVal ρ i)) x
    cases ho : FKey.ofO (absVal ρ i) with
    | any => trivial
    | «at» v => exact ofO_is hr hf hx v ho

/-- The arguments of a call, known as the callee's parameters. -/
theorem absArgs_sound (hr : Rep σ₀ ρ σ.env) (hf : Fixed σ₀ σ) : {ps : Ctx} →
    (as : Args C Γ ps) → {a : TEnv C σ.H ps} → as.evalT σ = .ok a → Rep σ₀ (absArgs ρ as) a
  | _, .nil, _, _ => fun _ i => nomatch i
  | _, .snoc as _ _ e, a, h => by
    change (Args.evalT σ as >>= fun r => e.evalT σ >>= fun v => pure (v, r)) = .ok a at h
    obtain ⟨r, h₁, h⟩ := tbind_ok_inv h
    obtain ⟨v, h₂, h⟩ := tbind_ok_inv h
    cases h
    exact Rep.push (t := .val _) (x := absVal ρ e) (fun _ hs => absVal_sound hr hf hs h₂)
      (absArgs_sound hr hf as h₁)
  | _, .snocStorage as _ _ p, a, h => by
    change (Args.evalT σ as >>= fun r => p.resolveT σ >>= fun v => pure (some v, r)) = .ok a at h
    obtain ⟨r, h₁, h⟩ := tbind_ok_inv h
    obtain ⟨v, h₂, h⟩ := tbind_ok_inv h
    cases h
    exact Rep.push (t := .alias _) (x := absSPath ρ p)
      (fun _ hl _ hv => by cases hv; exact absSPath_sound hr hf p hl h₂) (absArgs_sound hr hf as h₁)
  | _, .snocMemory as _ _ p, a, h => by
    change (Args.evalT σ as >>= fun r => p.mvalT σ >>= fun v => pure (some v, r)) = .ok a at h
    obtain ⟨r, h₁, h⟩ := tbind_ok_inv h
    obtain ⟨v, h₂, h⟩ := tbind_ok_inv h
    cases h
    exact Rep.push (t := .mem _) (x := absMPath ρ p)
      (fun _ hj _ hv => by cases hv; exact absMPath_sound hr h₂ hj) (absArgs_sound hr hf as h₁)

end Paths

/-! ## Each write is at a place of its footprint -/

section Ops

variable {ρ : AEnv C Γ₀ Γ} {σ : State C Γ} {F : LoopFrame C Γ₀}

/-- The surroundings stay the same through a kept change. -/
theorem Fixed.keeps {τ : State C Δ} (hf : Fixed σ₀ σ) (h : Keeps σ₀ F σ τ) : Fixed σ₀ τ :=
  ⟨h.tx.trans hf.tx, h.bal.trans hf.bal⟩

/-- A frame of one storage location is one where the location is known. -/
theorem oneStore_some {T : Ty} {l : Option (FLoc C Γ₀ T)} (h : oneStore l = some F) :
    ∃ l', l = some l' ∧ F = ⟨[⟨T, l'⟩], []⟩ := by
  simp only [oneStore, Option.map_eq_some_iff] at h
  obtain ⟨l', hl, rfl⟩ := h
  exact ⟨l', hl, rfl⟩

/-- One storage write, at a place of the location named. -/
theorem keeps_save {T : Ty} {l : Option (FLoc C Γ₀ T)} (hF : oneStore l = some F) {r : SRef C T}
    (hr : ∀ l', l = some l' → l'.At σ₀ r.labels) {v : SVal T} {st : Storage C}
    (h : σ.storage.save r v = some st) : Keeps σ₀ F σ (σ.withStorage st) := by
  obtain ⟨l', hl, rfl⟩ := oneStore_some hF
  exact Keeps.withStorage σ (KeptSt.save List.mem_cons_self (hr l' hl) h)

/-- One memory write, at a place of the location named. -/
theorem keeps_mem {T : Ty} {m : FMem C Γ₀} {a : MAddr σ.H T} (ha : m.Is σ₀ a) {v : MVal σ.H T}
    {hp : Heap σ.H} (h : σ.heap.writeAddr a v = some hp) :
    Keeps σ₀ ⟨[], [m]⟩ σ (σ.withHeap hp) :=
  Keeps.withHeap σ (KeptMem.write List.mem_cons_self ha h)

/-- `bank.total += v;` at a resolved place writes that place. -/
theorem opStoreT_foot {p : PrimTy} {l : Option (FLoc C Γ₀ (.prim p))} (hF : oneStore l = some F)
    {op : BinOp} {r : SRef C (.prim p)} (hr : ∀ l', l = some l' → l'.At σ₀ r.labels)
    {v : p.Denote} {o : Out C σ.H Γ} (h : opStoreT σ op r v = .ok o) :
    Keeps σ₀ F σ o.st ∧ ∀ d W, TLocAgree d W σ.env o.st.env := by
  unfold opStoreT at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨st, hs, h⟩ := tbind_ok_inv h
  cases h
  exact ⟨keeps_save hF hr (TRes.ofOpt_ok hs), fun _ _ => TLocAgree.refl _⟩

/-- `p.balance += v;` at a resolved address writes that address. -/
theorem opMemT_foot {p : PrimTy} {m : FMem C Γ₀} {op : BinOp} {a : MAddr σ.H (.prim p)}
    (ha : m.Is σ₀ a) {v : p.Denote} {o : Out C σ.H Γ} (h : opMemT σ op a v = .ok o) :
    Keeps σ₀ ⟨[], [m]⟩ σ o.st ∧ ∀ d W, TLocAgree d W σ.env o.st.env := by
  unfold opMemT at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨hp, hs, h⟩ := tbind_ok_inv h
  cases h
  exact ⟨keeps_mem ha (TRes.ofOpt_ok hs), fun _ _ => TLocAgree.refl _⟩

/-- `bank.total++;` at a resolved place writes that place. -/
theorem bumpStoreT_foot {p : PrimTy} {l : Option (FLoc C Γ₀ (.prim p))} (hF : oneStore l = some F)
    {op : IncDec} {r : SRef C (.prim p)} (hr : ∀ l', l = some l' → l'.At σ₀ r.labels)
    {o : Out C σ.H Γ} {w : p.Denote} (h : bumpStoreT σ op r = .ok (o, w)) :
    Keeps σ₀ F σ o.st ∧ ∀ d W, TLocAgree d W σ.env o.st.env := by
  unfold bumpStoreT at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨st, hs, h⟩ := tbind_ok_inv h
  cases h
  exact ⟨keeps_save hF hr (TRes.ofOpt_ok hs), fun _ _ => TLocAgree.refl _⟩

/-- `p.balance++;` at a resolved address writes that address. -/
theorem bumpMemT_foot {p : PrimTy} {m : FMem C Γ₀} {op : IncDec} {a : MAddr σ.H (.prim p)}
    (ha : m.Is σ₀ a) {o : Out C σ.H Γ} {w : p.Denote} (h : bumpMemT σ op a = .ok (o, w)) :
    Keeps σ₀ ⟨[], [m]⟩ σ o.st ∧ ∀ d W, TLocAgree d W σ.env o.st.env := by
  unfold bumpMemT at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨hp, hs, h⟩ := tbind_ok_inv h
  cases h
  exact ⟨keeps_mem ha (TRes.ofOpt_ok hs), fun _ _ => TLocAgree.refl _⟩

/-- A compound assignment writes the place its frame names. -/
theorem storeT_foot (hr : Rep σ₀ ρ σ.env) (hf : Fixed σ₀ σ) {p : PrimTy} {op : BinOp}
    {l : OpLoc C Γ p} (hF : footOp ρ l = some F) {v : p.Denote} {o : Out C σ.H Γ}
    (h : l.storeT σ op v = .ok o) :
    Keeps σ₀ F σ o.st ∧ ∀ d, TLocAgree d (l.writesAt d) σ.env o.st.env := by
  cases l with
  | «local» i =>
    simp only [OpLoc.storeT] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨Keeps.env σ _, fun _ => TLocAgree.set i _ _⟩
  | root r hh =>
    obtain ⟨h₁, h₂⟩ := opStoreT_foot hF
      (fun _ hl => absLoc_sound (ρ := ρ) hr hf (.root r hh) hl rfl) h
    exact ⟨h₁, fun _ => h₂ _ _⟩
  | field b f hh =>
    simp only [OpLoc.storeT] at h
    obtain ⟨r, hb, h⟩ := tbind_ok_inv h
    obtain ⟨h₁, h₂⟩ := opStoreT_foot hF (fun _ hl => absLoc_sound hr hf _ hl hb) h
    exact ⟨h₁, fun _ => h₂ _ _⟩
  | index it b i =>
    simp only [OpLoc.storeT] at h
    obtain ⟨r, hb, h⟩ := tbind_ok_inv h
    obtain ⟨h₁, h₂⟩ := opStoreT_foot hF (fun _ hl => absLoc_sound hr hf _ hl hb) h
    exact ⟨h₁, fun _ => h₂ _ _⟩
  | mfield b f hh =>
    simp only [OpLoc.storeT] at h
    obtain ⟨r, hb, h⟩ := tbind_ok_inv h
    cases hF
    obtain ⟨h₁, h₂⟩ := opMemT_foot (absMLoc_sound hr hf hb) h
    exact ⟨h₁, fun _ => h₂ _ _⟩
  | mindex a b i =>
    simp only [OpLoc.storeT] at h
    obtain ⟨r, hb, h⟩ := tbind_ok_inv h
    cases hF
    obtain ⟨h₁, h₂⟩ := opMemT_foot (absMLoc_sound hr hf hb) h
    exact ⟨h₁, fun _ => h₂ _ _⟩

/-- An increment writes the place its frame names. -/
theorem bumpT_foot (hr : Rep σ₀ ρ σ.env) (hf : Fixed σ₀ σ) {p : PrimTy} {op : IncDec}
    {l : OpLoc C Γ p} (hF : footOp ρ l = some F) {o : Out C σ.H Γ} {w : p.Denote}
    (h : l.bumpT σ op = .ok (o, w)) :
    Keeps σ₀ F σ o.st ∧ ∀ d, TLocAgree d (l.writesAt d) σ.env o.st.env := by
  cases l with
  | «local» i =>
    simp only [OpLoc.bumpT] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨Keeps.env σ _, fun _ => TLocAgree.set i _ _⟩
  | root r hh =>
    obtain ⟨h₁, h₂⟩ := bumpStoreT_foot hF
      (fun _ hl => absLoc_sound (ρ := ρ) hr hf (.root r hh) hl rfl) h
    exact ⟨h₁, fun _ => h₂ _ _⟩
  | field b f hh =>
    simp only [OpLoc.bumpT] at h
    obtain ⟨r, hb, h⟩ := tbind_ok_inv h
    obtain ⟨h₁, h₂⟩ := bumpStoreT_foot hF (fun _ hl => absLoc_sound hr hf _ hl hb) h
    exact ⟨h₁, fun _ => h₂ _ _⟩
  | index it b i =>
    simp only [OpLoc.bumpT] at h
    obtain ⟨r, hb, h⟩ := tbind_ok_inv h
    obtain ⟨h₁, h₂⟩ := bumpStoreT_foot hF (fun _ hl => absLoc_sound hr hf _ hl hb) h
    exact ⟨h₁, fun _ => h₂ _ _⟩
  | mfield b f hh =>
    simp only [OpLoc.bumpT] at h
    obtain ⟨r, hb, h⟩ := tbind_ok_inv h
    cases hF
    obtain ⟨h₁, h₂⟩ := bumpMemT_foot (absMLoc_sound hr hf hb) h
    exact ⟨h₁, fun _ => h₂ _ _⟩
  | mindex a b i =>
    simp only [OpLoc.bumpT] at h
    obtain ⟨r, hb, h⟩ := tbind_ok_inv h
    cases hF
    obtain ⟨h₁, h₂⟩ := bumpMemT_foot (absMLoc_sound hr hf hb) h
    exact ⟨h₁, fun _ => h₂ _ _⟩

/-- `values.push(v);` writes the whole array, its length with it. -/
theorem push_foot {E : Ty} {b : SPath C Γ (.array E)} {v : Option (Src C Γ E)}
    (hF : oneStore (absSPath ρ b) = some F) (hr : Rep σ₀ ρ σ.env) (hf : Fixed σ₀ σ)
    {o : Out C σ.H Γ} (h : TRun.push b v σ = .ok o) :
    Keeps σ₀ F σ o.st ∧ ∀ d W, TLocAgree d W σ.env o.st.env := by
  simp only [TRun.push] at h
  obtain ⟨r, hb, h⟩ := tbind_ok_inv h
  have h : ∃ x : Option (SVal E), (if σ.storage.full r then .error .exhausted else
      TRes.ofOpt (σ.storage.push r fun slot => some (x.getD slot)) >>= fun st =>
        pure ⟨σ.withStorage st, List.prefix_refl _⟩ : TRes (Out C σ.H Γ)) = .ok o := by
    cases v with
    | none => exact ⟨none, h⟩
    | some e =>
      obtain ⟨w, _, h⟩ := tbind_ok_inv h
      exact ⟨some w.strip, h⟩
  obtain ⟨x, h⟩ := h
  split at h
  · cases h
  · obtain ⟨st, hs, h⟩ := tbind_ok_inv h
    cases h
    obtain ⟨w, hw⟩ := Storage.push_save (TRes.ofOpt_ok hs)
    exact ⟨keeps_save hF (fun _ hl => absSPath_sound hr hf b hl hb) hw,
      fun _ _ => TLocAgree.refl _⟩

/-- Entering a call with no memory return declares its returns on the frame. -/
theorem enterT_env {rs ps Γ' : Ctx} (ret : CallRet Γ rs Γ') (hm : ret.noMem = true)
    (τ : State C ps) {ρ' : AEnv C Γ₀ ps} (h : Rep σ₀ ρ' τ.env) :
    Rep σ₀ (ρ'.under (Ext.append ps rs)) (ret.enterT τ).st.env := by
  have binders : ∀ {ρr : Ctx} (bs : RetBinders ρr), bs.noMem = true →
      Rep σ₀ (ρ'.under (Ext.append ps ρr)) (bs.enterT τ).st.env := by
    intro ρr bs
    induction bs with
    | nil => intro _; exact h
    | snoc bs p x ih => intro hb; exact Rep.push (AVal.true_unknown (.val p) _) (ih hb)
    | snocMem => intro hb; cases hb
  cases ret with
  | none => exact h
  | val p => exact Rep.push (AVal.true_unknown (.val p) _) h
  | storage R => exact Rep.push (AVal.true_unknown (.alias R) _) h
  | rets bs => exact binders bs hm
  | mem => cases hm

end Ops

end Solidity.LoopFrames
