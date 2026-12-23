import Solidity.MachineSpec.ObligationRun.Ledger
import Solidity.MachineSpec.ObligationRun.Pieces

/-!
# Terms that read no more than a clause names

`Sees K F L σ τ` says what two states share: the state variables of `K`, the
ledger's entries, the funds, `this`, the transaction if `F` holds, and the locals
named in `L`. A term that denotes the same in any two such states, in whatever
contexts it is resolved, is `Blind`. Here the terms a clause compiles to, symbol by symbol.
-/

namespace Solidity.MachineSpec

open Semantics

variable {C : Contract}

/-- Two readings agree: both fail, or both return and their results are related. -/
def Agree {α β : Type} (R : α → β → Prop) : Except String α → Except String β → Prop
  | .ok a, .ok b => R a b
  | .error _, .error _ => True
  | _, _ => False

theorem Agree.bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {a : Except String α}
    {b : Except String β} {f : α → Except String γ} {g : β → Except String δ} (h : Agree R a b)
    (k : ∀ x y, R x y → Agree S (f x) (g y)) : Agree S (a >>= f) (b >>= g) := by
  cases a <;> cases b <;> first | exact k _ _ h | trivial | exact h.elim

theorem Agree.bindEq {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {a : Except String α}
    {b : Except String β} {f : α → Except String γ} {g : β → Except String δ} (h : Agree R a b)
    (k : ∀ x y, a = .ok x → R x y → Agree S (f x) (g y)) : Agree S (a >>= f) (b >>= g) := by
  cases a <;> cases b <;> first | exact k _ _ rfl h | trivial | exact h.elim

theorem Agree.same {α γ δ : Type} {S : γ → δ → Prop} (a : Except String α)
    {f : α → Except String γ} {g : α → Except String δ}
    (k : ∀ x, Agree S (f x) (g x)) : Agree S (a >>= f) (a >>= g) := by
  cases a <;> first | exact k _ | trivial

/-- Two states a clause cannot tell apart if it reads no state variable outside
`K`, no transaction field but `this` unless `F` holds, and of the locals only the
names `L`: they agree on these. Their other locals and their heaps are free. -/
structure Sees (K : Name → Prop) (F : Prop) (L : List (String × PrimTy)) {Γ Δ : NCtx}
    (σ : State C Γ.ctx) (τ : State C Δ.ctx) : Prop where
  storage : ∀ {r : Name} {T : Ty} (h : lookupBy r C.vars = some T), K r →
    σ.storage.get h = τ.storage.get h
  net : SameNet σ.net τ.net
  selfBalance : σ.selfBalance = τ.selfBalance
  self : σ.tx.selfAddress = τ.tx.selfAddress
  tx : F → σ.tx = τ.tx
  names : ∀ x p, lookupBy x L = some p → ∃ (q : PrimTy) (i : Idx Γ.ctx (.val q)) (j : Idx Δ.ctx (.val q)),
    NCtx.findAny (.ofName x) Γ = .ok ⟨_, i⟩ ∧ NCtx.findAny (.ofName x) Δ = .ok ⟨_, j⟩ ∧
      TEnv.get i σ.env = TEnv.get j τ.env

/-- The names a term is resolved to denote alike. -/
def SameTm {Γ Δ : NCtx} (σ : State C Γ.ctx) (τ : State C Δ.ctx) :
    Resolved C Γ → Resolved C Δ → Prop :=
  fun x y => (⟨x.1, x.2.denote σ⟩ : (s : Srt) × s.TDen C) = ⟨y.1, y.2.denote τ⟩

/-- A term that reads no more than `Sees K F L` keeps. -/
structure Blind (K : Name → Prop) (F : Prop) (L : List (String × PrimTy)) {k : SrtK} (t : NTm C k) : Prop where
  resolve : ∀ {Γ Δ : NCtx} {σ : State C Γ.ctx} {τ : State C Δ.ctx}, Sees K F L σ τ →
    Agree (SameTm σ τ) (t.resolve Γ) (t.resolve Δ)
  check : ∀ f, t.checkAt? = some f → ∀ {Γ Δ : NCtx} {σ : State C Γ.ctx} {τ : State C Δ.ctx},
    Sees K F L σ τ → ∀ s, Agree (fun x y => x.denote σ = y.denote τ) (f s Γ) (f s Δ)

variable {K : Name → Prop} {F : Prop} {L : List (String × PrimTy)}
  {Γ Δ : NCtx} {σ : State C Γ.ctx} {τ : State C Δ.ctx}

theorem widen_agree (text : String) {s : Srt} {x : Tm C Γ.ctx s} {y : Tm C Δ.ctx s}
    (h : x.denote σ = y.denote τ) (v : NTm.VSort) : Agree (fun x y => x.denote σ = y.denote τ)
      (NTm.widen text s v.srt x) (NTm.widen text s v.srt y) := by
  have go : ∀ {t : Srt}, Agree (fun x y => x.denote σ = y.denote τ)
      (if h : s = t then pure (h ▸ x) else sortError text s t : Except String (Tm C Γ.ctx t))
      (if h : s = t then pure (h ▸ y) else sortError text s t : Except String (Tm C Δ.ctx t)) := by
    intro t
    by_cases e : s = t
    · subst e; simp only [dite_true]; exact h
    · simp only [dif_neg e]; trivial
  rcases v with p | _ <;> cases s with
  | val q => cases q <;> first | exact go | exact congrArg (Option.map _) h
  | sv T => rcases T with _ | (_ | _ | _ | _) <;> exact go
  | _ => exact go

theorem Blind.checks {k : SrtK} {t : NTm C k} (b : Blind K F L t) (h : Sees K F L σ τ) (v : NTm.VSort) :
    Agree (fun x y => x.denote σ = y.denote τ) (t.check v.srt Γ) (t.check v.srt Δ) := by
  unfold NTm.check
  split
  · rename_i f hf; exact b.check f hf h _
  · refine (b.resolve h).bind fun x y e => ?_
    obtain ⟨u, x⟩ := x
    obtain ⟨v, y⟩ := y
    obtain ⟨rfl, e⟩ := Sigma.mk.inj e
    exact widen_agree _ (eq_of_heq e) v

/-- A term that is resolved, never checked. -/
theorem Blind.syn {k : SrtK} {t : NTm C k} (hc : t.checkAt? = none)
    (h : ∀ {Γ Δ : NCtx} {σ : State C Γ.ctx} {τ : State C Δ.ctx}, Sees K F L σ τ →
      Agree (SameTm σ τ) (t.resolve Γ) (t.resolve Δ)) : Blind K F L t :=
  ⟨h, fun _ e => by rw [hc] at e; cases e⟩

theorem Blind.pvV {x : String} {p : PrimTy} (h : lookupBy x L = some p) :
    Blind (C := C) K F L (NTerm.pv (.ofName x)) := .syn rfl fun s => by
  obtain ⟨q, i, j, hi, hj, e⟩ := s.names x p h
  show Agree _ (NCtx.findAny _ _ >>= _) (NCtx.findAny _ _ >>= _)
  rw [hi, hj]
  exact congrArg (fun v => (⟨.val q, some v⟩ : (s : Srt) × s.TDen C)) e

theorem Blind.app0 {s : Srt} (o : Op0 C s) (text : String)
    (h : ∀ g g' : State C [], g.selfBalance = g'.selfBalance → g.tx.selfAddress = g'.tx.selfAddress →
      (F → g.tx = g'.tx) → o.denote g = o.denote g') : Blind K F L (NTm.app0 o text) :=
  .syn rfl fun {_ _ σ τ} s => congrArg (Sigma.mk _) (h σ.glob τ.glob s.selfBalance s.self s.tx)

theorem Blind.app1 {s : Srt} (o : Op1 C (.val .uint) s) {x : NTerm C} (b : Blind K F L x) (text : String)
    (h : ∀ g g' : State C [], SameNet g.net g'.net → o.denote g = o.denote g') :
    Blind K F L (NTm.app1 o x text) :=
  .syn rfl fun {_ _ σ τ} s => (b.checks s (.prim .uint)).bind fun x y e =>
    congrArg (Sigma.mk _) (show o.denote _ _ = o.denote _ _ by rw [e, h σ.glob τ.glob s.net])

theorem Agree.ok {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    Agree R (pure a) (pure b) := h

/-- Two values of one sort, denoted. -/
def SamePair {Γ Δ : NCtx} (σ : State C Γ.ctx) (τ : State C Δ.ctx) :
    ((v : NTm.VSort) × Tm C Γ.ctx v.srt × Tm C Γ.ctx v.srt) →
    ((v : NTm.VSort) × Tm C Δ.ctx v.srt × Tm C Δ.ctx v.srt) → Prop :=
  fun x y => (⟨x.1, x.2.1.denote σ, x.2.2.denote σ⟩ : (v : NTm.VSort) × v.srt.TDen C × v.srt.TDen C) =
    ⟨y.1, y.2.1.denote τ, y.2.2.denote τ⟩

theorem Blind.resolveV {t : NTerm C} (b : Blind K F L t) (h : Sees K F L σ τ) :
    Agree (fun x y => (⟨x.1, x.2.denote σ⟩ : (v : NTm.VSort) × v.srt.TDen C) = ⟨y.1, y.2.denote τ⟩)
      (t.resolveV Γ) (t.resolveV Δ) := by
  refine (b.resolve h).bind fun x y e => ?_
  obtain ⟨u, x⟩ := x
  obtain ⟨v, y⟩ := y
  obtain ⟨rfl, e⟩ := Sigma.mk.inj e
  have e := eq_of_heq e
  cases u <;> first | trivial | exact congrArg (Sigma.mk _) e

theorem Blind.pair {a b : NTerm C} (ha : Blind K F L a) (hb : Blind K F L b) (h : Sees K F L σ τ) :
    Agree (SamePair σ τ) (NTm.resolvePairV a b Γ) (NTm.resolvePairV a b Δ) := by
  unfold NTm.resolvePairV
  split
  · refine (hb.resolveV h).bind fun x y e => ?_
    obtain ⟨u, x⟩ := x
    obtain ⟨v, y⟩ := y
    obtain ⟨rfl, e⟩ := Sigma.mk.inj e
    exact (ha.checks h _).bind fun x' y' e' =>
      congrArg (Sigma.mk _) (Prod.ext e' (eq_of_heq e))
  · refine (ha.resolveV h).bind fun x y e => ?_
    obtain ⟨u, x⟩ := x
    obtain ⟨v, y⟩ := y
    obtain ⟨rfl, e⟩ := Sigma.mk.inj e
    have e := eq_of_heq e
    dsimp only
    split
    · exact (hb.checks h _).bind fun x' y' e' => congrArg (Sigma.mk _) (Prod.ext e e')
    · refine (hb.resolve h).bind fun x' y' e' => ?_
      obtain ⟨q, x'⟩ := x'
      obtain ⟨r, y'⟩ := y'
      obtain ⟨rfl, e'⟩ := Sigma.mk.inj e'
      have e' := eq_of_heq e'
      have rest : Agree (SamePair σ τ) (do pure ⟨u, x, ← NTm.widen b.text q u.srt x'⟩)
          (do pure ⟨u, y, ← NTm.widen b.text q u.srt y'⟩) :=
        (widen_agree _ e' u).bind fun _ _ k => congrArg (Sigma.mk _) (Prod.ext e k)
      rcases u with (_ | _ | _) | _ <;> cases q <;>
        first | exact rest | exact congrArg (Sigma.mk NTm.VSort.kint) (Prod.ext (congrArg (Option.map _) e) e')

theorem Blind.eq {a b : NTerm C} (ha : Blind K F L a) (hb : Blind K F L b) (h : Sees K F L σ τ) :
    Agree (fun φ ψ => holds σ φ ↔ holds τ ψ) (NRead.eq a b Γ) (NRead.eq a b Δ) := by
  refine (ha.pair hb h).bind fun x y e => ?_
  obtain ⟨u, x, x'⟩ := x
  obtain ⟨v, y, y'⟩ := y
  obtain ⟨rfl, e⟩ := Sigma.mk.inj e
  obtain ⟨e, e'⟩ := Prod.mk.inj (eq_of_heq e)
  cases u with
  | prim => show x.denote σ = x'.denote σ ↔ y.denote τ = y'.denote τ; rw [e, e']
  | kint =>
    show (do some (BinOp.eqB.cmpZ (← x.denote σ) (← x'.denote σ))) = some true ↔
      (do some (BinOp.eqB.cmpZ (← y.denote τ) (← y'.denote τ))) = some true
    rw [e, e']

theorem Blind.binop (op : BinOp) {a b : NTerm C} (ha : Blind K F L a) (hb : Blind K F L b) :
    Blind K F L (NTerm.binop op a b) := .syn rfl fun h => by
  refine (ha.pair hb h).bind fun x y e => ?_
  obtain ⟨u, x, x'⟩ := x
  obtain ⟨v, y, y'⟩ := y
  obtain ⟨rfl, e⟩ := Sigma.mk.inj e
  obtain ⟨e, e'⟩ := Prod.mk.inj (eq_of_heq e)
  cases u <;> dsimp only <;> repeat' split
  all_goals first
    | trivial
    | (refine congrArg (Sigma.mk _) ?_; simp only [Tm.denote, Op2.denote]; rw [e, e'])

theorem Blind.unop (op : UnOp) {a : NTerm C} (ha : Blind K F L a) : Blind K F L (NTerm.unop op a) :=
  .syn rfl fun {_ _ σ τ} h => by
    show Agree _ (NTm.resolveVal a _ >>= _) (NTm.resolveVal a _ >>= _)
    refine Agree.bind (R := fun x y => (⟨x.1, x.2.denote σ⟩ : (p : PrimTy) × Option p.Denote) =
      ⟨y.1, y.2.denote τ⟩) ((ha.resolve h).bind fun x y e => ?_) fun x y e => ?_
    · obtain ⟨u, x⟩ := x
      obtain ⟨v, y⟩ := y
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      cases u <;> first | trivial | exact congrArg (Sigma.mk _) (eq_of_heq e)
    · obtain ⟨u, x⟩ := x
      obtain ⟨v, y⟩ := y
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      dsimp only
      split
      · exact congrArg (Sigma.mk _) (congrArg (Option.bind · _) (eq_of_heq e))
      · trivial

theorem Blind.num (n : Int) : Blind (C := C) K F L (NTerm.num n) where
  resolve _ := Agree.same _ fun _ => rfl
  check f hf _ _ _ _ _ s := by
    cases hf
    cases s <;> first | exact Agree.same _ fun _ => rfl | exact rfl | trivial

/-- The location is under a state variable of `K`. -/
def RootIn (K : Name → Prop) {T : Ty} : SLoc C T → Prop
  | .ref r => K r.root
  | .dangling _ _ => True

theorem RootIn.app {T U : Ty} {l : SLoc C T} (h : RootIn K l) (p : Path T U) :
    RootIn K (ObsLoc.app l p) := by
  cases l <;> exact h

theorem Sees.word (h : Sees K F L σ τ) {P : PrimTy} {l : SLoc C (.prim P)} (hl : RootIn K l) :
    σ.storage.obs.word l = τ.storage.obs.word l := by
  cases l with
  | ref r => rw [Storage.obs_word_ref, Storage.obs_word_ref, h.storage r.hroot hl]
  | dangling => rfl

theorem Sees.len (h : Sees K F L σ τ) {E : Ty} {l : SLoc C (.ref (.array E))} (hl : RootIn K l) :
    σ.storage.obs.len l = τ.storage.obs.len l := by
  cases l with
  | ref r => rw [Storage.obs_len_ref, Storage.obs_len_ref, h.storage r.hroot hl]
  | dangling => rfl

/-- A path of the contract's storage denotes a location under `K`. -/
def Rooted (K : Name → Prop) (σ : State C Γ.ctx) : Resolved C Γ → Prop
  | ⟨.path _, x⟩ => RootIn K (x.denote σ)
  | _ => True

/-- A path that reads no more than `Sees` keeps, under a state variable of `K`. -/
structure BlindPath (K : Name → Prop) (F : Prop) (L : List (String × PrimTy)) (p : NPTerm C) : Prop
    extends Blind K F L p where
  rooted : ∀ {Γ : NCtx} (σ : State C Γ.ctx) {x}, p.resolve Γ = .ok x → Rooted K σ x

theorem Blind.root (x : Name) : Blind (C := C) K F L (NPTerm.root x) := .syn rfl fun _ => by
  show Agree _ (match h : C.rootType x with | some _ => _ | none => _)
    (match h : C.rootType x with | some _ => _ | none => _)
  split <;> first | exact rfl | trivial

theorem Blind.field {p : NPTerm C} (hp : Blind K F L p) (f : Name) : Blind K F L (NPTerm.field p f) :=
  .syn rfl fun {_ _ σ τ} h => by
    refine (hp.resolve h).bind fun x y e => ?_
    obtain ⟨u, x⟩ := x
    obtain ⟨v, y⟩ := y
    obtain ⟨rfl, e⟩ := Sigma.mk.inj e
    replace e : x.denote σ = y.denote τ := eq_of_heq e
    cases u with
    | path T | spath _ T => cases T with
      | prim => trivial
      | ref R => cases R with
        | struct s =>
          refine Agree.same _ fun z => ?_
          exact congrArg (Sigma.mk _) (congrArg (fun d => ObsLoc.app d (.field z.2.down .nil)) e)
        | _ => trivial
    | _ => trivial

theorem Blind.at {p : NPTerm C} {i : NTerm C} (hp : Blind K F L p) (hi : Blind K F L i) :
    Blind K F L (NPTerm.at p i) := .syn rfl fun {_ _ σ τ} h => by
  refine (hp.resolve h).bind fun x y e => ?_
  obtain ⟨u, x⟩ := x
  obtain ⟨v, y⟩ := y
  obtain ⟨rfl, e⟩ := Sigma.mk.inj e
  replace e : x.denote σ = y.denote τ := eq_of_heq e
  cases u with
  | path T => cases T with
    | prim => trivial
    | ref R =>
      dsimp only
      split
      · rename_i k V it _
        refine (hi.checks h (.prim k)).bind fun a b (k' : a.denote σ = b.denote τ) => ?_
        exact congrArg (Sigma.mk (Srt.path V))
            (show ObsLoc.app (x.denote σ) (Path.index it ((a.denote σ).getD _)) =
              ObsLoc.app (y.denote τ) (Path.index it ((b.denote τ).getD _)) by rw [e, k'])
      · trivial
  | _ => trivial

theorem BlindPath.root {x : Name} (hx : K x) : BlindPath (C := C) K F L (NPTerm.root x) where
  toBlind := .root x
  rooted {Γ} σ y h := by
    change (match h : C.rootType x with | some _ => _ | none => _) = _ at h
    split at h <;> cases h
    exact hx

theorem BlindPath.field {p : NPTerm C} (hp : BlindPath K F L p) (f : Name) :
    BlindPath K F L (NPTerm.field p f) where
  toBlind := hp.toBlind.field f
  rooted {Γ} σ y h := by
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hr := hp.rooted σ hx
    split at h
    · obtain ⟨z, -, h⟩ := bind_ok h
      cases h; exact RootIn.app (K := K) hr _
    · obtain ⟨z, -, h⟩ := bind_ok h
      cases h; trivial
    · cases h

theorem BlindPath.at {p : NPTerm C} {i : NTerm C} (hp : BlindPath K F L p) (hi : Blind K F L i) :
    BlindPath K F L (NPTerm.at p i) where
  toBlind := hp.toBlind.at hi
  rooted {Γ} σ y h := by
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hr := hp.rooted σ hx
    split at h
    · split at h
      · obtain ⟨z, -, h⟩ := bind_ok h
        cases h; exact RootIn.app (K := K) hr _
      · cases h
    · cases h

theorem BlindPath.find {p : NPTerm C} (hp : BlindPath K F L p) : Blind K F L (NTerm.find .storage p) :=
  .syn rfl fun {_ _ σ τ} h => by
    refine (hp.resolve h).bindEq fun x y hx e => ?_
    have hr := hp.rooted σ hx
    obtain ⟨u, x⟩ := x
    obtain ⟨v, y⟩ := y
    obtain ⟨rfl, e⟩ := Sigma.mk.inj e
    have e := eq_of_heq e
    cases u with
    | path T => cases T with
      | prim => exact congrArg (Sigma.mk _) (show some (σ.storage.obs.word _) = some (τ.storage.obs.word _) by
          rw [← e, h.word hr])
      | ref => trivial
    | _ => trivial

theorem BlindPath.len {p : NPTerm C} (hp : BlindPath K F L p) : Blind K F L (NTerm.len .storage p) :=
  .syn rfl fun {Γ Δ σ τ} h => by
    have hq : Agree (fun (x : (E : Ty) × Tm C Γ.ctx (.path (.ref (.array E)))) y =>
        (⟨x.1, x.2.denote σ⟩ : (E : Ty) × (Srt.path (.ref (.array E))).TDen C) = ⟨y.1, y.2.denote τ⟩ ∧
          RootIn K (x.2.denote σ))
        (p.arrayPath Γ) (p.arrayPath Δ) := by
      refine (hp.resolve h).bindEq fun x y hx e => ?_
      have hr := hp.rooted σ hx
      obtain ⟨u, x⟩ := x
      obtain ⟨v, y⟩ := y
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      cases u with
      | path T => cases T with
        | prim => trivial
        | ref R => cases R <;> first | trivial | exact ⟨congrArg (Sigma.mk _) (eq_of_heq e), hr⟩
      | _ => trivial
    show Agree _ (p.arrayPath Γ >>= _) (p.arrayPath Δ >>= _)
    refine hq.bind fun x y ⟨e, hr⟩ => ?_
    obtain ⟨u, x⟩ := x
    obtain ⟨v, y⟩ := y
    obtain ⟨rfl, e⟩ := Sigma.mk.inj e
    exact congrArg (Sigma.mk _) (show lenW (σ.storage.obs.len (x.denote σ)) =
      lenW (τ.storage.obs.len (y.denote τ)) by rw [← eq_of_heq e, h.len hr])

end Solidity.MachineSpec
