import Solidity.Calculus.CloseScoped.Leaf
import Solidity.Taclets.Remaining.DynamicCube.Storage

/-! A leaf's updates one at a time, on `(storage, memory, locals)`: `Run st M ℓ φ` says
`φ` holds in every state with those three parts, and each rule steps over one update
under the diamond, asking for what its right-hand side returns. -/

namespace Solidity.DynamicCube

open Semantics

variable {C : Contract} {Γ : Ctx}

/-- A state's memory. -/
def memOf (σ : State C Γ) : Mem := ⟨σ.H, σ.heap⟩

/-- A state with storage `st`, memory `M` and locals `ℓ`. -/
def On (st : Storage C) (M : Mem) (ℓ : LocsV C Γ) (σ : State C Γ) : Prop :=
  σ.storage = st ∧ memOf σ = M ∧ σ.locV = ℓ

/-- `φ` in every such state. -/
def Run (st : Storage C) (M : Mem) (ℓ : LocsV C Γ) (φ : Fml C Γ) : Prop :=
  ∀ σ, On st M ℓ σ → holds σ φ

/-- `t` returns `v` in every such state (`v` a value of a sort that does not
depend on the heap typing). -/
def Ev (st : Storage C) (M : Mem) (ℓ : LocsV C Γ) {s : Srt} (t : Tm C Γ s) (v : ∀ H, s.Den C H) :
    Prop :=
  ∀ σ, On st M ℓ σ → t.eval σ = some (v σ.H)

/-- A right-hand side returns `v`. -/
def REv (st : Storage C) (M : Mem) (ℓ : LocsV C Γ) {t : LTy} (r : Rhs C Γ t) (v : t.VDen C) :
    Prop :=
  ∀ σ, On st M ℓ σ → r.eval σ = some v

variable {st : Storage C} {M : Mem} {ℓ : LocsV C Γ}

/-! ## Terms -/

theorem ev_lit {p : PrimTy} (v : p.Denote) : Ev st M ℓ (.app0 (.lit v)) fun _ => v :=
  fun _ _ => rfl
theorem ev_v {p : PrimTy} (i : Idx Γ (.val p)) : Ev st M ℓ (.pvV i) fun _ => ℓ _ i :=
  fun _ h => h.2.2 ▸ rfl
theorem ev_p {R : RefTy} (i : Idx Γ (.alias R)) {r : SRef C (.ref R)} (h : ℓ _ i = some r) :
    Ev st M ℓ (.pvP i) fun _ => r := fun _ hσ => by
  rw [CloseS.eval_pvP, hσ.2.2, h]
theorem ev_i {R : RefTy} (i : Idx Γ (.mem R)) {id : Nat} (h : ℓ _ i = some id) :
    Ev st M ℓ (.pvI i) fun _ => id := fun _ hσ => by
  rw [CloseS.eval_pvI, hσ.2.2, h]
theorem ev_root (r : Name) {T : Ty} (h : C.rootType r = some T) :
    Ev st M ℓ (.app0 (.root r h)) fun _ => SRef.ofRoot r h := fun _ _ => rfl

theorem ev_mat {R : RefTy} {E : Ty} (a : ArrTy R E) {i : Tm C Γ (.ident R)} {k : Tm C Γ (.val .uint)}
    {id : Nat} {n : PrimTy.uint.Denote} (hi : Ev st M ℓ i fun _ => id) (hk : Ev st M ℓ k fun _ => n) :
    Ev st M ℓ (.app2 (.mat a) i k) fun _ => .index id a n := fun σ hσ => by
  rw [CloseS.eval_mat, hi σ hσ, hk σ hσ]; rfl

theorem ev_read {p : PrimTy} {a : Tm C Γ (.addr (.prim p))} {x : MAddrT (.prim p)} {v : p.Denote}
    (ha : Ev st M ℓ a fun _ => x) (h : M.rd x = some v) :
    Ev st M ℓ (.app2 .read (.app0 .memory) a) fun _ => v := fun σ hσ => by
  obtain ⟨-, rfl, -⟩ := id hσ
  show (some σ.glob.memT).bind (fun m => (a.eval σ).bind fun y => m.readT y) = _
  rw [ha σ hσ]
  rw [← h]
  show _ = (σ.glob.memT.readT x).map _
  cases hr : σ.glob.memT.readT x with
  | none => show (σ.glob.memT.readT x) = _; rw [hr]; rfl
  | some w => show (σ.glob.memT.readT x) = _; rw [hr]; rfl

theorem ev_iread {R : RefTy} {a : Tm C Γ (.addr (.ref R))} {x : MAddrT (.ref R)} {id : Nat}
    (ha : Ev st M ℓ a fun _ => x) (h : M.rd x = some id) :
    Ev st M ℓ (.app2 .iread (.app0 .memory) a) fun _ => id := fun σ hσ => by
  obtain ⟨-, rfl, -⟩ := (⟨hσ.1, hσ.2.1, hσ.2.2⟩ : On _ _ _ σ)
  rw [CloseS.eval_iread, ha σ hσ]
  show ((σ.glob.memT.readT x).bind fun (r : HRef _ R) => some r.id) = _
  rw [← h]
  show _ = (σ.glob.memT.readT x).map _
  cases σ.glob.memT.readT x <;> rfl

theorem ev_find {p : PrimTy} {a : Tm C Γ (.path (.prim p))} {r : SRef C (.prim p)} {x : p.Denote}
    (ha : Ev st M ℓ a fun _ => r) (h : ∃ w, st.find r = some w ∧ w.view = x) :
    Ev st M ℓ (.app2 .find (.app0 .storage) a) fun _ => x := fun σ hσ => by
  obtain ⟨w, h, rfl⟩ := h
  show (some σ.storage).bind (fun s => (a.eval σ).bind fun y => (s.find y).bind fun v => some v.view) = _
  rw [ha σ hσ, hσ.1, Option.bind_some, Option.bind_some, h]; rfl

theorem ev_sfind {T : Ty} {a : Tm C Γ (.path T)} {r : SRef C T} {w : SVal T}
    (ha : Ev st M ℓ a fun _ => r) (h : st.find r = some w) :
    Ev st M ℓ (.app2 .sfind (.app0 .storage) a) fun _ => w := fun σ hσ => by
  show (some σ.storage).bind (fun s => (a.eval σ).bind fun y => s.find y) = _
  rw [ha σ hσ, hσ.1, Option.bind_some, Option.bind_some, h]

theorem ev_len {E : Ty} {a : Tm C Γ (.path (.ref (.array E)))} {r : SRef C (.ref (.array E))}
    {n : PrimTy.uint.Denote} (ha : Ev st M ℓ a fun _ => r) (h : st.len r = some n) :
    Ev st M ℓ (.app2 .len (.app0 .storage) a) fun _ => n := fun σ hσ => by
  show (some σ.storage).bind (fun s => (a.eval σ).bind fun y => s.len y) = _
  rw [ha σ hσ, hσ.1, Option.bind_some, Option.bind_some, h]

theorem ev_at {R : RefTy} {k : PrimTy} {V : Ty} (it : IndexTy R k V) {q : Tm C Γ (.path (.ref R))}
    {i : Tm C Γ (.val k)} {r : SRef C (.ref R)} {n : k.Denote} {r' : SRef C V} (hq : Ev st M ℓ q fun _ => r)
    (hi : Ev st M ℓ i fun _ => n) (h : st.atT it r n = some r') :
    Ev st M ℓ (.app2 (.at it) q i) fun _ => r' := fun σ hσ => by
  rw [CloseS.eval_at, hq σ hσ, hi σ hσ, hσ.1]; exact h

/-- An assertion's test, where it holds. -/
theorem ev_eqB (h : BinOp.eqB.accepts .uint = true) {a b : Tm C Γ (.val .uint)}
    {x : PrimTy.uint.Denote} (ha : Ev st M ℓ a fun _ => x) (hb : Ev st M ℓ b fun _ => x) :
    Ev st M ℓ (.app2 (.binop .eqB h) a b) fun _ => (true : Bool) := fun σ hσ => by
  show (a.eval σ).bind (fun x => binopT .eqB h x (b.eval σ)) = _
  rw [ha σ hσ, hb σ hσ]
  show some (decide (x.1 = x.1)) = _
  rw [decide_eq_true rfl]

theorem ev_sval {p : PrimTy} {a : Tm C Γ (.val p)} {x : p.Denote} (ha : Ev st M ℓ a fun _ => x) :
    Ev st M ℓ (.app1 .sval a) fun _ => .prim x := fun σ hσ => by
  rw [CloseS.eval_sval, ha σ hσ]; rfl
theorem ev_mval {p : PrimTy} {a : Tm C Γ (.val p)} {x : p.Denote} (ha : Ev st M ℓ a fun _ => x) :
    Ev st M ℓ (.app1 .mval a) fun _ => x := ha
theorem ev_ref {R : RefTy} {a : Tm C Γ (.ident R)} {x : Nat} (ha : Ev st M ℓ a fun _ => x) :
    Ev st M ℓ (.app1 .ref a) fun _ => x := ha
theorem ev_newArr {R : RefTy} (h : R.newArrOk = true) {a : Tm C Γ (.val .uint)}
    {n : PrimTy.uint.Denote} (ha : Ev st M ℓ a fun _ => n) :
    Ev st M ℓ (.app1 (.newArr h) a) fun _ => newArrT R n h := fun σ hσ => by
  rw [CloseS.eval_newArr, ha σ hσ]; rfl
theorem ev_copyMem {R : RefTy} {a : Tm C Γ (.ident R)} {id : Nat} {v : SVal (.ref R)}
    (ha : Ev st M ℓ a fun _ => id) (h : M.val R id = some v) :
    Ev st M ℓ (.app2 .copyMem (.app0 .memory) a) fun _ => v := fun σ hσ => by
  obtain ⟨-, rfl, -⟩ := (⟨hσ.1, hσ.2.1, hσ.2.2⟩ : On _ _ _ σ)
  show (a.eval σ).bind (fun y => (HRef.ofId? σ.H R y).bind fun r =>
    some (MVal.copyMToSt σ.heap (T := .ref R) r)) = _
  rw [ha σ hσ, ← h]
  show (HRef.ofId? σ.H R id).bind _ = (HRef.ofId? σ.H R id).map _
  cases HRef.ofId? σ.H R id <;> rfl

theorem rev_val {p : PrimTy} {t : Tm C Γ (.val p)} {x : p.Denote} (h : Ev st M ℓ t fun _ => x) :
    REv st M ℓ (.val t) x := h
theorem rev_path {R : RefTy} {t : Tm C Γ (.path (.ref R))} {x : SRef C (.ref R)}
    (h : Ev st M ℓ t fun _ => x) : REv st M ℓ (.path t) (some x) := fun σ hσ => by
  rw [CloseS.rhs_path, h σ hσ]; rfl
theorem rev_mref {R : RefTy} {t : Tm C Γ (.ident R)} {x : Nat}
    (h : Ev st M ℓ t fun _ => x) : REv st M ℓ (.mref t) (some x) := fun σ hσ => by
  rw [CloseS.rhs_mref, h σ hσ]; rfl

/-! ## Formulas -/

theorem run_tt : Run st M ℓ .tt := fun _ _ => trivial
theorem run_imp {φ ψ : Fml C Γ} (h : Run st M ℓ ψ) : Run st M ℓ (.imp φ ψ) :=
  fun σ hσ _ => h σ hσ
theorem run_eq {p : PrimTy} (i : Idx Γ (.val p)) (v : p.Denote) (h : ℓ _ i = v) :
    Run st M ℓ (.eq (.pvV i) (.app0 (.lit v))) := fun σ hσ =>
  (holds_eq_of_eval (x := v) (y := v) (by rw [CloseS.eval_pvV, hσ.2.2, h]) rfl).2 rfl

theorem run_bind {m : Modality} {x : Var} {t : LTy} {φ : Fml C (t :: Γ)}
    (h : ∀ v, Run st M (ℓ.push v) φ) : Run st M ℓ (.bind m x t φ) := fun σ hσ v =>
  h (LTy.VDen.ofT t v) (σ.push v) ⟨hσ.1, hσ.2.1, by rw [State.locV_push, hσ.2.2]⟩

/-- An update that lands. -/
theorem run_upd {Δ : Ctx} {U : Upd C Γ Δ} {φ : Fml C Δ} {m : Modality} {st' : Storage C} {M' : Mem}
    {ℓ' : LocsV C Δ} (hU : ∀ σ, On st M ℓ σ → ∃ g : GlobT C σ.H, U.applyV σ = some (g, ℓ') ∧
      g.1.storage = st' ∧ (⟨g.1.H, g.1.heap⟩ : Mem) = M')
    (h : Run st' M' ℓ' φ) : Run st M ℓ (.upd m U φ) := fun σ hσ => by
  obtain ⟨g, e, hs, hM⟩ := hU σ hσ
  refine (CloseS.holds_upd σ m U φ).2 (.inl ?_)
  rw [e]
  intro x
  refine h x.val ⟨?_, ?_, x.locV_eq⟩
  · exact (congrArg State.storage x.glob_eq).trans hs
  · exact (congrArg (fun g : State C [] => (⟨g.H, g.heap⟩ : Mem)) x.glob_eq).trans hM

theorem run_local {t : LTy} {i : Idx Γ t} {r : Rhs C Γ t} {v : t.VDen C} {m : Modality}
    {φ : Fml C Γ} {ℓ' : LocsV C Γ} (hr : REv st M ℓ r v) (hℓ : ℓ.set i v = ℓ')
    (h : Run st M ℓ' φ) : Run st M ℓ (.upd m (.snoc .nil (.local i r)) φ) :=
  run_upd (fun σ hσ => ⟨σ.globG, by
    show (r.eval σ).bind (fun v => some (σ.globG, σ.locV.set i v)) = _
    rw [hr σ hσ, hσ.2.2, ← hℓ]; rfl, hσ.1, hσ.2.1⟩) h

theorem run_pop {Δ : Ctx} {e : Ext Δ Γ} {m : Modality} {φ : Fml C Δ} {ℓ' : LocsV C Δ}
    (hℓ : ℓ.drop e = ℓ') (h : Run st M ℓ' φ) : Run st M ℓ (.upd m (.pop .nil e) φ) :=
  run_upd (fun σ hσ => ⟨σ.globG, by
    show some (σ.globG, σ.locV.drop e) = _
    rw [hσ.2.2, ← hℓ], hσ.1, hσ.2.1⟩) h

theorem run_storage {s : Tm C Γ .st} {st' : Storage C} {m : Modality} {φ : Fml C Γ}
    (hs : Ev st M ℓ s fun _ => st') (h : Run st' M ℓ φ) :
    Run st M ℓ (.upd m (.snoc .nil (.storage s)) φ) :=
  run_upd (fun σ hσ => ⟨σ.globG.withStorage st', by
    show ((s.eval σ).bind fun x => some (σ.globG.withStorage x)).bind (fun g' => some (g', σ.locV)) = _
    rw [hs σ hσ, hσ.2.2]; rfl, rfl, hσ.2.1⟩) h

theorem ev_delAt {T : Ty} {a : Tm C Γ (.path T)} {r : SRef C T} {st' : Storage C}
    (ha : Ev st M ℓ a fun _ => r) (h : st.delete r = some st') :
    Ev st M ℓ (.app2 .delAt (.app0 .storage) a) fun _ => st' := fun σ hσ => by
  show (some σ.storage).bind (fun s => (a.eval σ).bind fun y => s.delete y) = _
  rw [ha σ hσ, hσ.1, Option.bind_some, Option.bind_some, h]
theorem ev_save {T : Ty} {a : Tm C Γ (.path T)} {r : SRef C T} {x : Tm C Γ (.sv T)} {v : SVal T}
    {st' : Storage C}
    (ha : Ev st M ℓ a fun _ => r) (hx : Ev st M ℓ x fun _ => v) (h : st.write r v = some st') :
    Ev st M ℓ (.app3 .save (.app0 .storage) a x) fun _ => st' := fun σ hσ => by
  show (some σ.storage).bind (fun s => (a.eval σ).bind fun y => (x.eval σ).bind fun w =>
    s.write y w) = _
  rw [ha σ hσ, hx σ hσ, hσ.1, Option.bind_some, Option.bind_some, Option.bind_some, h]

/-- A push that does not land is onto a full array. -/
theorem full_of_push_none {E : Ty} {st : Storage C} {r : SRef C (.ref (.array E))}
    {w : SVal (.ref (.array E))} (hf : st.find r = some w) (val : SVal E → SVal E)
    (h : st.push r (fun s => some (val s)) = none) : st.full r = true := by
  unfold Storage.full
  rw [hf]
  by_cases hb : (SVal.view w : ArrView E).n + 1 < 2 ^ 256
  · unfold Storage.push at h
    simp only [hf, Option.bind_eq_bind, Option.bind_some, dif_pos hb] at h
    obtain ⟨st', hs⟩ := save_of_find hf (.array (SVec.ofList ((SVal.view w : ArrView E).elems.toList ++
      [val (pushSlot E (SVal.view w : ArrView E).shadow.toList).1]))
      (.ofList (pushSlot E (SVal.view w : ArrView E).shadow.toList).2)
      (SVec.snoc_lt_bound _ _ hb))
    rw [hs] at h; cases h
  · show (!decide _) = true
    rw [decide_eq_false hb]; rfl

/-- An empty push: it lands, or the array is full. -/
theorem run_pushSlot {E : Ty} {a : Tm C Γ (.path (.ref (.array E)))} {r : SRef C (.ref (.array E))}
    {φ : Fml C Γ} (ha : Ev st M ℓ a fun _ => r) {w : SVal (.ref (.array E))} (hf : st.find r = some w)
    (h : ∀ st', st.push r some = some st' → Run st' M ℓ φ) :
    Run st M ℓ (.upd .diamond (.snoc .nil (.storage (.app2 .pushSlot (.app0 .storage) a))) φ) := by
  have ev : ∀ σ, On st M ℓ σ →
      (Tm.app2 .pushSlot (.app0 .storage) a).eval σ = st.push r some := fun σ hσ => by
    show (some σ.storage).bind (fun s => (a.eval σ).bind fun y => s.push y some) = _
    rw [ha σ hσ, hσ.1]; rfl
  cases hp : st.push r some with
  | some st' => exact run_storage (fun σ hσ => (ev σ hσ).trans hp) (h st' hp)
  | none =>
    intro σ hσ
    refine (CloseS.holds_upd σ _ _ φ).2 (.inr ⟨rfl, ?_⟩)
    have hfull := full_of_push_none hf id hp
    have e : (Tm.app2 .pushSlot (.app0 .storage) a).exhB σ = true := by
      have : (Op2.pushSlot (C := C) (E := E)).exhB (H := σ.H) (some σ.storage) (a.eval σ) = true := by
        rw [ha σ hσ, hσ.1]; exact hfull
      simp only [Tm.exhB, Bool.or_eq_true]
      exact .inl this
    simp only [Upd.exh, Upd.exhAny, Upd.exhOk, UpdElem.exhB, e, Bool.or_true, Bool.and_self]

/-- A push of a value: it lands, or the array is full. -/
theorem run_push {E : Ty} {a : Tm C Γ (.path (.ref (.array E)))} {r : SRef C (.ref (.array E))}
    {x : Tm C Γ (.sv E)} {v : SVal E}
    {φ : Fml C Γ} (ha : Ev st M ℓ a fun _ => r) (hx : Ev st M ℓ x fun _ => v)
    {w : SVal (.ref (.array E))} (hf : st.find r = some w)
    (h : ∀ st', st.push r (fun _ => some v.strip) = some st' → Run st' M ℓ φ) :
    Run st M ℓ (.upd .diamond (.snoc .nil (.storage (.app3 .push (.app0 .storage) a x))) φ) := by
  have ev : ∀ σ, On st M ℓ σ →
      (Tm.app3 .push (.app0 .storage) a x).eval σ = st.push r (fun _ => some v.strip) := fun σ hσ => by
    show (some σ.storage).bind (fun s => (a.eval σ).bind fun y =>
      s.push y fun _ => (x.eval σ).map SVal.strip) = _
    rw [ha σ hσ, hx σ hσ, hσ.1]; rfl
  cases hp : st.push r (fun _ => some v.strip) with
  | some st' => exact run_storage (fun σ hσ => (ev σ hσ).trans hp) (h st' hp)
  | none =>
    intro σ hσ
    refine (CloseS.holds_upd σ _ _ φ).2 (.inr ⟨rfl, ?_⟩)
    have hfull := full_of_push_none hf (fun _ => v.strip) hp
    have e : (Tm.app3 .push (.app0 .storage) a x).exhB σ = true := by
      have : (Op3.push (C := C) (E := E)).exhB (H := σ.H) (some σ.storage) (a.eval σ) (x.eval σ) =
          true := by
        rw [ha σ hσ, hx σ hσ, hσ.1]; exact hfull
      simp only [Tm.exhB, Bool.or_eq_true]
      exact .inl this
    simp only [Upd.exh, Upd.exhAny, Upd.exhOk, UpdElem.exhB, e, Bool.or_true, Bool.and_self]

theorem run_write {T : Ty} {a : Tm C Γ (.addr T)} {x : Tm C Γ (.mv T)} {ad : MAddrT T} {v : MvT T}
    {M' : Mem} {m : Modality} {φ : Fml C Γ}
    (ha : Ev st M ℓ a fun _ => ad) (hx : Ev st M ℓ x fun _ => v) (hw : M.wr ad v = some M')
    (h : Run st M' ℓ φ) :
    Run st M ℓ (.upd m (.snoc .nil (.memory (.app3 .write (.app0 .memory) a x))) φ) :=
  run_upd (fun σ hσ => by
    obtain ⟨-, rfl, -⟩ := (⟨hσ.1, hσ.2.1, hσ.2.2⟩ : On _ _ _ σ)
    obtain ⟨μ, hμ, rfl⟩ := Option.map_eq_some_iff.1 hw
    refine ⟨σ.globG.withMem μ, ?_, hσ.1, rfl⟩
    show (((some σ.glob.memT).bind fun m => (a.eval σ).bind fun y => (x.eval σ).bind fun w =>
      m.writeT y w).bind fun x => some (σ.globG.withMem x)).bind (fun g' => some (g', σ.locV)) = _
    rw [ha σ hσ, hx σ hσ, hσ.2.2]
    show ((σ.glob.memT.writeT ad v).bind _).bind _ = _
    rw [show σ.glob.memT.writeT ad v = some μ from hμ]; rfl) h

/-- `x := freshId(copySt(memory, v)) ‖ memory := copySt(memory, v)`. -/
theorem run_copy {R : RefTy} {i : Idx Γ (.mem R)} (hR hR' : (Ty.ref R).mapFree = true)
    {x x' : Tm C Γ (.sv (.ref R))} {v : SVal (.ref R)} {m : Modality} {φ : Fml C Γ} {ℓ' : LocsV C Γ}
    (hx : Ev st M ℓ x fun _ => v) (hx' : Ev st M ℓ x' fun _ => v)
    (hℓ : ℓ.set i (some (M.cpId v hR)) = ℓ') (h : Run st (M.cp v hR) ℓ' φ) :
    Run st M ℓ (.upd m (.snoc (.snoc .nil (.local i (.mref (.app2 (.copy hR) (.app0 .memory) x))))
      (.memory (.app2 (.copySt hR') (.app0 .memory) x'))) φ) :=
  run_upd (fun σ hσ => by
    obtain ⟨-, rfl, -⟩ := (⟨hσ.1, hσ.2.1, hσ.2.2⟩ : On _ _ _ σ)
    refine ⟨σ.globG.withMem (σ.glob.memT.then (v.copyStToM σ.heap hR)), ?_, hσ.1, rfl⟩
    have e₁ : (Rhs.mref (.app2 (.copy hR) (.app0 .memory) x)).eval σ =
        some (some ((memOf σ).cpId v hR)) := by
      rw [CloseS.rhs_mref, CloseS.eval_copy, hx σ hσ]; rfl
    have e₂ : (Tm.app2 (.copySt hR') (.app0 .memory) x').eval σ =
        some (σ.glob.memT.then (v.copyStToM σ.heap hR)) := by
      rw [CloseS.eval_copySt, hx' σ hσ]; rfl
    show ((Option.bind _ fun v => some (σ.globG, σ.locV.set i v)).bind fun p =>
      ((Option.bind _ fun μ => some (p.1.withMem μ)).bind fun g' => some (g', p.2))) = _
    rw [e₁, e₂, hσ.2.2, ← hℓ]; rfl) h

/-! ### Fresh arrays -/

/-- `m = new uint[][2][](n)`: `n` rows of two cells, the rows different objects. -/
theorem run_new_cube {h h' : (RefTy.array Row).newArrOk = true}
    {hR hR' : (Ty.ref (.array Row)).mapFree = true} {w : (LTy.mem (.array Row)).VDen C}
    {a a' : Tm C (.mem (.array Row) :: Γ) (.val .uint)} {n : PrimTy.uint.Denote} {m : Modality}
    {φ : Fml C (.mem (.array Row) :: Γ)}
    (ha : Ev st M (ℓ.push w) a fun _ => n) (ha' : Ev st M (ℓ.push w) a' fun _ => n)
    (hn : ∀ M' m,
      M'.ln Row m = some n →
      (∀ i, i.1.toNat < n.1.toNat → ∃ r, M'.rdRow m i = some r ∧
        ∀ j, j.1.toNat < 2 → ∃ c, M'.rdCell r j = some c ∧ ∃ l, M'.lnCell c = some l) →
      (∀ i i' r r', i.1.toNat < i'.1.toNat → M'.rdRow m i = some r → M'.rdRow m i' = some r' →
        r ≠ r') →
      Run st M' (ℓ.push (some m)) φ) :
    Run st M (ℓ.push w) (.upd m (.snoc (.snoc .nil (.local .here (.mref (.app2 (.copy hR)
      (.app0 .memory) (.app1 (.newArr h) a))))) (.memory (.app2 (.copySt hR') (.app0 .memory)
        (.app1 (.newArr h') a')))) φ) :=
  have f := M.new_cube n h hR
  run_copy hR hR' (ev_newArr h ha) (ev_newArr h' ha') (CloseS.set_push_here _ _ _)
    (hn _ _ f.1 f.2.1 f.2.2)

/-- `c = new uint[](n)`: `n` zero words in a new object, what was there kept. -/
theorem run_new_cell {h h' : (RefTy.array (.prim .uint)).newArrOk = true}
    {hR hR' : (Ty.ref (.array (.prim .uint))).mapFree = true}
    {w : (LTy.mem (.array (.prim .uint))).VDen C}
    {a a' : Tm C (.mem (.array (.prim .uint)) :: Γ) (.val .uint)} {n : PrimTy.uint.Denote}
    {m : Modality} {φ : Fml C (.mem (.array (.prim .uint)) :: Γ)}
    (ha : Ev st M (ℓ.push w) a fun _ => n) (ha' : Ev st M (ℓ.push w) a' fun _ => n)
    (hn : ∀ M' c, M'.Is c (.array (.prim .uint)) → M'.lnCell c = some n →
      (∀ k, k.1.toNat < n.1.toNat → M'.rdWord c k = some (PrimTy.dflt .uint)) →
      (∀ {id : Nat} {R : RefTy}, M.Is id R → M'.Is id R ∧ id ≠ c) →
      (∀ {R : RefTy} {E : Ty} {id : Nat} {a : ArrTy R E} {i : PrimTy.uint.Denote} {x : MvT E},
        M.rd (.index id a i) = some x → M'.rd (.index id a i) = some x) →
      (∀ {E : Ty} {id : Nat} {l : PrimTy.uint.Denote}, M.ln E id = some l → M'.ln E id = some l) →
      Run st M' (ℓ.push (some c)) φ) :
    Run st M (ℓ.push w) (.upd m (.snoc (.snoc .nil (.local .here (.mref (.app2 (.copy hR)
      (.app0 .memory) (.app1 (.newArr h) a))))) (.memory (.app2 (.copySt hR') (.app0 .memory)
        (.app1 (.newArr h') a')))) φ) :=
  have f := M.new_cell n h hR
  run_copy hR hR' (ev_newArr h ha) (ev_newArr h' ha') (CloseS.set_push_here _ _ _)
    (hn _ _ f.1 f.2.1 f.2.2 (fun hi => ⟨M.cp_is _ hR hi, M.cpId_ne _ hR hi⟩) (M.cp_keep _ hR)
      (M.cp_keep_ln _ hR))

/-- `m = r`, a cube out of storage: `m` shows it. -/
theorem run_copy_cube {hR hR' : (Ty.ref (.array Row)).mapFree = true}
    {w : (LTy.mem (.array Row)).VDen C} {x x' : Tm C (.mem (.array Row) :: Γ) (.sv Cube)}
    {v : SVal Cube} {m : Modality} {φ : Fml C (.mem (.array Row) :: Γ)}
    (hx : Ev st M (ℓ.push w) x fun _ => v) (hx' : Ev st M (ℓ.push w) x' fun _ => v)
    (hn : ∀ M' m, M'.Shows m v → Run st M' (ℓ.push (some m)) φ) :
    Run st M (ℓ.push w) (.upd m (.snoc (.snoc .nil (.local .here (.mref (.app2 (.copy hR)
      (.app0 .memory) x)))) (.memory (.app2 (.copySt hR') (.app0 .memory) x'))) φ) :=
  run_copy hR hR' hx hx' (CloseS.set_push_here _ _ _) (hn _ _ (M.cp_shows v hR))

/-! ## The walk

`dc_walk` steps over the updates whose right-hand sides it can evaluate from the hypotheses
(`rdRow m i = some r`, `st.atT … = some …`, …), over an assertion taken as a premise, and
closes the assertion that is the goal.  Each step's rule is chosen by the update's shape. -/

theorem set_there {Δ : Ctx} {t u : LTy} {ℓ ℓ' : LocsV C Δ} (w : u.VDen C) (i : Idx Δ t) (v : t.VDen C)
    (h : ℓ.set i v = ℓ') : (ℓ.push w).set (.there i) v = ℓ'.push w :=
  (CloseS.set_push_there ℓ w i v).trans (congrArg (·.push w) h)

/-- The locals after one is set: the push it was. -/
macro "dc_set" : tactic =>
  `(tactic| (repeat (apply set_there)) <;> exact CloseS.set_push_here _ _ _)

/-- What a term returns. -/
macro "dc_ev" : tactic =>
  `(tactic| repeat first
    | assumption
    | exact ev_lit _ | exact ev_v _ | exact ev_p _ rfl | exact ev_i _ rfl | exact ev_root _ _
    | apply ev_iread | apply ev_read | apply ev_find | apply ev_sfind | apply ev_len
    | apply ev_at | apply ev_mat | apply ev_eqB | apply ev_sval | apply ev_ref | apply ev_mval
    | apply ev_newArr | apply ev_copyMem | rfl)

/-- What a local is set to. -/
macro "dc_rhs" : tactic =>
  `(tactic| first
    | (apply rev_val; dc_ev; done)
    | (apply rev_path; dc_ev; done)
    | (apply rev_mref; dc_ev; done))

/-- One step. -/
macro "dc_step" : tactic =>
  `(tactic| first
    | exact run_tt
    | exact run_eq _ _ rfl
    | refine run_bind fun _ => ?_
    | refine run_pop rfl ?_
    | refine run_imp ?_
    | (apply run_local; (· dc_rhs); (· dc_set)))

/-- A write to memory, by the equation that says it returns. -/
macro "dc_write " h:term : tactic =>
  `(tactic| refine run_write (by dc_ev) (by dc_ev) $h ?_)
/-- A storage saved into, by the write's equation. -/
macro "dc_save " h:term : tactic =>
  `(tactic| refine run_storage (ev_save (by dc_ev) (by dc_ev) $h) ?_)
/-- `delete`, by its equation. -/
macro "dc_delete " h:term : tactic =>
  `(tactic| refine run_storage (ev_delAt (by dc_ev) $h) ?_)

/-- As many steps as the hypotheses allow. -/
macro "dc_walk" : tactic => `(tactic| repeat dc_step)

/-- The indices the four functions write. -/
def n0 : PrimTy.uint.Denote := ⟨0, by decide⟩
def n1 : PrimTy.uint.Denote := ⟨1, by decide⟩

/-- A leaf as a run from any storage, memory and locals. -/
theorem valid_of_run {φ : Fml C []} (h : ∀ st M ℓ, Run st M ℓ φ) : φ.Valid := fun σ =>
  h _ _ _ σ ⟨rfl, rfl, rfl⟩

end Solidity.DynamicCube
