import Solidity.TokenSpec.Translate
import Solidity.TokenSpec.Reads

/-! # What the compiler makes of the token clauses -/
namespace Solidity.TokenSpec
open MappingSum Semantics
/-! ## Compiled terms -/
variable {D : Contract} {c : SpecCtx D} {M x : Name} {e : SpecExpr} {f : Bool} {r : NTm.VSort × NTerm D}
theorem cell_term (hl : lookupBy M c.locals = none) (hr : lookupBy M c.refs = none)
    (hM : D.rootType M = some MapTy) (h : (SpecExpr.index (.name M) e).term D c f = .ok r) :
    ∃ q, e.term D c = .ok q ∧ q.1 = .prim .uint ∧ r = (.prim .uint, .find c.storage (.at (.root M) q.2)) := by
  simp only [SpecExpr.term, SpecExpr.read, SpecExpr.memPath, SpecExpr.path, hl, hr, hM] at h
  cases ht : e.term D c with
  | error => rw [ht] at h; cases h
  | ok q =>
    rw [ht] at h
    by_cases k : (decide (q.1 = .prim .uint) || e.isNum) = true
    · simp [bind, Except.bind, pure, Except.pure, k] at h
      refine ⟨q, rfl, (Bool.or_eq_true_iff.mp k).elim of_decide_eq_true fun n => ?_, h.symm⟩
      cases e <;> try cases n
      simp only [SpecExpr.term] at ht; cases ht; rfl
    · simp [bind, Except.bind, pure, Except.pure, k] at h
theorem root_term (hl : lookupBy x c.locals = none) (hr : lookupBy x c.refs = none)
    (hn : c.ensures = true → c.rets.find? (·.1 == x) = none) {p} (hx : D.rootType x = some (.prim p)) :
    (SpecExpr.name x).term D c f = .ok (.prim p, .find c.storage (.root x)) := by
  simp only [SpecExpr.term, SpecExpr.read, SpecExpr.memPath, SpecExpr.path, hl, hr, hx]
  cases he : c.ensures <;> simp [he, hn] <;> rfl
/-- The private test of which operands read a ledger, and what it selects. -/
theorem ledger_exists : ∃ g : SpecExpr → Bool, (∀ a, g (.old a) = g a) ∧
    (∀ a b, g (.index a b) = false) ∧ (∀ x, g (.name x) = false) ∧
    (∀ op a b, g (.binop op a b) = (op.zArith && (g a || g b))) ∧
    ∀ (D : Contract) (c : SpecCtx D) a b f, SpecExpr.termPair D c a b f = (do
      let l ← a.term D c (f || g a || g b); let r ← b.term D c (f || g a || g b); pure (l, r)) :=
  ⟨_, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun D c a b f => by
    rw [SpecExpr.termPair]⟩
noncomputable def ledger : SpecExpr → Bool := ledger_exists.choose
variable {Γ : NCtx} {σ : State D Γ.ctx} {a b : SpecExpr}
/-- What a compiled clause says of a state. -/
def Says (c : SpecCtx D) (Γ : NCtx) (σ : State D Γ.ctx) (e : SpecExpr) (P : Prop) : Prop :=
  ∃ r φ, e.fml D c = .ok r ∧ r Γ = .ok φ ∧ (holds σ φ ↔ P)
theorem Says.both {P} (h : Says c Γ σ (.binop .and a b) P) :
    ∃ A B, Says c Γ σ a A ∧ Says c Γ σ b B ∧ (P ↔ A ∧ B) := by
  obtain ⟨r, φ, h, hr, hφ⟩ := h
  simp only [SpecExpr.fml] at h
  obtain ⟨ra, ha, h⟩ := ok_bind h
  obtain ⟨rb, hb, h⟩ := ok_bind h
  cases h
  obtain ⟨φa, hφa, hr⟩ := ok_bind hr
  obtain ⟨φb, hφb, hr⟩ := ok_bind hr
  cases hr
  exact ⟨_, _, ⟨ra, φa, ha, hφa, Iff.rfl⟩, ⟨rb, φb, hb, hφb, Iff.rfl⟩, hφ.symm⟩
theorem Says.imp {P} (h : Says c Γ σ (.imp a b) P) (hP : P) :
    ∃ A B, Says c Γ σ a A ∧ Says c Γ σ b B ∧ (A → B) := by
  obtain ⟨r, φ, h, hr, hφ⟩ := h
  simp only [SpecExpr.fml] at h
  obtain ⟨ra, ha, h⟩ := ok_bind h
  obtain ⟨rb, hb, h⟩ := ok_bind h
  cases h
  obtain ⟨φa, hφa, hr⟩ := ok_bind hr
  obtain ⟨φb, hφb, hr⟩ := ok_bind hr
  cases hr
  exact ⟨_, _, ⟨ra, φa, ha, hφa, Iff.rfl⟩, ⟨rb, φb, hb, hφb, Iff.rfl⟩, hφ.mpr hP⟩
theorem ledger_pair (a b : SpecExpr) (f : Bool) : SpecExpr.termPair D c a b f = (do
    let l ← a.term D c (f || ledger a || ledger b)
    let r ← b.term D c (f || ledger a || ledger b)
    pure (l, r)) := ledger_exists.choose_spec.2.2.2.2 D c a b f
theorem Says.eq {P} (h : Says c Γ σ (.binop .eqB a b) P) :
    ∃ ra rb, a.term D c (ledger a || ledger b) = .ok ra ∧ b.term D c (ledger a || ledger b) = .ok rb ∧
      (ra.1 ≠ .prim .bool → ∃ φ, NRead.eq ra.2 rb.2 Γ = .ok φ ∧ (holds σ φ ↔ P)) := by
  obtain ⟨r, φ, h, hr, hφ⟩ := h
  simp only [SpecExpr.fml, ledger_pair, Bool.false_or] at h
  obtain ⟨_, h', h⟩ := ok_bind h
  obtain ⟨ra, ha, h'⟩ := ok_bind h'
  obtain ⟨rb, hb, h'⟩ := ok_bind h'
  cases h'
  refine ⟨ra, rb, ha, hb, fun n => ⟨φ, ?_, hφ⟩⟩
  simp [n, bind, Except.bind, pure, Except.pure] at h
  rw [h, hr]
theorem Says.ne {P} (h : Says c Γ σ (.binop .neB a b) P) :
    ∃ ra rb, a.term D c (ledger a || ledger b) = .ok ra ∧ b.term D c (ledger a || ledger b) = .ok rb ∧
      (ra.1 ≠ .prim .bool → ∃ φ, NRead.eq ra.2 rb.2 Γ = .ok φ ∧ (¬ holds σ φ ↔ P)) := by
  obtain ⟨r, φ, h, hr, hφ⟩ := h
  simp only [SpecExpr.fml, ledger_pair, Bool.false_or] at h
  obtain ⟨_, h', h⟩ := ok_bind h
  obtain ⟨ra, ha, h'⟩ := ok_bind h'
  obtain ⟨rb, hb, h'⟩ := ok_bind h'
  cases h'
  refine ⟨ra, rb, ha, hb, fun n => ?_⟩
  simp [n, bind, Except.bind, pure, Except.pure] at h
  subst h
  obtain ⟨ψ, hψ, hr⟩ := ok_bind hr
  cases hr; exact ⟨ψ, hψ, hφ⟩
theorem binop_term {op : BinOp} (h : (SpecExpr.binop op a b).term D c f = .ok r) :
    ∃ ra rb, a.term D c (f || ledger a || ledger b) = .ok ra ∧
      b.term D c (f || ledger a || ledger b) = .ok rb ∧ r.2 = .binop op ra.2 rb.2 := by
  simp only [SpecExpr.term, ledger_pair] at h
  obtain ⟨_, h', h⟩ := ok_bind h
  obtain ⟨ra, ha, h'⟩ := ok_bind h'
  obtain ⟨rb, hb, h'⟩ := ok_bind h'
  cases h'
  refine ⟨ra, rb, ha, hb, ?_⟩
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | cases h; done | cases h; rfl
theorem Says.all {P x} (h : Says c Γ σ (.all .uint x a) P) (hP : P) :
    ∃ B : MappingSum.Word → Prop, (∀ w, B w) ∧ ∀ w, Says { c with locals := (x, .uint) :: c.locals }
      ((.ofName x, .val .uint) :: Γ) (σ.push (t := .val .uint) w) a (B w) := by
  obtain ⟨r, φ, h, hr, hφ⟩ := h
  simp only [SpecExpr.fml] at h
  by_cases k : reservedSpecName x = true
  · simp [k, bind, Except.bind] at h
  · obtain ⟨ra, ha, h⟩ := ok_bind (by simpa [k] using h)
    cases h
    obtain ⟨φa, hφa, hr⟩ := ok_bind hr
    cases hr
    exact ⟨_, hφ.mpr hP, fun w => ⟨ra, φa, ha, hφa, Iff.rfl⟩⟩
/-! ## Parties -/
variable {C : Contract} {d : FunDecl} {k : Name}
/-- Where the names of a function's clauses are read. -/
structure Scope (d : FunDecl) (c : SpecCtx D) : Prop where
  storage : c.storage = .storage
  ensures : c.ensures = true
  param : ∀ x p, (x, .prim p) ∈ d.params → (lookupBy x c.locals).isSome
  other : ∀ x, x ∉ d.params.map (·.1) → lookupBy x c.locals = none ∧ lookupBy x c.refs = none
  rets : ∀ x, x ∉ d.rets.map (·.1) → c.rets.find? (·.1 == x) = none
/-- The terms parties compile to. -/
inductive Party (k : Name) : NTerm D → Prop
  | num (n : Nat) : Party k (.num n)
  | lit (v : MappingSum.Word) : Party k (.lit v)
  | pv {x : Name} : Var.ofName x ≠ Var.ofName k → Party k (.pv (.ofName x))
  | env (e : EnvKey) : Party k (.env e)
  | root {x p} : D.rootType x = some (.prim p) → Party k (.find (.pv oldVar) (.root x))
/-- A parameter an accepted operand names is a value. -/
theorem isUint_prim {x : Name} (h : isUint C d (.name x) = true) {T} (hx : (x, T) ∈ d.params) :
    ∃ p, T = .prim p := by
  unfold isUint at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', namesRef, SpecExpr.any, SpecExpr.foldMap, Option.getD_some,
    List.any_eq_false] at h
  have := h.1.2 _ hx
  cases T <;> simp_all
theorem party_term (sc : Scope d c) {x : SpecExpr} (hx : isParty C d x = true)
    (hC : ∀ x, C.rootType x = D.rootType x)
    (hk : ∀ y, x = .name y → y ≠ k ∧ Var.ofName y ≠ Var.ofName k) (hm : k ≠ "msg") {f' r'}
    (h : (atEntry C d x).term D c f = .ok r) (h' : x.term D c.old f' = .ok r') :
    Party k r.2 ∧ r' = r ∧ (∀ f, (atEntry C d x).term D c f = .ok r) ∧
      (∀ f, (atEntry C d x).term D { c with locals := (k, .uint) :: c.locals } f = .ok r) := by
  unfold isParty at hx
  have hv : ∀ y T, x = .name y → (y, T) ∈ d.params → ∃ p, T = .prim p := fun _ _ e =>
    isUint_prim (e ▸ (Bool.and_eq_true_iff.mp hx).1)
  obtain ⟨_, hx⟩ := Bool.and_eq_true_iff.mp hx
  split at hx
  · simp only [atEntry, SpecExpr.term] at h h' ⊢
    cases h; cases h'; exact ⟨.num _, rfl, fun _ => rfl, fun _ => rfl⟩
  · simp only [atEntry, SpecExpr.term] at h h' ⊢
    obtain ⟨v, hv, h⟩ := ok_bind h
    cases h; rw [hv] at h' ⊢; cases h'
    exact ⟨.lit _, rfl, fun _ => rfl, fun _ => rfl⟩
  · rename_i x _ _
    obtain ⟨nk, nv⟩ := hk x rfl
    have look : lookupBy x ((k, PrimTy.uint) :: c.locals) = lookupBy x c.locals := if_neg nk
    have entry : atEntry C d (.name x) = if (d.params.any fun q => q.1 == x) || isThis C d (.name x)
      then .name x else .old (.name x) := rfl
    by_cases p : x ∈ d.params.map (·.1)
    · have p' : (d.params.any fun q => q.1 == x) = true := by
        obtain ⟨q, hq, e⟩ := List.mem_map.mp p; exact List.any_eq_true.mpr ⟨q, hq, beq_iff_eq.mpr e⟩
      have ha : atEntry C d (.name x) = .name x := by rw [entry, p']; rfl
      rw [ha] at h ⊢
      obtain ⟨⟨_, T⟩, hq, rfl⟩ := List.mem_map.mp p
      obtain ⟨q, rfl⟩ := hv _ T rfl hq
      obtain ⟨q, l⟩ := Option.isSome_iff_exists.mp (sc.param _ q hq)
      simp only [SpecExpr.term, SpecCtx.old, l, look] at h h' ⊢
      cases h; cases h'; exact ⟨.pv nv, rfl, fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨l, l'⟩ := sc.other x p
      have p' : (d.params.any fun q => q.1 == x) = false := Bool.eq_false_iff.mpr fun q => p (by
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp q; exact List.mem_map.mpr ⟨q, hq, beq_iff_eq.mp e⟩)
      cases th : isThis C d (.name x) with
      | true =>
        have ha : atEntry C d (.name x) = .name x := by rw [entry, th, Bool.or_true]; rfl
        rw [ha] at h ⊢
        unfold isThis undeclared at th
        obtain ⟨t, u⟩ := Bool.and_eq_true_iff.mp th
        obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp u
        have n := sc.rets x fun q => by
          obtain ⟨q, hq, e⟩ := List.mem_map.mp q
          have := List.all_eq_true.mp v q (List.mem_append_right _ hq)
          simp [e] at this
        have en := sc.ensures
        obtain rfl := beq_iff_eq.mp t
        simp [SpecExpr.term, SpecCtx.old, l, l', look, ← hC, Option.isNone_iff_eq_none.mp u, n, en] at h h' ⊢
        cases h; cases h'; exact ⟨.env _, rfl, rfl⟩
      | false =>
        have ha : atEntry C d (.name x) = .old (.name x) := by
          rw [entry, th, p']; rfl
        rw [ha] at h ⊢
        simp [SpecExpr.term, SpecExpr.read, SpecExpr.memPath, SpecExpr.path, SpecCtx.old, l, l', look,
          sc.ensures] at h h' ⊢
        by_cases t : x = "this" ∧ D.rootType x = none
        · rw [if_pos t] at h h'; cases h; cases h'
          exact ⟨.env _, rfl, by rw [if_pos t]; rfl⟩
        · rw [if_neg t] at h h'
          simp only [if_neg t]
          cases hr : D.rootType x with
          | none => rw [hr] at h; cases h
          | some T => cases T with
            | ref => rw [hr] at h; cases h
            | prim p => rw [hr] at h h'; cases h; cases h'; exact ⟨.root hr, rfl, rfl⟩
  · have u := hx
    unfold undeclared at u
    obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp u
    have np : "msg" ∉ d.params.map (·.1) := fun q => by
      obtain ⟨q, hq, e⟩ := List.mem_map.mp q
      have := List.all_eq_true.mp v q (List.mem_append_left _ hq)
      simp [e] at this
    obtain ⟨l, l'⟩ := sc.other _ np
    have look : lookupBy "msg" ((k, PrimTy.uint) :: c.locals) = none := (if_neg hm.symm).trans l
    simp only [atEntry, hx, ↓reduceIte, SpecExpr.term, SpecCtx.old, l, l', look, ← hC, u, EnvKey.ofParts] at h h' ⊢
    cases h; cases h'; exact ⟨.env _, rfl, fun _ => rfl, fun _ => rfl⟩
  · cases hx
theorem findAny_there {x z : Var} {u : LTy} {r} (ne : z ≠ x) (h : NCtx.findAny x Γ = .ok r) :
    NCtx.findAny x ((z, u) :: Γ) = .ok ⟨r.1, .there r.2⟩ := by
  unfold NCtx.findAny; rw [if_neg ne, h]; rfl
/-- The name `old` is the storage `s`, wherever it resolves. -/
theorem old_stores {s : Storage D} (old : ∀ i : Idx Γ.ctx .old, TEnv.get i σ.env = s) {r}
    (h : (NSTerm.pv oldVar : NSTerm D).resolve Γ = .ok r) : Stores (.pv oldVar) Γ σ s ∧
      ∀ z, z ≠ oldVar → ∀ w, Stores (.pv oldVar) ((z, .val .uint) :: Γ)
        (σ.push (t := .val .uint) w) s := by
  obtain ⟨⟨t, i⟩, hf, h⟩ := ok_bind h
  cases t with
  | old =>
    refine ⟨⟨.pvS i, congrArg some (old i), ?_⟩, fun z ne w =>
      ⟨.pvS (.there i), congrArg some (old i), ?_⟩⟩
    · change (NCtx.findAny _ _ >>= _) = _; rw [hf]; rfl
    · change (NCtx.findAny _ _ >>= _) = _; rw [findAny_there ne hf]; rfl
  | _ => cases h
/-- A party reads one address, also under the binder `k`. -/
theorem Party.reads {t : NTerm D} (ht : Party k t) {s : Storage D}
    (old : ∀ i : Idx Γ.ctx .old, TEnv.get i σ.env = s) (ko : Var.ofName k ≠ oldVar)
    {y : Tm D Γ.ctx (.val .uint)} (h : t.check (.val .uint) Γ = .ok y) :
    ∃ v, Reads t Γ σ v ∧
      ∀ w, Reads t ((.ofName k, .val .uint) :: Γ) (σ.push (t := .val .uint) w) v := by
  cases ht with
  | num n =>
    obtain ⟨v, hv, _⟩ := ok_bind h
    have num : ∀ Δ (τ : State D (NCtx.ctx Δ)), Reads (.num n) Δ τ v := fun Δ τ =>
      ⟨.app0 (.lit v), rfl, by
        change (fun p : PrimTy => numLit (toString (n : Int)) n p >>= fun v =>
          pure (⟨.val p, .app0 (.lit v)⟩ : Resolved D Δ)) (if (n : Int) < 0 then .int else .uint) = _
        rw [if_neg (Int.not_ofNat_neg n)]
        change (numLit _ _ _ >>= _) = _; rw [hv]; rfl,
        by change (numLit _ _ _ >>= _) = _; rw [hv]; rfl⟩
    exact ⟨v, num _ _, fun _ => num _ _⟩
  | lit v => exact ⟨v, ⟨_, rfl, rfl, rfl⟩, fun w => ⟨_, rfl, rfl, rfl⟩⟩
  | env e => exact ⟨σ.glob.envVal e, ⟨_, rfl, rfl, rfl⟩, fun w => ⟨_, rfl, rfl, rfl⟩⟩
  | @pv x ne =>
    obtain ⟨⟨_, y'⟩, hr, h⟩ := ok_bind h
    obtain ⟨⟨t, i⟩, hf, hr⟩ := ok_bind hr
    cases t with
    | val p =>
      cases hr
      obtain ⟨e, _⟩ := widen_uint h
      cases e
      have r : ∀ {Δ : NCtx} (j : Idx Δ.ctx (.val .uint)), NCtx.findAny (.ofName x) Δ = .ok ⟨_, j⟩ →
          (NTerm.pv (.ofName x) : NTerm D).resolve Δ = .ok ⟨_, .pvV j⟩ := fun j hj => by
        change (NCtx.findAny _ _ >>= _) = _; rw [hj]; rfl
      refine ⟨TEnv.get i σ.env, ⟨.pvV i, rfl, r i hf, ?_⟩, fun w => ⟨.pvV (.there i), rfl, r _ (findAny_there ne.symm hf), ?_⟩⟩
      · change (NTm.resolve _ _ >>= _) = _; rw [r i hf]; rfl
      · change (NTm.resolve _ _ >>= _) = _; rw [r _ (findAny_there ne.symm hf)]; rfl
    | kint => cases hr; cases h
    | _ => cases hr
  | @root x p hr =>
    obtain ⟨⟨_, y'⟩, hf, h⟩ := ok_bind h
    obtain ⟨_, hs, hf⟩ := ok_bind hf
    obtain ⟨S, S'⟩ := old_stores old hs
    have ⟨_, _, rs⟩ := S
    cases hs.symm.trans rs
    rw [root_resolve hr] at hf
    cases hf
    obtain ⟨e, _⟩ := widen_uint h
    cases e
    obtain ⟨v, rv, ev⟩ := S.root hr
    refine ⟨v, rv, fun w => ?_⟩
    obtain ⟨v', rv', ev'⟩ := (S' _ ko w).root hr
    cases Subtype.ext (ev.symm.trans ev'); exact rv'
end Solidity.TokenSpec
