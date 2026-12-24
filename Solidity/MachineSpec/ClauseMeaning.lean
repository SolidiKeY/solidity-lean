import Solidity.MachineSpec.Exact
import Solidity.Goals.MachineSpecs

/-!
# What a machine's clauses mean in a world

The translation half of the goal `machineSpecs` (`machine_translation`), and,
for an accepted machine, its clauses read in a world between transactions:

* `VAR == E.S` (`Machine.At`): `VAR` holds the number of the declared state `S`
  (`at_iff`).
* `VAR \in(S1, S2)`: the world is in one of the states (`sat_isIn`), where the
  clause compiles, which is where each number is a `uint` (`isIn_compiles_iff`).
* `VAR \in(S1, S2) -> P`: `P` holds in each of the states (`sat_fact`).
-/

namespace Solidity.MachineSpec

open Lifetime Semantics

variable {C : Contract} {m : Machine} {s t : World C}

/-- A `do` step returns where both its parts do. -/
theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp only [bind, Except.bind, reduceCtorEq, false_and, exists_false,
    Except.ok.injEq, exists_eq_left']

/-- A declared root resolves to itself. -/
theorem root_resolve {Γ : NCtx} {r : Name} {T : Ty} (h : C.rootType r = some T) :
    (NPTerm.root (C := C) r).resolve Γ = .ok ⟨.path T, .app0 (.root r h)⟩ := by
  simp only [NPTerm.root, NTm.syn]
  split
  · cases h.symm.trans ‹C.rootType r = some _›
    rfl
  · cases h.symm.trans ‹C.rootType r = none›

/-- The translation half of the goal `machineSpecs`. -/
theorem machine_translation : Goals.machineTranslation := fun _ _ =>
  ⟨Machine.translate_isOk_iff, fun _ h => (Machine.translate_eq_ok_iff.1 h).2⟩

namespace Machine

/-- The number of the state `S`: its place in the enum. -/
def number (m : Machine) (C : Contract) (S : Name) : Nat := (m.states C).findIdx (· == S)

/-- The machine's variable holds the state `S` in the storage `st`. -/
def Holds (m : Machine) (st : Storage C) (S : Name) : Prop :=
  ∃ h : C.rootType m.var = some (.prim .uint),
    (st.obs.word (.ref (SRef.ofRoot m.var h))).1 = m.number C S

/-- Nothing in the context `ctx` of a clause hides the machine's variable or enum. -/
structure Reads (m : Machine) (ctx : SpecCtx C) : Prop where
  varLocal : lookupBy m.var ctx.locals = none
  varRef : lookupBy m.var ctx.refs = none
  varRet : ctx.rets.find? (·.1 == m.var) = none
  enumLocal : lookupBy m.enum ctx.locals = none
  enumRef : lookupBy m.enum ctx.refs = none

/-! ## The terms of the clauses -/

section Terms

variable (acc : m.Accepted C) {ctx : SpecCtx C} (hr : m.Reads ctx)
include acc hr

theorem term_here (k : Bool) : m.here.term C ctx k =
    .ok (.prim .uint, .find ctx.storage (.root m.var)) := by
  have hv := acc.enumVar.1
  simp only [here, SpecExpr.term, hr.varLocal, hr.varRet, hv, SpecExpr.read, SpecExpr.memPath,
    SpecExpr.path, hr.varRef, Option.isNone_some, Option.isSome_none, Bool.and_false, Bool.false_and]
  cases ctx.ensures <;> rfl

private theorem term_state {S : Name} (hS : S ∈ m.states C) (k : Bool) :
    (m.state S).term C ctx k = .ok (.prim .uint, .num (m.number C S)) := by
  obtain ⟨_, _, hen, _⟩ := acc.enumVar
  obtain ⟨hroot, hfree⟩ := acc.free
  obtain ⟨ms, hms⟩ := Option.isSome_iff_exists.1 hen
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hfree
  have hst : m.states C = ms := by simp only [states, hms, Option.getD_some]
  have hi : ms.findIdx? (· == S) = some (m.number C S) := by
    rw [number, hst]
    exact List.findIdx?_eq_some_of_exists ⟨S, hst ▸ hS, beq_self_eq_true S⟩
  have hk : EnvKey.ofParts m.enum S = none := by
    unfold EnvKey.ofParts
    split <;> simp_all
  simp only [state, SpecExpr.term, hr.enumLocal, hr.enumRef, hroot, hk, hms, hi]
  simp [hfree.2.2]
  rfl

private theorem term_unknown {S : Name} (hS : S ∉ m.states C) :
    ∃ e, ∀ k, (m.state S).term C ctx k = .error e := by
  obtain ⟨_, _, hen, _⟩ := acc.enumVar
  obtain ⟨hroot, hfree⟩ := acc.free
  obtain ⟨ms, hms⟩ := Option.isSome_iff_exists.1 hen
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hfree
  have hi : ms.findIdx? (· == S) = none := by
    simp only [states, hms, Option.getD_some] at hS
    exact List.findIdx?_eq_none_iff.2 fun x hx => beq_false_of_ne fun h => hS (h ▸ hx)
  have hk : EnvKey.ofParts m.enum S = none := by
    unfold EnvKey.ofParts
    split <;> simp_all
  refine ⟨s!"enum {m.enum} has no member {S}", fun k => ?_⟩
  simp only [state, SpecExpr.term, hr.enumLocal, hr.enumRef, hroot, hk, hms, hi]
  simp [hfree.2.2]
  rfl

end Terms

/-! ## The formulas of the clauses -/

section Formulas

variable {Γ : NCtx} {σ : State C Γ.ctx} {st st' : Storage C}

/-- The term `x` reads the machine's variable in the storage `st`. -/
structure Reading (m : Machine) (x : NTerm C) (σ : State C Γ.ctx) (st : Storage C) where
  root : C.rootType m.var = some (.prim .uint)
  tm : Tm C Γ.ctx (.val .uint)
  syn : x.checkAt? = none
  resolve : x.resolve Γ = .ok ⟨.val .uint, tm⟩
  denote : tm.denote σ = some (st.obs.word (.ref (SRef.ofRoot m.var root)))

def Reading.now (h : C.rootType m.var = some (.prim .uint)) (σ : State C Γ.ctx) :
    Reading m (.find .storage (.root m.var)) σ σ.storage where
  root := h
  tm := .app2 .find (.app0 .storage) (.app0 (.root m.var h))
  syn := rfl
  resolve := by simp only [NTerm.find, NTm.syn, root_resolve h]; rfl
  denote := rfl

theorem Reading.check {x : NTerm C} (r : Reading m x σ st) :
    x.check (.val .uint) Γ = .ok r.tm := by
  simp only [NTm.check, r.syn, r.resolve]
  rfl

private theorem num_check {n : Nat} {x : Tm C Γ.ctx (.val .uint)}
    (h : (NTerm.num (n : Int)).check (.val .uint) Γ = .ok x) :
    ∃ v : PrimTy.uint.Denote, v.1 = n ∧ x.denote σ = some v := by
  simp only [NTm.check, NTerm.num, numLit] at h
  split at h
  · cases h
    exact ⟨_, rfl, rfl⟩
  · cases h

private theorem Reading.eq_num {x : NTerm C} (r : Reading m x σ st) {S : Name}
    {y : Tm C Γ.ctx (.val .uint)}
    (hy : (NTerm.num (m.number C S : Int)).check (.val .uint) Γ = .ok y) :
    r.tm.denote σ = y.denote σ ↔ m.Holds st S := by
  obtain ⟨v, hv, hd⟩ := num_check (σ := σ) hy
  rw [hd, r.denote, Option.some.injEq]
  exact ⟨fun h => ⟨r.root, h ▸ hv⟩, fun ⟨_, h⟩ => Subtype.ext (h.trans hv.symm)⟩

/-- What each result says of its input, the list of results says of the inputs. -/
private theorem mapM_exists {α β : Type} {f : α → Except String β} {P : β → Prop}
    {Q : α → Prop} (h : ∀ a b, f a = .ok b → (P b ↔ Q a)) :
    {as : List α} → {bs : List β} → as.mapM f = .ok bs → ((∃ b, b ∈ bs ∧ P b) ↔ ∃ a ∈ as, Q a)
  | [], bs, hb => by
    simp only [List.mapM_nil] at hb
    cases hb
    simp only [List.not_mem_nil, false_and, exists_false]
  | a :: as, bs, hb => by
    simp only [List.mapM_cons, bind_eq_ok] at hb
    obtain ⟨b, hab, bs', hbs, e⟩ := hb
    cases e
    simp only [List.mem_cons, exists_eq_or_imp, h a b hab, mapM_exists h hbs]

private theorem mapM_ok_iff {α β : Type} {f : α → Except String β} : {as : List α} →
    ((∃ bs, as.mapM f = .ok bs) ↔ ∀ a ∈ as, ∃ b, f a = .ok b)
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => ⟨[], rfl⟩⟩
  | a :: as => by
    simp only [List.mapM_cons, bind_eq_ok, List.mem_cons, forall_eq_or_imp, ← mapM_ok_iff (as := as)]
    constructor
    · rintro ⟨_, b, hb, bs, hbs, _⟩
      exact ⟨⟨b, hb⟩, bs, hbs⟩
    · rintro ⟨⟨b, hb⟩, bs, hbs⟩
      exact ⟨_, b, hb, bs, hbs, rfl⟩

/-- What `x \in(S1, S2)` compiles to: `x` is one of the numerals. -/
private theorem member_fml (acc : m.Accepted C) {ctx : SpecCtx C} (hr : m.Reads ctx)
    {key : SpecExpr} {x : NTerm C} (hk : key.term C ctx = .ok (.prim .uint, x))
    (r : Reading m x σ st) {Ss : List Name} (hS : ∀ S ∈ Ss, S ∈ m.states C) :
    ∃ φ, (m.isIn key Ss).fml C ctx = .ok φ ∧
      φ Γ = (Ss.mapM fun S => (NTerm.num (m.number C S : Int)).check (.val .uint) Γ) >>=
        fun vals => .ok (Fml.finiteMember r.tm vals) := by
  have items : (Ss.map m.state).mapM (fun item => (item.term C ctx).bind fun x => .ok x.2) =
      .ok (Ss.map fun S => NTerm.num (m.number C S : Int)) := by
    clear hk
    induction Ss with
    | nil => rfl
    | cons S Ss ih =>
      have ih := ih fun S h => hS S (.tail _ h)
      simp only [Except.bind] at ih
      simp only [List.map_cons, List.mapM_cons, term_state acc hr (hS S (.head _)), ih, bind,
        Except.bind, pure, Except.pure]
  simp only [Except.bind] at items
  refine ⟨_, by simp only [isIn, SpecExpr.fml, hk, bind, Except.bind, pure, Except.pure, items]; rfl, ?_⟩
  simp only [r.check, List.mapM_map]
  rfl

/-- `x \in(S1, S2)`, once compiled: `x` is one of the states. -/
theorem holds_member (acc : m.Accepted C) {ctx : SpecCtx C} (hr : m.Reads ctx)
    {key : SpecExpr} {x : NTerm C} (hk : key.term C ctx = .ok (.prim .uint, x))
    (r : Reading m x σ st) {Ss : List Name} (hS : ∀ S ∈ Ss, S ∈ m.states C)
    {φ : NRead C} {ψ : Fml C Γ.ctx} (hφ : (m.isIn key Ss).fml C ctx = .ok φ)
    (hψ : φ Γ = .ok ψ) : holds σ ψ ↔ ∃ S ∈ Ss, m.Holds st S := by
  obtain ⟨φ', hφ', e⟩ := member_fml acc hr hk r hS
  cases hφ.symm.trans hφ'
  obtain ⟨vals, hv, h⟩ := bind_eq_ok.1 (e.symm.trans hψ)
  cases h
  rw [holds_finiteMember]
  exact mapM_exists (fun S y hy => r.eq_num hy) hv

/-- `a == b` where `a` is the machine's variable. -/
theorem Reading.eq {x y : NTerm C} {ψ : Fml C Γ.ctx} (r : Reading m x σ st)
    (hy : y.checkAt? = none → ∃ z, y.resolve Γ = .ok ⟨.val .uint, z⟩)
    (h : NRead.eq x y Γ = .ok ψ) :
    ∃ z, y.check (.val .uint) Γ = .ok z ∧ ψ = .eq r.tm z := by
  simp only [NRead.eq, NTm.resolvePairV, NTm.resolveV, r.syn, r.resolve, bind, Except.bind,
    pure, Except.pure, Option.isSome_none, Bool.false_and, Bool.false_eq_true, if_false] at h
  cases hc : y.checkAt? with
  | none =>
    obtain ⟨z, hz⟩ := hy hc
    simp only [hc, hz, Option.isSome_none, Bool.false_eq_true, if_false] at h
    refine ⟨z, ?_, ?_⟩
    · simp only [NTm.check, hc, hz]; rfl
    · cases h; rfl
  | some f =>
    simp only [hc, Option.isSome_some, if_true] at h
    split at h
    · cases h
    rename_i p hp
    split at hp
    · cases hp
    rename_i z hz
    cases hp
    cases h
    exact ⟨z, hz, rfl⟩

private theorem num_compiles {n : Nat} (v : PrimTy.uint.Denote) (h : v.1 = n) :
    ∃ f, (NTerm.num (C := C) (n : Int)).checkAt? = some f ∧
      f (.val .uint) Γ = .ok (.app0 (.lit v)) := by
  refine ⟨_, rfl, ?_⟩
  have hv := v.2
  simp only [numLit]
  rw [dif_pos (h ▸ hv)]
  exact congrArg (fun w => Except.ok (Tm.app0 (Op0.lit w))) (Subtype.ext h.symm)

private theorem Reading.eq_compiles {x y : NTerm C} (r : Reading m x σ st)
    {z} (hy : ∃ f, y.checkAt? = some f ∧ f (.val .uint) Γ = .ok z) :
    ∃ ψ, NRead.eq x y Γ = .ok ψ := by
  obtain ⟨f, hf, hz⟩ := hy
  refine ⟨.eq r.tm z, ?_⟩
  simp only [NRead.eq, NTm.resolvePairV, NTm.resolveV, r.syn, r.resolve, hf, NTm.check, hz, bind,
    Except.bind, pure, Except.pure, Option.isSome_none, Option.isSome_some, Bool.false_and,
    Bool.false_eq_true, if_false, if_true]

/-- `x == E.S`, once compiled: `x` is the state. -/
theorem holds_state (acc : m.Accepted C) {ctx : SpecCtx C} (hr : m.Reads ctx)
    {S : Name} (hS : S ∈ m.states C) (hs : ctx.storage = .storage)
    {φ : NRead C} {ψ : Fml C Γ.ctx}
    (hφ : (SpecExpr.binop .eqB m.here (m.state S)).fml C ctx = .ok φ)
    (hψ : φ Γ = .ok ψ) : holds σ ψ ↔ m.Holds σ.storage S := by
  have r := Reading.now acc.enumVar.1 σ
  simp only [SpecExpr.fml, SpecExpr.termPair, term_here acc hr, term_state acc hr hS, hs] at hφ
  cases hφ
  obtain ⟨z, hz, rfl⟩ := r.eq (fun h => by cases h) hψ
  exact r.eq_num hz

end Formulas

/-! ## The clauses in a world -/

/-- What a clause of an accepted machine is compiled in as an invariant hides nothing. -/
private theorem reads_nil {st : NSTerm C} : m.Reads (C := C)
    { storage := st, ensures := false, locals := [], result := none } := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem stateFml_ok {e : SpecExpr} {ψ : Fml C []} (h : stateFml C e = .ok ψ) :
    ∃ φ, e.fml C { storage := .storage, ensures := false, locals := [], result := none } = .ok φ ∧
      φ [] = .ok ψ := by
  simp only [stateFml, bind, Except.bind] at h
  split at h
  · cases h
  · exact ⟨_, ‹_›, h⟩

/-- **What `At` reads**: the variable holds the number of one of the enum's states. -/
theorem at_iff (acc : m.Accepted C) {S : Name} :
    m.At s S ↔ S ∈ m.states C ∧ m.Holds s.observe.storage S := by
  constructor
  · rintro ⟨ψ, hc, h⟩
    obtain ⟨φ, hφ, hψ⟩ := stateFml_ok hc
    have hS : S ∈ m.states C := Decidable.byContradiction fun hS => by
      obtain ⟨_, he⟩ := term_unknown acc (reads_nil (st := .storage)) hS
      simp only [SpecExpr.fml, SpecExpr.termPair, term_here acc reads_nil, he] at hφ
      cases hφ
    exact ⟨hS, (holds_state (Γ := []) (σ := s.observe) acc reads_nil hS rfl hφ hψ).1 h⟩
  · rintro ⟨hS, h⟩
    obtain ⟨ψ, hψ⟩ : ∃ ψ, stateFml C (.binop .eqB m.here (m.state S)) = .ok ψ := by
      simp only [stateFml, SpecExpr.fml, SpecExpr.termPair, term_here acc reads_nil,
        term_state acc reads_nil hS]
      obtain ⟨root, hn⟩ := h
      exact (Reading.now (Γ := []) root s.observe).eq_compiles (num_compiles _ hn)
    obtain ⟨φ, hφ, hψ'⟩ := stateFml_ok hψ
    exact ⟨ψ, hψ, (holds_state (Γ := []) (σ := s.observe) acc reads_nil hS rfl hφ hψ').2 h⟩

/-- The variable is persistent: a transaction boundary keeps it. -/
private theorem holds_reset (acc : m.Accepted C) {st : Storage C} {S : Name} :
    m.Holds (Storage.resetTransient st) S ↔ m.Holds st S := by
  simp only [Holds, Storage.obs_word_ref, SRef.ofRoot, Storage.resetTransient_get,
    if_neg acc.enumVar.2.2.2]

/-- A call's final state is in the state `S` as the world it commits. -/
theorem at_ofState (acc : m.Accepted C) {Γ : Ctx} {σ : State C Γ} {S : Name} :
    m.At (World.ofState σ) S ↔ S ∈ m.states C ∧ m.Holds σ.storage S := by
  rw [at_iff acc]
  exact and_congr_right fun _ => (holds_reset acc).trans (holds_reset acc)

/-- **When a list of states compiles**: each one's number is a `uint`. -/
theorem isIn_compiles_iff (acc : m.Accepted C) {Ss : List Name} (hS : ∀ S ∈ Ss, S ∈ m.states C) :
    (∃ ψ, stateFml C (m.isIn m.here Ss) = .ok ψ) ↔ ∀ S ∈ Ss, m.number C S < 2 ^ 256 := by
  obtain ⟨φ, hφ, e⟩ := member_fml (Γ := []) acc (reads_nil (st := .storage))
    (term_here acc reads_nil false) (Reading.now (Γ := []) acc.enumVar.1 (State.init C)) hS
  have h : stateFml C (m.isIn m.here Ss) = φ [] := by
    simp only [stateFml, hφ]
    rfl
  simp only [h, e, bind_eq_ok]
  refine ⟨fun ⟨_, vals, hv, _⟩ S hS => ?_, fun lt => ?_⟩
  · obtain ⟨y, hy⟩ := mapM_ok_iff.1 ⟨vals, hv⟩ S hS
    obtain ⟨v, hv, _⟩ := num_check (σ := State.init C) hy
    have := v.2
    simp only [PrimTy.inRange, decide_eq_true_eq] at this
    omega
  · obtain ⟨vals, hv⟩ := mapM_ok_iff (f := fun S =>
      (NTerm.num (C := C) (m.number C S : Int)).check (.val .uint) []).2 fun S hS => by
        have hr : PrimTy.uint.inRange (m.number C S) = true := by
          have := lt S hS
          simp only [PrimTy.inRange, decide_eq_true_eq]
          omega
        obtain ⟨f, hf, h⟩ := num_compiles (C := C) (Γ := []) ⟨(m.number C S : Int), hr⟩ rfl
        exact ⟨_, by simp only [NTm.check, hf]; exact h⟩
    exact ⟨_, vals, hv, rfl⟩

/-- An enum of at most `2^256` members is enough; Solidity's have at most 256. -/
theorem isIn_compiles (acc : m.Accepted C) {Ss : List Name} (hS : ∀ S ∈ Ss, S ∈ m.states C)
    (hn : (m.states C).length ≤ 2 ^ 256) : ∃ ψ, stateFml C (m.isIn m.here Ss) = .ok ψ :=
  (isIn_compiles_iff acc hS).2 fun S h => Nat.lt_of_lt_of_le
    (List.findIdx_lt_length_of_exists ⟨S, hS S h, beq_self_eq_true S⟩) hn

/-- **`VAR \in(S1, S2)` in a world**: it is in one of the listed states. -/
theorem sat_isIn (acc : m.Accepted C) {Ss : List Name} (hS : ∀ S ∈ Ss, S ∈ m.states C)
    (hc : ∃ ψ, stateFml C (m.isIn m.here Ss) = .ok ψ) :
    Sat s (m.isIn m.here Ss) ↔ ∃ S ∈ Ss, m.At s S := by
  obtain ⟨ψ, hc⟩ := hc
  obtain ⟨φ, hφ, hψ⟩ := stateFml_ok hc
  have := holds_member (Γ := []) (σ := s.observe) acc reads_nil (term_here acc reads_nil false)
    (Reading.now acc.enumVar.1 _) hS hφ hψ
  simp only [at_iff acc]
  constructor
  · rintro ⟨_, h, h'⟩
    cases hc.symm.trans h
    exact (this.1 h').imp fun S h => ⟨h.1, hS S h.1, h.2⟩
  · rintro ⟨S, h, _, h'⟩
    exact ⟨ψ, hc, this.2 ⟨S, h, h'⟩⟩

/-- **The invariant of a state fact in a world**: the fact holds in each of its states. -/
theorem sat_fact (acc : m.Accepted C) {a : Fact} (ha : a ∈ m.facts) {S : Name}
    (hS : S ∈ a.states) (hat : m.At s S) (h : Sat s (m.factClause a)) : Sat s a.holds := by
  obtain ⟨ψ, hc, h⟩ := h
  obtain ⟨φ, hφ, hψ⟩ := stateFml_ok hc
  have known : ∀ S ∈ a.states, S ∈ m.states C := fun S hS => acc.known ("a state fact", S)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨a, ha, List.mem_map.2 ⟨S, hS, rfl⟩⟩)))
  simp only [factClause, SpecExpr.fml, bind, Except.bind] at hφ
  split at hφ
  · cases hφ
  rename_i φ₁ h₁
  split at hφ
  · cases hφ
  rename_i φ₂ h₂
  cases hφ
  simp only [NRead.imp, bind, Except.bind] at hψ
  split at hψ
  · cases hψ
  rename_i ψ₁ h₁'
  split at hψ
  · cases hψ
  rename_i ψ₂ h₂'
  cases hψ
  refine ⟨ψ₂, by simp only [stateFml, h₂, bind, Except.bind]; exact h₂', h ?_⟩
  exact (holds_member (Γ := []) (σ := s.observe) acc reads_nil (term_here acc reads_nil false)
    (Reading.now acc.enumVar.1 _) known h₁ h₁').2 ⟨S, hS, ((at_iff acc).1 hat).2⟩

end Machine

/-- info: 'Solidity.MachineSpec.machine_translation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms machine_translation

/-- info: 'Solidity.MachineSpec.Machine.sat_isIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.sat_isIn

/-- info: 'Solidity.MachineSpec.Machine.sat_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.sat_fact

/-- info: 'Solidity.MachineSpec.Machine.isIn_compiles_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.isIn_compiles_iff

end Solidity.MachineSpec
