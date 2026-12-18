import Solidity.Semantics.RunFrame

/-!
# Havoc for constructs the model does not express

The opt-in partial import (`SolcJson`'s `abstractUnsupported`, off by
default) keeps a function that holds an inline `assembly` block or an
external call the model cannot type, instead of refusing it, by reading the
construct as a *hole*: a havoc of everything it may write (its `Footprint`),
or any halt. Supported pieces keep their typed run (`Prog.runR`), so the
abstracted body (`HProg`) is the typed run with holes; its outcomes are the
inductive `HProg.Runs`, a hole's outcomes given by an interpretation (`Interp`).

* `havoc` reads a hole as every outcome its footprint allows: any halt, or a
  state that agrees with the one before outside the footprint
  (`Footprint.Leaves`). Each execution of a hole chooses afresh: a construct
  may read what the model does not keep (gas, other accounts' code).
* What the construct *really* does is any interpretation that stays within
  the footprint (`Interp.Conforms`); a deterministic reading is a `Filler`,
  run by the typed run's own combinators (`HProg.fill`: `TRun.seq`,
  `TRun.ite`, `TRun.block`).
* `HProg.Runs.overapprox`: every run of the contract under a conforming
  reading is a run of the abstraction, so a property of every abstract
  outcome (a box or a diamond row) holds of the contract (`row_transfers`,
  `fill_transfers`). Without holes the abstraction is exactly the typed run
  (`runs_prog_iff`).
* An external call's footprint holds this contract's storage and the
  balances, so every resumption of the existing callback option
  (`State.havoc`, KeY's `{havoc}`) lies within it (`leaves_havoc`).

`emit` is no hole: logs are not modelled, so the import prints its
arguments' evaluation and drops the log, exactly as the supported `emit`.

The semantics (`Semantics/Run.lean`) is unchanged: holes live only in
`HProg`, not in `Stmt`.
-/

namespace Solidity.Frontend.Havoc

open Solidity

/-- What a hole abstracts: its assumption key's value (`havoc=assembly`,
`havoc=external`). -/
inductive HavocKind where
  /-- An inline `assembly` block. -/
  | assembly
  /-- An external call to a contract this one does not declare. -/
  | external
  deriving Repr, DecidableEq, Inhabited

/-- The value of the row's `havoc` assumption key. -/
def HavocKind.key : HavocKind → String
  | .assembly => "assembly"
  | .external => "external"

/-- A policy's verdict on a row whose abstraction holds the kinds `used`:
admitted only when it uses no denied kind (`--deny havoc=…`). -/
def HavocKind.allows (deny used : List HavocKind) : Bool :=
  used.all fun k => !deny.contains k

theorem HavocKind.allows_denied {deny used : List HavocKind} {k : HavocKind}
    (hu : k ∈ used) (hd : k ∈ deny) : HavocKind.allows deny used = false := by
  unfold HavocKind.allows
  cases h : used.all (fun k => !deny.contains k) with
  | false => rfl
  | true =>
    have := List.all_eq_true.mp h k hu
    simp [hd] at this

theorem HavocKind.allows_nil (deny : List HavocKind) : HavocKind.allows deny [] = true := rfl

variable {C : Contract}

/-- What a hole may write: this contract's storage, the balances (the ledger
and the contract's own funds), memory (the heap may grow and its objects
change), and the listed locals. Nothing else: not the transaction. -/
structure Footprint (Γ : Ctx) where
  storage : Bool := false
  balances : Bool := false
  memory : Bool := false
  locals : List ((t : LTy) × Idx Γ t) := []

/-- An external call's footprint: storage and balances, which a callback may
change, memory when it returns into it, and the locals it assigns. -/
def Footprint.call {Γ : Ctx} (memory : Bool) (locals : List ((t : LTy) × Idx Γ t)) :
    Footprint Γ :=
  { storage := true, balances := true, memory, locals }

/-- What a hole may leave: the state before, but where the footprint allows a
change. A local outside it keeps its value (weakened along the heap's growth). -/
def Footprint.Leaves {Γ : Ctx} (fp : Footprint Γ) (σ : State C Γ) (o : Out C σ.H Γ) : Prop :=
  o.st.tx = σ.tx ∧
  (fp.storage = false → o.st.storage = σ.storage) ∧
  (fp.balances = false → o.st.net = σ.net ∧ o.st.selfBalance = σ.selfBalance) ∧
  (fp.memory = false → o.st.H = σ.H ∧ HEq o.st.heap σ.heap) ∧
  (∀ (t : LTy) (i : Idx Γ t), (⟨t, i⟩ : (t : LTy) × Idx Γ t) ∉ fp.locals →
    TEnv.get i o.st.env = LTy.TDenote.wk o.ext t (TEnv.get i σ.env))

/-- A hole's outcomes: any halt, or a state its footprint allows. -/
def Footprint.Outcome {Γ : Ctx} (fp : Footprint Γ) (σ : State C Γ) :
    TRes (Out C σ.H Γ) → Prop
  | .error _ => True
  | .ok o => fp.Leaves σ o

/-- Doing nothing stays within every footprint. -/
theorem Footprint.leaves_self {Γ : Ctx} (fp : Footprint Γ) (σ : State C Γ) :
    fp.Leaves σ ⟨σ, List.prefix_refl _⟩ :=
  ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, HEq.rfl⟩,
    fun t _ _ => (LTy.TDenote.wk_self _ t _).symm⟩

/-- Every resumption of the callback option (`State.havoc`: storage, ledger
and funds replaced, locals and memory kept) is within a footprint holding
storage and balances, an external call's (`Footprint.call`). -/
theorem Footprint.leaves_havoc {Γ : Ctx} (fp : Footprint Γ) (hs : fp.storage = true)
    (hb : fp.balances = true) (σ : State C Γ) (st : Storage C) (nt : Ledger)
    (sb : PrimTy.uint.Denote) :
    fp.Leaves σ ⟨σ.havoc st nt sb, List.prefix_refl _⟩ :=
  ⟨rfl, fun h => by simp [hs] at h, fun h => by simp [hb] at h, fun _ => ⟨rfl, HEq.rfl⟩,
    fun t _ _ => (LTy.TDenote.wk_self _ t _).symm⟩

/-! ## Abstracted programs -/

/-- A body with holes: supported pieces as typed programs, holes where an
abstracted construct stood, under sequence, `if` and a block (the positions
the import abstracts at; a hole inside a loop, a `try` or a called body is
still refused). -/
inductive HProg (C : Contract) : Ctx → Ctx → Type where
  | prog {Γ Γ' : Ctx} (P : Prog C Γ Γ') : HProg C Γ Γ'
  | hole {Γ : Ctx} (k : HavocKind) (fp : Footprint Γ) : HProg C Γ Γ
  | seq {Γ Γ₁ Γ₂ : Ctx} (p : HProg C Γ Γ₁) (q : HProg C Γ₁ Γ₂) : HProg C Γ Γ₂
  | ite {Γ Γ₁ Γ₂ : Ctx} (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) (thn : HProg C Γ Γ₁)
      (h₂ : Ext Γ Γ₂) (els : HProg C Γ Γ₂) : HProg C Γ Γ
  | block {Γ Γ₁ : Ctx} (h : Ext Γ Γ₁) (body : HProg C Γ Γ₁) : HProg C Γ Γ

/-- The kinds of hole a body holds: its row's `havoc` assumptions. -/
def HProg.kinds {Γ Γ' : Ctx} : HProg C Γ Γ' → List HavocKind
  | .prog _ => []
  | .hole k _ => [k]
  | .seq p q => p.kinds ++ q.kinds
  | .ite _ _ t _ e => t.kinds ++ e.kinds
  | .block _ b => b.kinds

/-- How holes end: from a state, the outcomes a hole may have. -/
abbrev Interp (C : Contract) : Type :=
  ∀ {Γ : Ctx}, HavocKind → Footprint Γ → (σ : State C Γ) → TRes (Out C σ.H Γ) → Prop

/-- The abstraction's reading: every outcome the footprint allows. -/
def havoc : Interp C := fun _ fp σ r => fp.Outcome σ r

/-- A reading of what the constructs really do, within their footprints. -/
def Interp.Conforms (I : Interp C) : Prop :=
  ∀ {Γ : Ctx} (k : HavocKind) (fp : Footprint Γ) (σ : State C Γ) (r : TRes (Out C σ.H Γ)),
    I k fp σ r → fp.Outcome σ r

/-- The outcomes of a body with holes, each hole read by `I`: the typed run's
own sequence, `if` and block (`TRun.seq`, `TRun.ite`, `TRun.block`). -/
inductive HProg.Runs (I : Interp C) :
    {Γ Γ' : Ctx} → HProg C Γ Γ' → (σ : State C Γ) → TRes (Out C σ.H Γ') → Prop where
  | prog {Γ Γ' : Ctx} (P : Prog C Γ Γ') (σ : State C Γ) : HProg.Runs I (.prog P) σ (P.runR σ)
  | hole {Γ : Ctx} {k : HavocKind} {fp : Footprint Γ} {σ : State C Γ} {r : TRes (Out C σ.H Γ)} :
      I k fp σ r → HProg.Runs I (.hole k fp) σ r
  | seqOk {Γ Γ₁ Γ₂ : Ctx} {p : HProg C Γ Γ₁} {q : HProg C Γ₁ Γ₂} {σ : State C Γ}
      {o : Out C σ.H Γ₁} {r : TRes (Out C o.st.H Γ₂)} :
      HProg.Runs I p σ (.ok o) → HProg.Runs I q o.st r →
      HProg.Runs I (.seq p q) σ (r.map fun o' => ⟨o'.st, o.ext.trans o'.ext⟩)
  | seqErr {Γ Γ₁ Γ₂ : Ctx} {p : HProg C Γ Γ₁} {q : HProg C Γ₁ Γ₂} {σ : State C Γ} {e : THalt} :
      HProg.Runs I p σ (.error e) → HProg.Runs I (.seq p q) σ (.error e)
  | iteErr {Γ Γ₁ Γ₂ : Ctx} {c : Val C Γ .bool} {h₁ : Ext Γ Γ₁} {t : HProg C Γ Γ₁}
      {h₂ : Ext Γ Γ₂} {e : HProg C Γ Γ₂} {σ : State C Γ} {x : THalt} :
      c.evalT σ = .error x → HProg.Runs I (.ite c h₁ t h₂ e) σ (.error x)
  | iteThen {Γ Γ₁ Γ₂ : Ctx} {c : Val C Γ .bool} {h₁ : Ext Γ Γ₁} {t : HProg C Γ Γ₁}
      {h₂ : Ext Γ Γ₂} {e : HProg C Γ Γ₂} {σ : State C Γ} {v : PrimTy.bool.Denote}
      {r : TRes (Out C σ.H Γ₁)} :
      c.evalT σ = .ok v → boolT v = true → HProg.Runs I t σ r →
      HProg.Runs I (.ite c h₁ t h₂ e) σ (r.map fun o => ⟨o.st.drop h₁, o.ext⟩)
  | iteElse {Γ Γ₁ Γ₂ : Ctx} {c : Val C Γ .bool} {h₁ : Ext Γ Γ₁} {t : HProg C Γ Γ₁}
      {h₂ : Ext Γ Γ₂} {e : HProg C Γ Γ₂} {σ : State C Γ} {v : PrimTy.bool.Denote}
      {r : TRes (Out C σ.H Γ₂)} :
      c.evalT σ = .ok v → boolT v = false → HProg.Runs I e σ r →
      HProg.Runs I (.ite c h₁ t h₂ e) σ (r.map fun o => ⟨o.st.drop h₂, o.ext⟩)
  | block {Γ Γ₁ : Ctx} {h : Ext Γ Γ₁} {b : HProg C Γ Γ₁} {σ : State C Γ}
      {r : TRes (Out C σ.H Γ₁)} :
      HProg.Runs I b σ r → HProg.Runs I (.block h b) σ (r.map fun o => ⟨o.st.drop h, o.ext⟩)

/-- More outcomes for each hole, more outcomes for the body. -/
theorem HProg.Runs.mono {I J : Interp C}
    (hIJ : ∀ {Γ : Ctx} (k : HavocKind) (fp : Footprint Γ) (σ : State C Γ)
      (r : TRes (Out C σ.H Γ)), I k fp σ r → J k fp σ r)
    {Γ Γ' : Ctx} {p : HProg C Γ Γ'} {σ : State C Γ} {r : TRes (Out C σ.H Γ')}
    (h : HProg.Runs I p σ r) : HProg.Runs J p σ r := by
  induction h with
  | prog P σ => exact .prog P σ
  | hole hi => exact .hole (hIJ _ _ _ _ hi)
  | seqOk _ _ ih₁ ih₂ => exact .seqOk ih₁ ih₂
  | seqErr _ ih => exact .seqErr ih
  | iteErr hc => exact .iteErr hc
  | iteThen hc hv _ ih => exact .iteThen hc hv ih
  | iteElse hc hv _ ih => exact .iteElse hc hv ih
  | block _ ih => exact .block ih

/-- Over-approximation: whatever the abstracted constructs really do, as long
as it stays within their footprints, every run of the contract is a run of
the abstraction. -/
theorem HProg.Runs.overapprox {I : Interp C} (hI : I.Conforms)
    {Γ Γ' : Ctx} {p : HProg C Γ Γ'} {σ : State C Γ} {r : TRes (Out C σ.H Γ')}
    (h : HProg.Runs I p σ r) : HProg.Runs havoc p σ r :=
  h.mono fun k fp σ r hi => hI k fp σ r hi

/-- A row proved on the abstraction, a property of each of its outcomes, holds
of every run of the contract. -/
theorem row_transfers {I : Interp C} (hI : I.Conforms) {Γ Γ' : Ctx} (p : HProg C Γ Γ')
    (σ : State C Γ) (Q : TRes (Out C σ.H Γ') → Prop)
    (hrow : ∀ r, HProg.Runs havoc p σ r → Q r) {r : TRes (Out C σ.H Γ')}
    (h : HProg.Runs I p σ r) : Q r :=
  hrow r (h.overapprox hI)

/-- Without holes the abstraction is exactly the typed run. -/
theorem runs_prog_iff (I : Interp C) {Γ Γ' : Ctx} (P : Prog C Γ Γ') (σ : State C Γ)
    (r : TRes (Out C σ.H Γ')) : HProg.Runs I (.prog P) σ r ↔ r = P.runR σ := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .prog P σ

/-! ## Deterministic readings: the typed run with the holes filled -/

/-- A deterministic step for each hole. -/
abbrev Filler (C : Contract) : Type :=
  ∀ {Γ : Ctx}, HavocKind → Footprint Γ → TStep C Γ Γ

/-- A filler as a reading: its one outcome. -/
def Filler.graph (f : Filler C) : Interp C := fun k fp σ r => r = f k fp σ

/-- The body run by the typed run's combinators, each hole by its filler. -/
def HProg.fill (f : Filler C) : {Γ Γ' : Ctx} → HProg C Γ Γ' → TStep C Γ Γ'
  | _, _, .prog P => P.runR
  | _, _, .hole k fp => f k fp
  | _, _, .seq p q => TRun.seq (p.fill f) (q.fill f)
  | _, _, .ite c h₁ t h₂ e => TRun.ite c h₁ (t.fill f) h₂ (e.fill f)
  | _, _, .block h b => TRun.block h (b.fill f)

/-- The filled body's typed run is a run of the body under its filler. -/
theorem HProg.fill_runs (f : Filler C) {Γ Γ' : Ctx} (p : HProg C Γ Γ') (σ : State C Γ) :
    HProg.Runs f.graph p σ (p.fill f σ) := by
  induction p with
  | prog P => exact .prog P σ
  | hole k fp => exact .hole rfl
  | seq p q ihp ihq =>
    show HProg.Runs _ _ σ (TRun.seq (p.fill f) (q.fill f) σ)
    unfold TRun.seq
    cases hp : p.fill f σ with
    | error e => have := ihp σ; rw [hp] at this; exact .seqErr this
    | ok o => have := ihp σ; rw [hp] at this; exact .seqOk this (ihq o.st)
  | ite c h₁ t h₂ e iht ihe =>
    show HProg.Runs _ _ σ (TRun.ite c h₁ (t.fill f) h₂ (e.fill f) σ)
    unfold TRun.ite
    cases hc : c.evalT σ with
    | error x => exact .iteErr hc
    | ok v =>
      cases hv : boolT v with
      | true =>
        have := HProg.Runs.iteThen (h₁ := h₁) (h₂ := h₂) (e := e) hc hv (iht σ)
        simpa [bind, Except.bind, hv] using this
      | false =>
        have := HProg.Runs.iteElse (h₁ := h₁) (h₂ := h₂) (t := t) hc hv (ihe σ)
        simpa [bind, Except.bind, hv] using this
  | block h b ihb => exact .block (ihb σ)

/-- A filler that stays within each hole's footprint. -/
def Filler.Conforms (f : Filler C) : Prop :=
  ∀ {Γ : Ctx} (k : HavocKind) (fp : Footprint Γ) (σ : State C Γ), fp.Outcome σ (f k fp σ)

theorem Filler.conforms_graph {f : Filler C} (hf : f.Conforms) : Interp.Conforms (Filler.graph f) := by
  intro _ k fp σ r h; subst h; exact hf k fp σ

/-- The typed run with conforming fillers: a row proved on the abstraction
holds of it. -/
theorem fill_transfers {f : Filler C} (hf : f.Conforms) {Γ Γ' : Ctx} (p : HProg C Γ Γ')
    (σ : State C Γ) (Q : TRes (Out C σ.H Γ') → Prop)
    (hrow : ∀ r, HProg.Runs havoc p σ r → Q r) : Q (p.fill f σ) :=
  row_transfers (I := Filler.graph f) (Filler.conforms_graph hf) p σ Q hrow (p.fill_runs f σ)

end Solidity.Frontend.Havoc
