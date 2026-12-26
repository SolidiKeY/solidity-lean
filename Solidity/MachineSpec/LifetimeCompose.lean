import Solidity.Goals.MachineSpecs
import Solidity.MachineSpec.Exact

/-!
# The lifetime induction of a state machine

`Solidity.Goals.machineLifetime`, from named hypotheses. **The goal
`Solidity.Goals.machineSpecs` stays open**: nothing here proves a hypothesis.

| Hypothesis | Says | Discharged by |
|---|---|---|
| `CallHolds` | a valid obligation holds of every call | `ms3b-machine-obligation-run` |
| `DeployHolds` | the same of the constructor, no invariant assumed | `ms3b-machine-obligation-run` |
| `ClauseMoves` | the compiled clause of `f` gives `Machine.Moves` | `ms3c-machine-clause-meaning` |
| `ClauseInitial` | the constructor's clause gives an initial state | `ms3c-machine-clause-meaning` |
| `FactHolds` | a generated invariant gives the state's fact | `ms3c-machine-clause-meaning` |
| `PersistentKeeps` | a `Persistent` clause keeps its truth value | `ms3c-machine-clause-meaning` |

`ms3-machine-lifetime-bridge` puts them together and proves the goal. How an
`ensures` clause is read after a call is a parameter `E : Reading` of the
first four, so that the two steps need only agree with each other; `Ensured`,
the reading in the obligation's own post context, is the intended one.

**Why not `Calculus/LifetimeMachine.lean`.** Its machine is a function
`abs : World C → S` with `TimeBlind abs`. `Machine.At` is a relation: a world
whose variable is outside the enum is in no state, so `abs` would need a choice
and a value there, and `TimeBlind` asks for earlier timestamps too, which
`PersistentKeeps` does not give. The induction runs on `Invariant.ofRuns`
instead. Where `At` holds, it is functional (`Machine.At.unique`, proved here).
-/

namespace Solidity.MachineSpec

open Lifetime Semantics

variable {C₀ C : Contract} {D A : Type} {m : Machine}

/-! ## The hypotheses -/

/-- The clause `e` holds in the closed state `σ`; `Sat s e` is `SatIn s.observe e`. -/
def SatIn (σ : State C []) (e : SpecExpr) : Prop :=
  ∃ φ, stateFml C e = .ok φ ∧ holds σ φ

/-- How an `ensures` clause of `f` is read: of the state `before` the call,
which `\old` reads, and the world the call ends in. -/
abbrev Reading := (C : Contract) → Name → SpecExpr → State C [] → World C → Prop

/-- The intended reading: `e`, compiled in the post context of `f`'s
obligation, holds in a final state that ends in `t` and whose snapshot `old`,
if there is one, is the storage of `before`. It does not say what `oldNet` is,
which no generated transition clause reads. -/
def Ensured : Reading := fun C f e before t =>
  ∃ k, specObligationWithContextV1 C f = .ok k ∧
    ∃ (τ : State C k.modal.names.ctx) (φ : NRead C) (ψ : Fml C k.modal.names.ctx),
      World.ofState τ = t ∧
      (∀ i, k.modal.names.idx oldVar .old = .ok i → TEnv.get i τ.env = before.storage) ∧
      e.fml C k.pieces.postContext = .ok φ ∧ φ k.modal.names = .ok ψ ∧ holds τ ψ

/-- (a) **A valid obligation holds of every call**: from the invariants in the
world before, read in the transaction before its payment is booked, a
successful run ends with the `ensures` clauses and the invariants. For a payable
`f` called with no value the obligation's update adds a ledger entry `0` for an
unlisted sender where `World.enter` adds none: the proof must respect that. -/
def CallHolds (E : Reading) : Prop :=
  ∀ (C : Contract) (f : Name) (d : FunDecl) (s : World C) (tx : TTx) (σ : State C []) (t : World C),
    f ≠ "constructor" → lookupBy f C.funs = some d → Proved C f →
    s.accepts tx → s.enter tx = .ok σ → (∀ e ∈ C.inv, SatIn { s.observe with tx } e) →
    Runs f { s.observe with tx } σ t →
    (∀ e ∈ d.spec.ensures, E C f e { s.observe with tx } t) ∧
      ∃ τ : State C [], World.ofState τ = t ∧ ∀ e ∈ C.inv, SatIn τ e

/-- (b) **A valid constructor obligation holds of every deployment**, with no
invariant assumed. -/
def DeployHolds (E : Reading) : Prop :=
  ∀ (C : Contract) (d : FunDecl) (tx : TTx) (t : World C),
    C.ctor = some d → Proved C "constructor" →
    Runs "constructor" (State.deploy C tx) (State.deploy C tx) t →
    (∀ e ∈ d.spec.ensures, E C "constructor" e (State.deploy C tx) t) ∧
      ∃ τ : State C [], World.ofState τ = t ∧ ∀ e ∈ C.inv, SatIn τ e

/-- (c) **The clause of `f` is a move of the machine**, from a world in one of
its states. -/
def ClauseMoves (E : Reading) : Prop :=
  ∀ (m : Machine) (C₀ C : Contract) (f : Name) (s : World C) (tx : TTx) (t : World C),
    m.translate C₀ = .ok C → f ∈ m.external → (∃ S ∈ m.states C, m.At s S) →
    E C f (m.callClause f) { s.observe with tx } t → m.Moves f s t

/-- (c) The constructor's clause puts the deployed world in an initial state. -/
def ClauseInitial (E : Reading) : Prop :=
  ∀ (m : Machine) (C₀ C : Contract) (tx : TTx) (t : World C), m.translate C₀ = .ok C →
    E C "constructor" m.initialClause (State.deploy C tx) t → ∃ S ∈ m.initial, m.At t S

/-- (c) A generated invariant gives the fact of the state the world is in. -/
def FactHolds : Prop :=
  ∀ (m : Machine) (C₀ C : Contract) (s : World C) (a : Fact) (S : Name),
    m.translate C₀ = .ok C → a ∈ m.facts → S ∈ a.states → m.At s S →
    Sat s (m.factClause a) → Sat s a.holds

/-- (d) **A persistent clause keeps its truth value** between two states that
leave the same world, up to a later timestamp: the end of a transaction and
the world it commits, a world and what a transaction reads before its payment
is booked, waiting. A booked payment changes the world and is not covered. -/
def PersistentKeeps : Prop :=
  ∀ (C : Contract) (e : SpecExpr) (σ τ : State C []), Persistent C e →
    σ.tx.timestamp.1 ≤ τ.tx.timestamp.1 →
    World.ofState τ = (World.ofState σ).atTime τ.tx.timestamp → SatIn σ e → SatIn τ e

/-- The hypotheses together, for one reading of the `ensures` clauses. -/
structure Hypotheses (E : Reading) : Prop where
  call : CallHolds E
  deploy : DeployHolds E
  moves : ClauseMoves E
  initial : ClauseInitial E
  fact : FactHolds
  keeps : PersistentKeeps

/-! ## Where the generated clauses are -/

private theorem lookupBy_map {α β : Type} (g : Name → α → β) (f : Name) :
    (l : List (Name × α)) →
      lookupBy f (l.map fun p => (p.1, g p.1 p.2)) = (lookupBy f l).map (g f)
  | [] => rfl
  | (k, v) :: l => by
    by_cases h : f = k
    · subst h; simp only [List.map_cons, lookupBy, if_true, Option.map_some]
    · simp only [List.map_cons, lookupBy, if_neg h, lookupBy_map g f l]

/-- An external function's clause is among its `ensures`. -/
private theorem callClause_mem (tr : m.translate C₀ = .ok C) {f : Name} (hf : f ∈ m.external) :
    f ≠ "constructor" ∧
      ∃ d, lookupBy f C.funs = some d ∧ m.callClause f ∈ d.spec.ensures := by
  obtain ⟨acc, rfl⟩ := Machine.translate_eq_ok_iff.1 tr
  obtain ⟨-, some, ne⟩ := acc.declared f hf
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 some
  refine ⟨ne, Machine.ensure (m.callClause f) d, ?_, List.mem_append_right _ List.mem_cons_self⟩
  have h := lookupBy_map (fun f d =>
    if m.external.contains f then Machine.ensure (m.callClause f) d else d) f C₀.funs
  rw [hd, Option.map_some, if_pos (List.contains_iff_mem.2 hf)] at h
  exact h

private theorem initialClause_mem (tr : m.translate C₀ = .ok C) :
    ∃ d, C.ctor = some d ∧ m.initialClause ∈ d.spec.ensures := by
  obtain ⟨-, rfl⟩ := Machine.translate_eq_ok_iff.1 tr
  exact ⟨_, rfl, List.mem_append_right _ List.mem_cons_self⟩

private theorem factClause_mem (tr : m.translate C₀ = .ok C) {a : Fact} (ha : a ∈ m.facts) :
    m.factClause a ∈ C.inv := by
  obtain ⟨-, rfl⟩ := Machine.translate_eq_ok_iff.1 tr
  exact List.mem_append_right _ (.tail _ (List.mem_map_of_mem ha))

private theorem initial_state (tr : m.translate C₀ = .ok C) {S : Name} (h : S ∈ m.initial) :
    S ∈ m.states C := by
  obtain ⟨acc, rfl⟩ := Machine.translate_eq_ok_iff.1 tr
  exact acc.known ("the constructor", S) (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map_of_mem h)))

private theorem mem_linesOf {f : Name} {l : Line} (h : l ∈ m.linesOf f) : (f, l) ∈ m.lines := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  obtain ⟨hm, hk⟩ := List.mem_filter.1 hp
  exact beq_iff_eq.1 hk ▸ hm

private theorem target_state (tr : m.translate C₀ = .ok C) {f : Name} {l : Line}
    (h : l ∈ m.linesOf f) : l.target ∈ m.states C := by
  obtain ⟨acc, rfl⟩ := Machine.translate_eq_ok_iff.1 tr
  exact acc.known (s!"a transition of {f}", l.target) (List.mem_append_right _
    (List.mem_flatMap.2 ⟨(f, l), mem_linesOf h, List.mem_map.2
      ⟨l.target, List.mem_append_right _ List.mem_cons_self, rfl⟩⟩))

private theorem ofParts_none (free : m.Free C) (S : Name) : EnvKey.ofParts m.enum S = none := by
  have free := free.2
  unfold EnvKey.ofParts
  split
  all_goals first
    | rfl
    | (rename_i h; simp only [h, List.mem_cons, true_or, or_true, not_true_eq_false] at free)

/-- `VAR == E.S` is persistent: the check of the clauses refuses a transient
`VAR` and an enum named as an environment value. -/
private theorem state_persistent (tr : m.translate C₀ = .ok C) (S : Name) :
    Persistent C (.binop .eqB m.here (m.state S)) := by
  obtain ⟨acc, rfl⟩ := Machine.translate_eq_ok_iff.1 tr
  obtain ⟨-, -, -, lasting⟩ := acc.enumVar
  obtain ⟨unbound, free⟩ := acc.free
  refine ⟨fun x hx hT => ?_, ?_⟩
  · have hx : x = m.var ∨ x = m.enum := by
      simpa only [Machine.here, Machine.state, SpecExpr.names, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] using hx
    rcases hx with rfl | rfl
    · exact lasting hT
    · have ok := List.all_eq_true.1 C₀.transient_ok _ hT
      rw [show lookupBy m.enum C₀.vars = none from unbound] at ok
      cases ok
  · simp only [Machine.here, Machine.state, SpecExpr.any, SpecExpr.foldMap, ofParts_none ⟨unbound, free⟩,
      Option.isSome_none, Bool.false_eq_true, if_false, Option.getD_none, Bool.or_self]

/-! ## A world is in one state at most -/

private theorem resolve_root {r : Name} {T : Ty} (h : C.rootType r = some T) (Γ : NCtx) :
    (NPTerm.root (C := C) r).resolve Γ = .ok ⟨_, .app0 (.root r h)⟩ := by
  simp only [NPTerm.root, NTm.syn]
  split
  · rename_i T' h'
    cases h.symm.trans h'
    rfl
  · rename_i h'; cases h.symm.trans h'

private theorem numLit_uint {text : String} {n : Int} {v : PrimTy.uint.Denote}
    (h : numLit text n .uint = .ok v) : v.1 = n := by
  by_cases hr : PrimTy.uint.inRange n = true
  · rw [show numLit text n .uint = .ok (PrimTy.ofLit .uint n hr) from dif_pos hr] at h
    cases h
    rfl
  · rw [show numLit text n .uint = .error _ from dif_neg hr] at h
    cases h

private theorem eq_num {t : NTerm C} {Γ : NCtx} {p : PrimTy} {x : Tm C Γ.ctx (.val p)} {n : Int}
    (syn : t.checkAt? = none) (h : t.resolve Γ = .ok ⟨.val p, x⟩) :
    NRead.eq t (.num n) Γ = (numLit (toString n) n p).map fun v => .eq x (.app0 (.lit v)) := by
  have hv : t.resolveV Γ = .ok ⟨.prim p, x⟩ := by unfold NTm.resolveV; rw [h]; rfl
  have pair : NTm.resolvePairV t (NTerm.num n) Γ = (numLit (toString n) n p).map
      fun v => ⟨.prim p, x, .app0 (.lit v)⟩ := by
    unfold NTm.resolvePairV
    rw [syn, hv]
    change ((numLit (toString n) n p >>= fun v => pure (.app0 (.lit v))) >>= fun b =>
      pure (⟨.prim p, x, b⟩ : (v : NTm.VSort) × Tm C Γ.ctx v.srt × Tm C Γ.ctx v.srt)) = _
    cases numLit (toString n) n p <;> rfl
  unfold NRead.eq
  rw [pair]
  cases numLit (toString n) n p <;> rfl

/-- What `VAR == E.S` compiles to: the variable's word is the member's number. -/
private theorem stateFml_state (var : C.rootType m.var = some (.prim .uint))
    (free : m.Free C) {S : Name} {φ : Fml C []}
    (h : stateFml C (.binop .eqB m.here (m.state S)) = .ok φ) :
    ∃ (i : Nat) (v : PrimTy.uint.Denote), (m.states C).findIdx? (· == S) = some i ∧ v.1 = i ∧
      φ = .eq (.app2 .find (.app0 .storage) (.app0 (.root m.var var))) (.app0 (.lit v)) := by
  have this : (m.enum == "this") = false := beq_eq_false_iff_ne.2 fun h =>
    free.2 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [stateFml, Machine.here, Machine.state, SpecExpr.fml, SpecExpr.termPair, SpecExpr.term,
    SpecExpr.read, SpecExpr.path, SpecExpr.memPath, lookupBy, var, free.1, ofParts_none free, this,
    bind, Except.bind, pure, Except.pure, Option.isNone_none, Option.isNone_some, Option.isSome_none,
    Bool.and_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, Bool.true_or, decide_true,
    if_true, if_false] at h
  cases he : lookupBy m.enum C.enums with
  | none => simp only [he] at h; cases h
  | some ms =>
    cases hi : ms.findIdx? (· == S) with
    | none => simp only [he, hi] at h; cases h
    | some i =>
      simp only [he, hi] at h
      rw [if_neg (by simp only [reduceCtorEq, NTm.VSort.prim.injEq, decide_false, Bool.and_self,
        Bool.false_eq_true, not_false_eq_true])] at h
      change NRead.eq (NTerm.find .storage (NPTerm.root m.var)) (NTerm.num i) [] = .ok φ at h
      have find : (NTerm.find .storage (NPTerm.root (C := C) m.var)).resolve [] =
          .ok ⟨_, .app2 .find (.app0 .storage) (.app0 (.root m.var var))⟩ := by
        change ((NPTerm.root (C := C) m.var).resolve [] >>= _) = _
        rw [resolve_root var]
        rfl
      rw [eq_num rfl find] at h
      cases hn : numLit (toString (i : Int)) i .uint with
      | error e => rw [hn] at h; cases h
      | ok v =>
        rw [hn] at h
        cases h
        exact ⟨i, v, by rw [Machine.states, he]; exact hi, numLit_uint hn, rfl⟩

/-- **`At` is functional**: the members of the enum are different numbers. -/
theorem Machine.At.unique (tr : m.translate C₀ = .ok C) {s : World C} {S T : Name}
    (hS : m.At s S) (hT : m.At s T) : S = T := by
  obtain ⟨acc, rfl⟩ := Machine.translate_eq_ok_iff.1 tr
  have var : (m.annotate C₀).rootType m.var = some (.prim .uint) := acc.enumVar.1
  have free : m.Free (m.annotate C₀) := acc.free
  obtain ⟨φ, eφ, hφ⟩ := hS
  obtain ⟨ψ, eψ, hψ⟩ := hT
  obtain ⟨i, v, hi, hv, rfl⟩ := stateFml_state var free eφ
  obtain ⟨j, w, hj, hw, rfl⟩ := stateFml_state var free eψ
  have same : v = w := Option.some.inj (((holds_eq _ _ _).1 hφ).symm.trans ((holds_eq _ _ _).1 hψ))
  have ij : i = j := Int.ofNat.inj (hv.symm.trans ((congrArg (·.1) same).trans hw))
  subst ij
  obtain ⟨hlt, hs, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
  obtain ⟨_, ht, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
  exact (beq_iff_eq.1 hs).symm.trans (beq_iff_eq.1 ht)

/-! ## The induction -/

/-- The premises of the goal, for one contract, machine and interface. -/
structure Deployed (m : Machine) (C₀ C : Contract) (M : System C D A) (fn : A → Name) : Prop where
  translated : m.translate C₀ = .ok C
  persistent : ∀ e ∈ C.inv, Persistent C e
  ctor : Proved C "constructor"
  funs : ∀ f ∈ m.external, Proved C f
  interface : Interface M m.external fn

/-- What the induction carries: the world is reached, the invariants hold, and
the world is in a state of the machine. -/
structure Good (M : System C D A) (m : Machine) (s : World C) : Prop where
  reached : Lifetime.Reachable M s
  inv : ∀ e ∈ C.inv, Sat s e
  state : ∃ S ∈ m.states C, m.At s S

variable {E : Reading} {M : System C D A} {fn : A → Name}

/-- What holds at the end of a transaction holds of the world it commits. -/
private theorem PersistentKeeps.commit (keeps : PersistentKeeps) {e : SpecExpr}
    (p : Persistent C e) {τ : State C []} (h : SatIn τ e) : Sat (World.ofState τ) e :=
  keeps C e τ _ p (Int.le_refl _) (by
    simp only [World.ofState, World.observe, World.atTime, Storage.resetTransient_idem]) h

/-- Waiting, and the clock of a rolled-back transaction, keep a persistent clause. -/
private theorem PersistentKeeps.later (keeps : PersistentKeeps) {e : SpecExpr}
    (p : Persistent C e) {s : World C} {t : PrimTy.uint.Denote} (le : s.timestamp.1 ≤ t.1)
    (h : Sat s e) : Sat (s.atTime t) e :=
  keeps C e s.observe _ p le rfl h

/-- A transaction the world accepts reads a persistent clause as the world does. -/
private theorem PersistentKeeps.enter (keeps : PersistentKeeps) {e : SpecExpr}
    (p : Persistent C e) {s : World C} {tx : TTx} (acc : s.accepts tx)
    (h : Sat s e) : SatIn { s.observe with tx } e :=
  keeps C e s.observe _ p acc.2.1 (by
    simp only [World.ofState, World.observe, World.atTime, acc.1]) h

/-- **A move ends in a state of the machine**, if it starts in one. -/
theorem Machine.Moves.target (tr : m.translate C₀ = .ok C) {f : Name} {s t : World C}
    (move : m.Moves f s t) (here : ∃ S ∈ m.states C, m.At s S) : ∃ S ∈ m.states C, m.At t S := by
  obtain ⟨S, mem, hS⟩ := here
  rcases move with ⟨l, hl, -, -, -, ht⟩ | ⟨-, T, hsT, ht⟩
  · exact ⟨_, target_state tr hl, ht⟩
  · exact ⟨S, mem, hS.unique tr hsT ▸ ht⟩

/-- **Deployment** establishes the invariants and a declared state, an initial one. -/
theorem Deployed.init (P : Deployed m C₀ C M fn) (H : Hypotheses E) {d : D} {tx : TTx}
    {σ : State C []} (allowed : M.allowDeploy d tx) (run : C.deployT (M.deploy d) tx = .ok σ) :
    (∃ S ∈ m.initial, m.At (World.ofState σ) S) ∧ Good M m (World.ofState σ) := by
  obtain ⟨c, hc, clause⟩ := initialClause_mem P.translated
  obtain ⟨ens, τ, eq, inv⟩ := H.deploy C c tx _ hc P.ctor (P.interface.deploys d tx σ allowed run)
  obtain ⟨S, hS, at_S⟩ := H.initial m C₀ C tx _ P.translated (ens _ clause)
  exact ⟨⟨S, hS, at_S⟩, .init ⟨d, tx, σ, allowed, run, rfl⟩,
    fun e he => eq ▸ H.keeps.commit (P.persistent e he) (inv e he),
    S, initial_state P.translated hS, at_S⟩

/-- **A committed call** moves along a transition of its function, or keeps the
state when it has none, and keeps the invariants. -/
theorem Deployed.commit (P : Deployed m C₀ C M fn) (H : Hypotheses E) {s t : World C} {a : A}
    {tx : TTx} (good : Good M m s) (accepted : s.accepts tx) (allowed : M.allowCall s a tx)
    (run : M.run s a tx = .ok t) : m.Moves (fn a) s t ∧ Good M m t := by
  have ext : fn a ∈ m.external := (P.interface.lists _).2 ⟨a, rfl⟩
  obtain ⟨ne, d, hd, clause⟩ := callClause_mem P.translated ext
  obtain ⟨σ, -, enter, -, -⟩ := System.run_ok run
  obtain ⟨ens, τ, eq, inv⟩ := H.call C (fn a) d s tx σ t ne hd (P.funs _ ext) accepted enter
    (fun e he => H.keeps.enter (P.persistent e he) accepted (good.inv e he))
    (P.interface.calls s a tx σ t good.reached accepted allowed enter run)
  have move := H.moves m C₀ C (fn a) s tx t P.translated ext good.state (ens _ clause)
  exact ⟨move, .step good.reached (.commit accepted allowed run),
    fun e he => eq ▸ H.keeps.commit (P.persistent e he) (inv e he),
    move.target P.translated good.state⟩

/-- **Waiting and rollback** keep the state and the invariants. -/
theorem Deployed.later (P : Deployed m C₀ C M fn) (H : Hypotheses E) {s : World C}
    {t : PrimTy.uint.Denote} (good : Good M m s) (le : s.timestamp.1 ≤ t.1) :
    Good M m (s.atTime t) :=
  let ⟨S, mem, hS⟩ := good.state
  ⟨.step good.reached (.wait le), fun e he => H.keeps.later (P.persistent e he) le (good.inv e he),
    S, mem, H.keeps.later (state_persistent P.translated S) le hS⟩

/-- **The induction**: what it carries is an invariant of the transition system. -/
theorem Deployed.invariant (P : Deployed m C₀ C M fn) (H : Hypotheses E) :
    Lifetime.Invariant M (Good M m) :=
  .ofRuns (fun _ _ _ allowed run => (P.init H allowed run).2)
    (fun _ _ _ _ accepted allowed good run => (P.commit H good accepted allowed run).2)
    fun _ _ le good => P.later H good le

/-- In a state, the facts of that state hold. -/
theorem Good.facts (tr : m.translate C₀ = .ok C) (fact : FactHolds) {s : World C}
    (good : Good M m s) {S : Name} (here : m.At s S) {a : Fact} (ha : a ∈ m.facts)
    (hS : S ∈ a.states) : Sat s a.holds :=
  fact m C₀ C s a S tr ha hS here (good.inv _ (factClause_mem tr ha))

/-- **The lifetime half of the goal `machineSpecs`, from the hypotheses.** The
goal stays open until `ms3-machine-lifetime-bridge` discharges them, `CallHolds`
and `DeployHolds` by `ms3b-machine-obligation-run`, the others by
`ms3c-machine-clause-meaning`. -/
theorem machineLifetime_of (H : Hypotheses E) : Goals.machineLifetime := by
  intro m C₀ C D A M fn tr persistent ctor funs interface
  have P : Deployed m C₀ C M fn := ⟨tr, persistent, ctor, funs, interface⟩
  have always := (P.invariant H).always
  refine ⟨fun s a tx t reached accepted allowed run =>
    (P.commit H (always s reached) accepted allowed run).1, fun s reached => ?_⟩
  obtain ⟨S, mem, hS⟩ := (always s reached).state
  exact ⟨S, mem, hS, fun a ha h => (always s reached).facts tr H.fact hS ha h⟩

/-! ## Absorbing states -/

/-- Every transition out of `S` leads back to `S`. -/
def Machine.Absorbing (m : Machine) (S : Name) : Prop :=
  ∀ p ∈ m.lines, S ∈ p.2.sources → p.2.target = S

/-- A state no transition leaves is absorbing. -/
theorem Machine.absorbing_of_final {S : Name} (h : m.final S = true) : m.Absorbing S := by
  intro p hp hS
  simp only [Machine.final, Bool.not_eq_true', List.any_eq_false] at h
  exact absurd (List.contains_iff_mem.2 hS) (h p hp)

/-- One step from an absorbing state ends in it, whatever it does. -/
theorem Deployed.absorbing_step (P : Deployed m C₀ C M fn) (H : Hypotheses E) {S : Name}
    (stuck : m.Absorbing S) {s t : World C} {e : Event A} (good : Good M m s)
    (here : m.At s S) (step : Step M s e t) : m.At t S := by
  have later {t} := H.keeps.later (state_persistent P.translated S) (s := s) (t := t)
  cases step with
  | commit accepted allowed run =>
    rcases (P.commit H good accepted allowed run).1 with ⟨l, hl, T, hT, hsT, ht⟩ | ⟨-, T, hsT, ht⟩
    · have eq := here.unique P.translated hsT
      exact stuck _ (mem_linesOf hl) (eq ▸ hT) ▸ ht
    · exact here.unique P.translated hsT ▸ ht
  | rollback accepted _ _ _ => exact later accepted.2.1 here
  | wait le => exact later le here

/-- **An absorbing state is never left**: every trace from a reachable world in
it ends in it. Every prefix of a trace is a trace, so this covers each world on
the way. -/
theorem Deployed.absorbing (P : Deployed m C₀ C M fn) (H : Hypotheses E) {S : Name}
    (stuck : m.Absorbing S) {s t : World C} {es : List (Event A)} (path : Trace M s es t)
    (reached : Lifetime.Reachable M s) (here : m.At s S) : m.At t S :=
  match path with
  | .nil _ => here
  | .cons step rest => P.absorbing H stuck rest (.step reached step)
      (P.absorbing_step H stuck ((P.invariant H).always s reached) here step)

/-- info: 'Solidity.MachineSpec.machineLifetime_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms machineLifetime_of
/-- info: 'Solidity.MachineSpec.Deployed.absorbing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Deployed.absorbing

end Solidity.MachineSpec
