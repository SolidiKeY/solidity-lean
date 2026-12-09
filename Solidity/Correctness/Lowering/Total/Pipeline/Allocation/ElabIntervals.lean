import Solidity.Correctness.Lowering.Total.Pipeline.Allocation
import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopCounter
import Solidity.Goals.ElabTotal

/-!
# Elaboration-side fresh-counter facts of successful runs (w3l-allocation-elab-intervals)

Invariants of runs of the elaborator's own terms, threaded through all three
state layers (scope, locals with counter, memo). No scope relation, protected
list or allocation relation is defined here.

## Proved

* **Sites**: `freshCapture_ran` (the identifier is `.fresh base n`, the counter
  `n + 1`, nothing else moves) and `fresh_spelling_inj` (two supported
  spellings are equal only at one base and index, by `FreshNames.roundTrip`).
* **The call bracket**, at every record and, by `hk`'s `ElabKernelNames`, at
  the knot (`elabCallRet_ran`): a successful `elabCallRet` is its core run
  between `CallMemo.enter` and `CallMemo.leave`. Unshared: from the caller's
  state. First shared call: the same, the memo extended by the callee's start.
  Memo hit: the core runs from the recorded start with the memo unchanged and
  the caller ends at `max end n`; its identifiers are numbered from the first
  call's start, not from `n`. `elabCallRet_hit_le` and `elabCallRet_le` give
  (a) there.
* **The inlined body** (`inlinedBody_ran`, every record): `calleeBody`, then
  the record's block in the frame from `k₁` under the scope that records
  `(k₀, k₁)`; the caller's locals afterwards are exactly the ones passed.
* **Callee-local rebinding** (`renameStmts_grows`, from `hk`'s
  `ElabKernelHelpers`): every successful `renameStmts` keeps the counter.
* **Blocks** (`elabStmtsP_ran`): a block's run is its statements' runs in
  sequence, so `Grows` passes from `elabStmtP` to `elabStmtsP`.

## Not proved, and why

Facts (a)–(d) for a whole run of `elabStmtP`, `hoist` or `elabCallRetCore` are
**not** derived. `ElabKernelInduction` constrains five fields and its step
ranges over every record; an arm that calls another field (`elabBranch`,
`elabCall`, `hoistTop`, …) has no hypothesis on it, and the step at the
counter predicate is refutable (kernel-checked in the example file,
`grows_step_refuted`). The equations alone do not give induction over runs
(the knot's measure is open, `Syntax/Elab/MeasureV3.lean`). What is needed is
an induction clause over the three generators (as `CompositionV2.AssembledInduction`)
or the knot's totalization; neither is a clause of `elabKernelTotal` today.

Three patterns of the source bound what (b) and (c) can say (controls in the
example file): the ternary probe (`hoistWith`) restores the saved state after a
capture, so the same index is issued twice in one run; a memo hit renumbers
from the first call's start, so a second call issues the first call's
identifiers again; a recursive frame is elaborated by a nested run from `k₁`
with an empty memo, once per depth, with the same identifiers.
-/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

open Solidity.Goals (elabKernelTotal)
open Semantics

/-- The whole threaded run of an elaboration. -/
abbrev run {α : Type} (x : ElabM α) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    Except String ((α × (ECtx × Nat)) × CallMemo) :=
  ((x.run sc).run st).run m

/-- Every successful run keeps the fresh counter (fact (a) of one term). -/
def Grows {α : Type} (x : ElabM α) : Prop :=
  ∀ sc st m b st' m', run x sc st m = .ok ((b, st'), m') → st.2 ≤ st'.2

theorem bind_ran {α β : Type} (x : ElabM α) (f : α → ElabM β) (sc : ElabScope)
    (st : ECtx × Nat) (m : CallMemo) (r : (β × (ECtx × Nat)) × CallMemo) :
    run (x >>= f) sc st m = .ok r ↔
      ∃ b st' m', run x sc st m = .ok ((b, st'), m') ∧ run (f b) sc st' m' = .ok r := by
  show (x sc st m).bind (fun p => f p.1.1 sc p.1.2 p.2) = .ok r ↔
    ∃ b st' m', x sc st m = .ok ((b, st'), m') ∧ f b sc st' m' = .ok r
  cases x sc st m with
  | error e => exact ⟨fun k => (nomatch k), fun ⟨_, _, _, k, _⟩ => (nomatch k)⟩
  | ok v =>
    obtain ⟨⟨b, st'⟩, m'⟩ := v
    exact ⟨fun k => ⟨b, st', m', rfl, k⟩, fun ⟨_, _, _, k, k'⟩ => by cases k; exact k'⟩

theorem grows_pure {α : Type} (a : α) : Grows (pure a : ElabM α) := by
  intro sc st m b st' m' h; cases h; exact Nat.le_refl _

theorem grows_bind {α β : Type} {x : ElabM α} {f : α → ElabM β} (hx : Grows x)
    (hf : ∀ a, Grows (f a)) : Grows (x >>= f) := by
  intro sc st m b st' m' h
  obtain ⟨a, st1, m1, h1, h2⟩ := (bind_ran x f sc st m _).1 h
  exact Nat.le_trans (hx _ _ _ _ _ _ h1) (hf a _ _ _ _ _ _ h2)

theorem grows_throw {α : Type} (e : String) : Grows (throw e : ElabM α) :=
  fun _ _ _ _ _ _ h => nomatch h

theorem grows_lift {α : Type} (x : Except String α) : Grows (ElabM.lift x) := by
  intro sc st m b st' m' h
  cases x with
  | error e => cases h
  | ok a => cases h; exact Nat.le_refl _

/-- **An allocation site**: the identifier's index is the counter before, the
counter after is one more, and neither locals nor memo move. -/
theorem freshCapture_ran {base : String} {sc : ElabScope} {st st' : ECtx × Nat}
    {m m' : CallMemo} {x : Var} (h : run (freshCapture base) sc st m = .ok ((x, st'), m')) :
    x = .fresh base st.2 ∧ st' = (st.1, st.2 + 1) ∧ m' = m := by
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem grows_freshCapture (base : String) : Grows (freshCapture base) := by
  intro sc st m b st' m' h
  obtain ⟨_, rfl, _⟩ := freshCapture_ran h
  exact Nat.le_succ _

/-- Two supported fresh spellings agree only at one base and one index. -/
theorem fresh_spelling_inj [FreshNames] {b b' : String} {i j : Nat}
    (hb : b ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"])
    (hb' : b' ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"])
    (h : toString (Var.fresh b i) = toString (Var.fresh b' j)) : b = b' ∧ i = j := by
  have e := (FreshNames.roundTrip b hb i).symm.trans
    ((congrArg FreshNames.parse h).trans (FreshNames.roundTrip b' hb' j))
  cases e; exact ⟨rfl, rfl⟩

/-! ## The call bracket -/

/-- `x` between `CallMemo.enter` and `CallMemo.leave`, as `elabCallRetWith` runs its core. -/
def bracket {α : Type} (shared : Bool) (f : String) (selfFrame : Bool) (x : ElabM α) : ElabM α := do
  let entry ← CallMemo.enter shared f selfFrame
  let r ← x
  CallMemo.leave entry
  pure r

/-- **The bracket's successful runs**, exactly: unshared, first shared call, memo hit. -/
theorem bracket_ran {α : Type} (shared : Bool) (f : String) (selfFrame : Bool) (x : ElabM α)
    (sc : ElabScope) (Γ Γ' : ECtx) (n n' : Nat) (m m' : CallMemo) (r : α) :
    run (bracket shared f selfFrame x) sc (Γ, n) m = .ok ((r, (Γ', n')), m') ↔
      (shared = false ∧ run x sc (Γ, n) m = .ok ((r, (Γ', n')), m')) ∨
      (shared = true ∧ lookupBy (calleeKey f selfFrame sc) m.starts = none ∧
        run x sc (Γ, n) { m with starts := (calleeKey f selfFrame sc, n) :: m.starts } =
          .ok ((r, (Γ', n')), m')) ∨
      (shared = true ∧ ∃ start k, lookupBy (calleeKey f selfFrame sc) m.starts = some start ∧
        run x sc (Γ, start) m = .ok ((r, (Γ', k)), m') ∧ n' = max k n) := by
  have leave (entry : Option Nat × Nat) (b : α) (Γ1 : ECtx) (k : Nat) (m1 : CallMemo) :
      run (CallMemo.leave entry >>= fun _ => (pure b : ElabM α)) sc (Γ1, k) m1 =
        .ok ((b, (Γ1, if entry.1.isSome then max k entry.2 else k)), m1) := by
    rcases entry with ⟨_ | s, c⟩ <;> rfl
  have enter : run (CallMemo.enter shared f selfFrame) sc (Γ, n) m = _ :=
    enter_run shared f selfFrame sc Γ n m
  unfold bracket
  constructor
  · intro h
    obtain ⟨entry, st1, m1, he, h⟩ := (bind_ran _ _ _ _ _ _).1 h
    obtain ⟨b, ⟨Γ1, k⟩, m2, hx, h⟩ := (bind_ran _ _ _ _ _ _).1 h
    have hl := (leave entry b Γ1 k m2).symm.trans h
    rw [enter] at he
    cases shared with
    | false => cases he; cases hl; exact .inl ⟨rfl, hx⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
      cases hlook : lookupBy (calleeKey f selfFrame sc) m.starts with
      | none => rw [hlook] at he; cases he; cases hl; exact .inr (.inl ⟨rfl, rfl, hx⟩)
      | some s =>
        rw [hlook] at he; cases he; cases hl
        exact .inr (.inr ⟨rfl, s, k, rfl, hx, rfl⟩)
  · intro h
    refine (bind_ran _ _ _ _ _ _).2 ?_
    rw [enter]
    rcases h with ⟨rfl, hx⟩ | ⟨rfl, hlook, hx⟩ | ⟨rfl, s, k, hlook, hx, rfl⟩
    · exact ⟨_, _, _, rfl, (bind_ran _ _ _ _ _ _).2 ⟨_, _, _, hx, leave _ _ _ _ _⟩⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlook]
      exact ⟨_, _, _, rfl, (bind_ran _ _ _ _ _ _).2 ⟨_, _, _, hx, leave _ _ _ _ _⟩⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlook]
      exact ⟨_, _, _, rfl, (bind_ran _ _ _ _ _ _).2 ⟨_, _, _, hx, leave _ _ _ _ _⟩⟩

/-! ## Callee-local rebinding: terms that keep locals and memo -/

/-- Every successful run keeps the locals and the memo and does not lower the counter. -/
def Keeps {α : Type} (x : ElabM α) : Prop :=
  ∀ sc st m b st' m', run x sc st m = .ok ((b, st'), m') → st'.1 = st.1 ∧ st.2 ≤ st'.2 ∧ m' = m

theorem Keeps.grows {α : Type} {x : ElabM α} (h : Keeps x) : Grows x :=
  fun sc st m b st' m' r => (h sc st m b st' m' r).2.1

theorem keeps_pure {α : Type} (a : α) : Keeps (pure a : ElabM α) := by
  intro sc st m b st' m' h; cases h; exact ⟨rfl, Nat.le_refl _, rfl⟩

theorem keeps_bind {α β : Type} {x : ElabM α} {f : α → ElabM β} (hx : Keeps x)
    (hf : ∀ a, Keeps (f a)) : Keeps (x >>= f) := by
  intro sc st m b st' m' h
  obtain ⟨a, st1, m1, h1, h2⟩ := (bind_ran x f sc st m _).1 h
  obtain ⟨l1, c1, e1⟩ := hx _ _ _ _ _ _ h1
  obtain ⟨l2, c2, e2⟩ := hf a _ _ _ _ _ _ h2
  exact ⟨l2.trans l1, Nat.le_trans c1 c2, e2.trans e1⟩

theorem keeps_throw {α : Type} (e : String) : Keeps (throw e : ElabM α) :=
  fun _ _ _ _ _ _ h => nomatch h

theorem keeps_lift {α : Type} (x : Except String α) : Keeps (ElabM.lift x) := by
  intro sc st m b st' m' h
  cases x with
  | error e => cases h
  | ok a => cases h; exact ⟨rfl, Nat.le_refl _, rfl⟩

theorem keeps_freshCapture (base : String) : Keeps (freshCapture base) := by
  intro sc st m b st' m' h
  obtain ⟨_, rfl, rfl⟩ := freshCapture_ran h
  exact ⟨rfl, Nat.le_succ _, rfl⟩

theorem keeps_forIn {α β : Type} (l : List α) (init : β) (f : α → β → ElabM (ForInStep β))
    (hf : ∀ a b, Keeps (f a b)) : Keeps (forIn l init f) := by
  induction l generalizing init with
  | nil => exact keeps_pure _
  | cons a l ih =>
    rw [List.forIn_cons]
    refine keeps_bind (hf a init) fun r => ?_
    cases r with
    | done b => exact keeps_pure _
    | yield b => exact ih b

-- One step of a `Keeps` proof over a `do` block; `tail`, `ih` and `h` are the
-- induction's (unhygienic on purpose).
set_option hygiene false in
local macro "keeps_step" : tactic => `(tactic| first
  | with_reducible exact keeps_pure _ | with_reducible exact keeps_throw _
  | with_reducible exact keeps_freshCapture _ | with_reducible exact keeps_lift _
  | with_reducible exact tail _
  | (with_reducible refine ih _ _ ?_
     simp only [CalleeKernel.listWeight, CalleeKernel.stmtWeight,
       CalleeKernel.listWeight_append] at h ⊢
     omega)
  | with_reducible apply keeps_bind | with_reducible apply keeps_forIn
  | split | (with_reducible intro _; try dsimp only))

open CalleeKernel in
/-- **Callee-local rebinding**: `renameStmts` allocates by `freshCapture` only. -/
theorem renameStmts_keeps [FreshNames] (n : Nat) :
    ∀ (ρ : List (String × String)) (ss : List RawStmt), listWeight ss ≤ n →
      Keeps (renameStmts ρ ss) := by
  induction n with
  | zero =>
    intro ρ ss h
    cases ss with
    | nil => rw [renameStmts_nil]; exact keeps_pure _
    | cons s ss =>
      have := stmtWeight_pos s
      simp only [listWeight] at h; omega
  | succ n ih =>
    intro ρ ss h
    cases ss with
    | nil => rw [renameStmts_nil]; exact keeps_pure _
    | cons s ss =>
      have tail (ρ' : List (String × String)) : Keeps (renameStmts ρ' ss) := by
        refine ih ρ' ss ?_
        have := stmtWeight_pos s
        simp only [listWeight] at h; omega
      have leaf (s : RawStmt) (hs : s.renameLeaf = true) : Keeps (renameStmts ρ (s :: ss)) := by
        rw [renameStmts_leaf ρ ss s hs]; repeat keeps_step
      cases s
      case send T x e a g =>
        cases T <;> cases x <;> first
          | (refine leaf _ ?_; rfl)
          | (rw [renameStmts_send]; repeat keeps_step)
      case forLoop a i c u b =>
        cases i with
        | nil => rw [renameStmts_forLoop_nil]; repeat keeps_step
        | cons s₀ i =>
          have := stmtWeight_pos s₀
          rw [renameStmts_forLoop_cons]; repeat keeps_step
      all_goals first
        | (refine leaf _ ?_; rfl)
        | (first
            | rw [renameStmts_decl] | rw [renameStmts_declStorage] | rw [renameStmts_declMemory]
            | rw [renameStmts_declStoragePush] | rw [renameStmts_declPush] | rw [renameStmts_ite]
            | rw [renameStmts_unchecked] | rw [renameStmts_checked] | rw [renameStmts_block]
            | rw [renameStmts_tupleDecl] | rw [renameStmts_tryCall] | rw [renameStmts_whileLoop]
            | rw [renameStmts_doWhile] | rw [renameStmts_loop]
           repeat keeps_step)

theorem renameStmts_keeps' [FreshNames] (ρ : List (String × String)) (ss : List RawStmt) :
    Keeps (renameStmts ρ ss) :=
  renameStmts_keeps _ ρ ss (Nat.le_refl _)

/-- `lowerLoops` on the elaboration side, from the landed lowering export. -/
theorem lowerLoops_keeps [FreshNames] (rs : Option (List String)) (ss : List RawStmt) :
    Keeps (lowerLoops rs ss) := fun sc st m b st' m' h =>
  LoopCounter.lowerLoops_preserves rs ss b sc ⟨st, m⟩ ⟨st', m'⟩ h

theorem keeps_read : Keeps (read : ElabM ElabScope) := by
  intro sc st m b st' m' h; cases h; exact ⟨rfl, Nat.le_refl _, rfl⟩

-- A `Keeps` proof over a `do` block whose calls are the lemmas above (`known`: unhygienic).
set_option hygiene false in
local macro "keeps_one" : tactic => `(tactic| (first
  | with_reducible exact keeps_pure _ | with_reducible exact keeps_throw _
  | with_reducible exact keeps_freshCapture _ | with_reducible exact keeps_lift _
  | with_reducible exact renameStmts_keeps' _ _ | with_reducible exact lowerLoops_keeps _ _
  | with_reducible exact keeps_read | with_reducible apply known
  | with_reducible apply keeps_bind | with_reducible apply keeps_forIn
  | (with_reducible intro _; try dsimp only) | split))

-- By rounds: `repeat` nests one macro expansion per step and runs out of recursion depth.
local macro "keeps_auto" : tactic => `(tactic| repeat (any_goals keeps_one))

theorem modifierFrame_keeps [FreshNames] (C : Contract) (d : FunDecl) (ρ incoming : List (String × String))
    (inner : List RawStmt) : Keeps (modifierFrame C d ρ incoming inner) := by
  unfold modifierFrame
  keeps_auto

theorem wrapMod_keeps [FreshNames] (C : Contract) (frame : Option (FunDecl × List (String × String)))
    (m : ModApp) (inner : List RawStmt) : Keeps (wrapMod C frame m inner) := by
  have known := modifierFrame_keeps C
  unfold wrapMod
  keeps_auto

theorem wrapMods_keeps [FreshNames] (C : Contract) (body : List RawStmt)
    (frame : Option (FunDecl × List (String × String))) (ms : List ModApp) :
    Keeps (wrapMods C body frame ms) := by
  induction ms with
  | nil => exact keeps_pure _
  | cons m ms ih => exact keeps_bind ih fun inner => wrapMod_keeps C frame m inner

/-- **A callee's body, prepared** (`renameStmts`, `lowerLoops`, `lowerReturns`,
`wrapMods`, `freshenBlocks`): the caller's locals and memo are kept and the
counter does not decrease; its allocations are the callee-local identifiers. -/
theorem calleeBody_keeps [FreshNames] (C : Contract) (d : FunDecl) (ρ : List (String × String))
    (ctor selfFrame : Bool) (Γf : ECtx) : Keeps (calleeBody C d ρ ctor selfFrame Γf) := by
  have known := wrapMods_keeps C
  unfold calleeBody
  keeps_auto

/-! ## The call bracket at the knot, the inlined body, blocks -/

section Knot

variable [FreshNames] (C : Contract)

omit [FreshNames] in
theorem read_bind_run {α : Type} (k : ElabScope → ElabM α) (sc : ElabScope) (st : ECtx × Nat)
    (m : CallMemo) : run (read >>= k) sc st m = run (k sc) sc st m := rfl

/-- The scope an inlined body is elaborated under: the callee's functions, its
frame flags, and its locals' interval `(k₀, k₁)` recorded. -/
def bodyScope (sc : ElabScope) (scope : List (Name × FunDecl)) (selfFrame : Bool) (k₀ k₁ : Nat) :
    ElabScope :=
  { sc with funs := scope, top := false, selfFrame := selfFrame, unchecked := false,
            inlined := (k₀, k₁) :: sc.inlined }

/-- Whether `elabCallRetWith` shares the callee's numbering at the scope `sc`. -/
def sharedAt (sc : ElabScope) (f : String) (targets ctor : Bool) : Bool :=
  !ctor && !targets && sc.recs.all (·.name != f) && !isRecursiveC C f &&
    ((sc.funs.find? (·.1 == f)).map (·.2.endsWithCall)).getD false

/-- `elabCallRetWith` is its core in the bracket, at every record. -/
theorem elabCallRetWith_run (rc : ElabRec C) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    run (elabCallRetWith C rc f args res resW targets ctor resNew selfFrame) sc st m =
      run (bracket (sharedAt C sc f targets ctor) f (selfFrame || sc.selfFrame)
        (elabCallRetCore C rc f args res resW targets ctor resNew selfFrame)) sc st m := by
  unfold elabCallRetWith
  exact read_bind_run _ sc st m

/-- **The actual `elabCallRet`** (from `hk`): unshared, first shared call, or memo
hit, with the exact counter, locals and memo of each (`bracket_ran`). -/
theorem elabCallRet_ran (hk : elabKernelTotal) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (Γ Γ' : ECtx) (n n' : Nat) (m m' : CallMemo)
    (r : SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)) :
    let core := elabCallRetCore C (elabRec C ()) f args res resW targets ctor resNew selfFrame
    let key := calleeKey f (selfFrame || sc.selfFrame) sc
    run (elabCallRet C f args res resW targets ctor resNew selfFrame) sc (Γ, n) m =
        .ok ((r, (Γ', n')), m') ↔
      (sharedAt C sc f targets ctor = false ∧ run core sc (Γ, n) m = .ok ((r, (Γ', n')), m')) ∨
      (sharedAt C sc f targets ctor = true ∧ lookupBy key m.starts = none ∧
        run core sc (Γ, n) { m with starts := (key, n) :: m.starts } = .ok ((r, (Γ', n')), m')) ∨
      (sharedAt C sc f targets ctor = true ∧ ∃ start k, lookupBy key m.starts = some start ∧
        run core sc (Γ, start) m = .ok ((r, (Γ', k)), m') ∧ n' = max k n) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, names⟩ := (hk.1 C).2.1
  rw [names, elabCallRetWith_run]
  exact bracket_ran _ _ _ _ _ _ _ _ _ _ _ _

/-- (a) at a memo hit, with no hypothesis on the core: the caller's counter is kept. -/
theorem elabCallRet_hit_le (hk : elabKernelTotal) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (sc : ElabScope) (Γ Γ' : ECtx) (n n' start : Nat) (m m' : CallMemo)
    (r : SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy))
    (shared : sharedAt C sc f targets ctor = true)
    (hit : lookupBy (calleeKey f (selfFrame || sc.selfFrame) sc) m.starts = some start)
    (h : run (elabCallRet C f args res resW targets ctor resNew selfFrame) sc (Γ, n) m =
      .ok ((r, (Γ', n')), m')) : n ≤ n' := by
  rcases (elabCallRet_ran C hk f args res resW targets ctor resNew selfFrame sc Γ Γ' n n' m m' r).1 h
    with ⟨no, _⟩ | ⟨_, miss, _⟩ | ⟨_, _, k, _, _, rfl⟩
  · rw [shared] at no; cases no
  · rw [hit] at miss; cases miss
  · exact Nat.le_max_right k n

/-- (a) for the actual `elabCallRet`, given it for its core. -/
theorem elabCallRet_le (hk : elabKernelTotal) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (core : Grows (elabCallRetCore C (elabRec C ()) f args res resW targets ctor resNew selfFrame)) :
    Grows (elabCallRet C f args res resW targets ctor resNew selfFrame) := by
  rintro sc ⟨Γ, n⟩ m r ⟨Γ', n'⟩ m' h
  rcases (elabCallRet_ran C hk f args res resW targets ctor resNew selfFrame sc Γ Γ' n n' m m' r).1 h
    with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, k, _, _, rfl⟩
  · exact core _ _ _ _ _ _ h
  · exact core _ _ _ _ _ _ h
  · exact Nat.le_max_right k n

/-- **The inlined body**, at every record: the prepared body, then the record's
block in the frame from the counter `k₁` after preparation, under `bodyScope`. The caller's locals afterwards are exactly `Γ`, the
counter the block's, the memo the block's (the logical `CallMemo.body?` is
`none`: a shared body is elaborated again, from the same start). -/
theorem inlinedBody_ran (rc : ElabRec C) (f : String) (d : FunDecl) (ρ : List (String × String))
    (shared ctor selfFrame : Bool) (scope : List (Name × FunDecl)) (k₀ : Nat) (Γ Γf : ECtx)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (P : SProg C) :
    run (inlinedBody C rc f d ρ shared ctor selfFrame scope k₀ Γ Γf) sc st m = .ok ((P, st'), m') ↔
      ∃ body st1 m1 Γ2 k, run (calleeBody C d ρ ctor selfFrame Γf) sc st m = .ok ((body, st1), m1) ∧
        run (rc.elabStmtsP body) (bodyScope sc scope selfFrame k₀ st1.2) (Γf, st1.2) m1 =
          .ok ((P, (Γ2, k)), m') ∧ st' = (Γ, k) := by
  have e : run (inlinedBody C rc f d ρ shared ctor selfFrame scope k₀ Γ Γf) sc st m =
      run (calleeBody C d ρ ctor selfFrame Γf >>= fun body => fun sc' st1 m1 =>
        (rc.elabStmtsP body (bodyScope sc' scope selfFrame k₀ st1.2) (Γf, st1.2) m1).map
          fun out => ((out.1.1, (Γ, out.1.2.2)), out.2)) sc st m := by
    unfold inlinedBody
    refine (read_bind_run _ sc st m).trans ?_
    cases shared <;> rfl
  rw [e, bind_ran]
  constructor
  · rintro ⟨body, st1, m1, hb, h⟩
    change (rc.elabStmtsP body _ (Γf, st1.2) m1).map _ = _ at h
    cases hx : rc.elabStmtsP body (bodyScope sc scope selfFrame k₀ st1.2) (Γf, st1.2) m1 with
    | error e => rw [hx] at h; cases h
    | ok out =>
      obtain ⟨⟨P', Γ2, k⟩, m2⟩ := out
      rw [hx] at h; cases h
      exact ⟨body, st1, m1, Γ2, k, hb, hx, rfl⟩
  · rintro ⟨body, st1, m1, Γ2, k, hb, hx, rfl⟩
    refine ⟨body, st1, m1, hb, ?_⟩
    change (rc.elabStmtsP body (bodyScope sc scope selfFrame k₀ st1.2) (Γf, st1.2) m1).map _ = _
    rw [show rc.elabStmtsP body _ (Γf, st1.2) m1 = _ from hx]; rfl

/-- **A block** is its statements in sequence, each from where the last ended. -/
theorem elabStmtsP_ran (s : RawStmt) (ss : List RawStmt) (sc : ElabScope) (st st' : ECtx × Nat)
    (m m' : CallMemo) (R : SProg C) :
    run (elabStmtsP C (s :: ss)) sc st m = .ok ((R, st'), m') ↔
      ∃ P Q st1 m1, run (elabStmtP C s) sc st m = .ok ((P, st1), m1) ∧
        run (elabStmtsP C ss) sc st1 m1 = .ok ((Q, st'), m') ∧ R = P ++ Q := by
  rw [elabStmtsP_cons, bind_ran]
  constructor
  · rintro ⟨P, st1, m1, hp, h⟩
    obtain ⟨Q, st2, m2, hq, h⟩ := (bind_ran _ _ _ _ _ _).1 h
    cases h; exact ⟨P, Q, st1, m1, hp, hq, rfl⟩
  · rintro ⟨P, Q, st1, m1, hp, hq, rfl⟩
    exact ⟨P, st1, m1, hp, (bind_ran _ _ _ _ _ _).2 ⟨Q, _, _, hq, rfl⟩⟩

/-- (a) passes from statements to blocks. -/
theorem elabStmtsP_grows (stmt : ∀ s, Grows (elabStmtP C s)) : ∀ ss, Grows (elabStmtsP C ss)
  | [] => grows_pure _
  | s :: ss => by
    rw [elabStmtsP_cons]
    exact grows_bind (stmt s) fun _ => grows_bind (elabStmtsP_grows stmt ss) fun _ => grows_pure _

end Knot

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
