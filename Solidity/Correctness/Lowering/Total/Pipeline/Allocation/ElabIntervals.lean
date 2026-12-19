import Solidity.Correctness.Lowering.Total.Pipeline.Allocation
import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopCounter
import Solidity.Goals.ElabTotal

/-!
# Elaboration-side fresh-counter facts of successful runs (w3l-allocation-elab-intervals)

Facts of runs of the elaborator's own terms through all three state layers
(scope, locals with counter, memo). No scope relation, protected list or
allocation relation is defined.

Proved:
* `freshCapture_ran`, `fresh_spelling_inj`: one allocation site; supported
  spellings are equal only at one base and index.
* `bracket_ran`, and from `hk` `elabCallRet_ran`: a successful `elabCallRet` is
  its core between `CallMemo.enter` and `CallMemo.leave`: unshared, first shared
  call (start recorded), or memo hit (the core runs from the recorded start,
  `enter` keeps the memo, the caller ends at `max end n`; `elabCallRet_hit_le`: (a)).
  The core's own allocations are not characterized.
* `inlinedBody_ran` (every record): `calleeBody`, then the record's block in the
  frame from `k₁` under `bodyScope`; the caller's locals after are those passed.
* `calleeBody_keeps`: preparing a callee's body (`renameStmts`, `wrapMods`)
  keeps locals and memo and does not lower the counter.

Not proved: (a)–(d) for a whole run of `elabStmtP`, `hoist` or
`elabCallRetCore`. `ElabKernelInduction` constrains five fields over every
record; its step at the counter predicate is false (`grows_step_refuted`,
example file), and no other route from `elabKernelTotal` was found (not a proof
that (a) is underivable). `Goals.elabKernelTotalV2` (H9591) adds induction over
the three generators; its step for the counter, and (b)–(d) over allocation
events (H9594), are not proved or stated here.

Toward that step (section "Counter floors"): `Above n`, a floor the counter
keeps, closed under the probe's `get … set`; `above_bracket` and
`elabCallRetWith_above` (the call arm keeps a floor its core keeps, memo hit
included); and floors for the capture helpers and the small arms
(`captureExpr_above`, `forceArg_above`, `branch_above`, `hoistArgs_above`, …).
`hoistWith_*_above`: nineteen arms of `hoistWith` (field, index, binop, unop,
ternary with its probes, incDec, named, modular, newArr, tuple, assign,
opAssign, and the calls `#bytesIndex`, `#sliceIndex`, `#sliceAt`,
`#sliceLength`, `#sliceDecode`, `#sliceCopy`, `#array`), by the folded head.
`hoistWith_general_above`: the general call arm (builtins, casts, `abi.*`,
hashes, function values, declared functions); `hoistWith_call_above`: every
call. `hoistWith_above`: **`hoistWith` keeps a floor at every record whose
fields do** (`HoistFloors`), given the floors of `rc.fnMemoryDispatch` and of
`abiDecodeWith` at those fields: its `abiReadGen` recursion is not proved here.
Producer arms so far: `elabCtor_above`, `extDispatch_above` (`ProdFloors`).
Not yet: `abiDecodeWith`, `abiEncodeWith`, `elabStmt1With`'s arms outside
`ElabIntervals/`, `elabCallRetCore` and the other large arms, so no fact
about `hoist`, `elabStmtP` or `elabCallRet` follows yet.
-/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

open Solidity.Goals (elabKernelTotal)
open Semantics

/-- The whole threaded run of an elaboration. -/
abbrev run {α : Type} (x : ElabM α) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    Except String ((α × (ECtx × Nat)) × CallMemo) :=
  ((x.run sc).run st).run m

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

/-- **An allocation site**: the identifier's index is the counter before, the
counter after is one more, and neither locals nor memo move. -/
theorem freshCapture_ran {base : String} {sc : ElabScope} {st st' : ECtx × Nat}
    {m m' : CallMemo} {x : Var} (h : run (freshCapture base) sc st m = .ok ((x, st'), m')) :
    x = .fresh base st.2 ∧ st' = (st.1, st.2 + 1) ∧ m' = m := by
  cases h; exact ⟨rfl, rfl, rfl⟩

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

theorem keeps_pure {α : Type} (a : α) : Keeps (pure a : ElabM α) := by
  intro sc st m b st' m' h; cases h; exact ⟨rfl, Nat.le_refl _, rfl⟩

theorem keeps_bind {α β : Type} {x : ElabM α} {f : α → ElabM β} (hx : Keeps x)
    (hf : ∀ a, Keeps (f a)) : Keeps (x >>= f) := by
  intro sc st m b st' m' h
  obtain ⟨a, st1, m1, h1, h2⟩ := (bind_ran x f sc st m _).1 h
  obtain ⟨l1, c1, e1⟩ := hx _ _ _ _ _ _ h1
  obtain ⟨l2, c2, e2⟩ := hf a _ _ _ _ _ _ h2
  exact ⟨l2.trans l1, Nat.le_trans c1 c2, e2.trans e1⟩

theorem keeps_throw {α : Type} (e : String) : Keeps (throw e : ElabM α) := fun _ _ _ _ _ _ h => nomatch h

theorem keeps_lift {α : Type} (x : Except String α) : Keeps (ElabM.lift x) := by
  intro sc st m b st' m' h
  cases x <;> cases h; exact ⟨rfl, Nat.le_refl _, rfl⟩

theorem keeps_freshCapture (base : String) : Keeps (freshCapture base) := by
  intro sc st m b st' m' h
  obtain ⟨_, rfl, rfl⟩ := freshCapture_ran h; exact ⟨rfl, Nat.le_succ _, rfl⟩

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

-- One `Keeps` step over a `do` block; `tail`, `ih`, `h` are the induction's (unhygienic).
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
  | with_reducible exact renameStmts_keeps _ _ _ (Nat.le_refl _) | with_reducible exact lowerLoops_keeps _ _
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
counter does not decrease. -/
theorem calleeBody_keeps [FreshNames] (C : Contract) (d : FunDecl) (ρ : List (String × String))
    (ctor selfFrame : Bool) (Γf : ECtx) : Keeps (calleeBody C d ρ ctor selfFrame Γf) := by
  have known := wrapMods_keeps C
  unfold calleeBody
  keeps_auto

/-! ## The call bracket at the knot, the inlined body -/

theorem read_bind_run {α : Type} (k : ElabScope → ElabM α) (sc : ElabScope) (st : ECtx × Nat)
    (m : CallMemo) : run (read >>= k) sc st m = run (k sc) sc st m := rfl

section Knot

variable [FreshNames] (C : Contract)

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

/-- (a) at a memo hit, with no hypothesis on the core: the counter is not lowered. -/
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

end Knot

/-! ## Counter floors: runs that restore a saved state (H9591, H9594)

`Keeps` fails where the elaborator restores a saved state (the ternary probe, a
loop's condition, a branch's locals) or renumbers (`CallMemo.enter` at a memo
hit). `Above n` holds there: the counter never ends below a floor it started at
or above. `∀ n, Above n x` is "the counter is not lowered" (`above_iff_le`). -/

/-- From a counter at or above `n`, every successful run ends at or above `n`. -/
def Above {α : Type} (n : Nat) (x : ElabM α) : Prop :=
  ∀ sc st m b st' m', n ≤ st.2 → run x sc st m = .ok ((b, st'), m') → n ≤ st'.2

theorem above_pure {α : Type} (n : Nat) (a : α) : Above n (pure a : ElabM α) := by
  intro sc st m b st' m' hn h; cases h; exact hn
theorem above_throw {α : Type} (n : Nat) (e : String) : Above n (throw e : ElabM α) :=
  fun _ _ _ _ _ _ _ h => nomatch h
theorem above_bind {α β : Type} {n : Nat} {x : ElabM α} {f : α → ElabM β} (hx : Above n x)
    (hf : ∀ a, Above n (f a)) : Above n (x >>= f) := by
  intro sc st m b st' m' hn h
  obtain ⟨a, st1, m1, h1, h2⟩ := (bind_ran x f sc st m _).1 h
  exact hf a _ _ _ _ _ _ (hx _ _ _ _ _ _ hn h1) h2
theorem above_of_keeps {α : Type} {x : ElabM α} (h : Keeps x) (n : Nat) : Above n x :=
  fun _ _ _ _ _ _ hn hr => Nat.le_trans hn (h _ _ _ _ _ _ hr).2.1
theorem above_get {β : Type} {n : Nat} {f : ECtx × Nat → ElabM β}
    (hf : ∀ s, n ≤ s.2 → Above n (f s)) : Above n (get >>= f) := by
  intro sc st m b st' m' hn h
  exact hf st hn sc st m b st' m' hn h
theorem above_set {n : Nat} {s : ECtx × Nat} (hs : n ≤ s.2) : Above n (set s : ElabM PUnit) := by
  intro sc st m b st' m' hn h; cases h; exact hs
theorem above_modify {n : Nat} {g : ECtx × Nat → ECtx × Nat} (hg : ∀ s, n ≤ s.2 → n ≤ (g s).2) :
    Above n (modify g : ElabM PUnit) := by
  intro sc st m b st' m' hn h; cases h; exact hg _ hn
theorem above_getMemo {β : Type} {n : Nat} {f : CallMemo → ElabM β}
    (hf : ∀ s, Above n (f s)) : Above n (getThe CallMemo >>= f) := by
  intro sc st m b st' m' hn h
  exact hf m sc st m b st' m' hn h
theorem above_modifyMemo {n : Nat} (g : CallMemo → CallMemo) :
    Above n (modifyThe CallMemo g : ElabM PUnit) := by
  intro sc st m b st' m' hn h; cases h; exact hn

theorem above_read {β : Type} {n : Nat} {f : ElabScope → ElabM β}
    (hf : ∀ s, Above n (f s)) : Above n (read >>= f) := by
  intro sc st m b st' m' hn h
  exact hf sc sc st m b st' m' hn h
theorem above_forIn {α β : Type} {n : Nat} (l : List α) (init : β) (f : α → β → ElabM (ForInStep β))
    (hf : ∀ a b, Above n (f a b)) : Above n (forIn l init f) := by
  induction l generalizing init with
  | nil => exact above_pure _ _
  | cons a l ih =>
    rw [List.forIn_cons]
    refine above_bind (hf a init) fun r => ?_
    cases r with
    | done b => exact above_pure _ _
    | yield b => exact ih b

theorem above_liftM {α : Type} (n : Nat) (x : Except String α) : Above n (liftM x : ElabM α) := by
  intro sc st m b st' m' hn h
  cases x with
  | error e => cases h
  | ok a => cases h; exact hn
theorem above_ite {α : Type} {n : Nat} {c : Prop} [Decidable c] {t e : ElabM α}
    (ht : c → Above n t) (he : ¬c → Above n e) : Above n (if c then t else e) := by
  by_cases h : c
  · rw [if_pos h]; exact ht h
  · rw [if_neg h]; exact he h
theorem above_dite {α : Type} {n : Nat} {c : Prop} [Decidable c] {t : c → ElabM α}
    {e : ¬c → ElabM α} (ht : ∀ h, Above n (t h)) (he : ∀ h, Above n (e h)) :
    Above n (dite c t e) := by
  by_cases h : c
  · rw [dif_pos h]; exact ht h
  · rw [dif_neg h]; exact he h
theorem above_liftM_bind {α β : Type} {n : Nat} {x : Except String α} {f : α → ElabM β}
    (hf : ∀ a, x = .ok a → Above n (f a)) : Above n (liftM x >>= f) := by
  intro sc st m b st' m' hn h
  cases x with
  | error e => cases h
  | ok a => exact hf a rfl sc st m b st' m' hn h
theorem ctx_above [FreshNames] (n : Nat) : Above n ctx := by
  intro sc st m b st' m' hn h; cases h; exact hn
theorem nctx_above [FreshNames] (n : Nat) : Above n nctx := by
  intro sc st m b st' m' hn h; cases h; exact hn

-- One `Above` step over a `do` block; `k1`…`k29` name the callbacks' facts (unhygienic).
-- A `let` is taken out one at a time: a join point gets its floor proved once
-- (`kjp`), any other value is substituted; nothing is zeta-reduced wholesale,
-- which would copy each join point into every branch that jumps to it.
set_option linter.tactic.unusedName false
local syntax "above_one" : tactic
set_option hygiene false in
local macro_rules | `(tactic| above_one) => `(tactic| (first
  | (extract_lets +onlyGivenNames jp
     first
     | (first | have kjp5 := kjp4 | skip
        first | have kjp4 := kjp3 | skip
        first | have kjp3 := kjp2 | skip
        first | have kjp2 := kjp | skip
        have kjp : ∀ y, Above n (jp y) := by
          intro y; dsimp -zeta -zetaHave only [jp]; clear jp; repeat' above_one
        clear_value jp; revert jp; intro _ kjp)
     | (first | have kjp5 := kjp4 | skip
        first | have kjp4 := kjp3 | skip
        first | have kjp3 := kjp2 | skip
        first | have kjp2 := kjp | skip
        have kjp : ∀ w y, Above n (jp w y) := by
          intro w y; dsimp -zeta -zetaHave only [jp]; clear jp; repeat' above_one
        clear_value jp; revert jp; intro _ kjp)
     | (dsimp -zeta -zetaHave only [jp]; clear jp))
  | with_reducible exact above_pure _ _ | with_reducible exact above_throw _ _
  | with_reducible apply kjp | with_reducible apply kjp2 | with_reducible apply kjp3
  | with_reducible apply kjp4 | with_reducible apply kjp5
  | with_reducible refine above_get fun s hs => ?_
  | with_reducible refine above_getMemo fun mm => ?_
  | with_reducible refine above_read fun sc => ?_
  | with_reducible apply above_withReader
  | with_reducible refine above_bind ?_ fun _ => ?_
  | with_reducible refine above_forIn _ _ _ fun _ _ => ?_
  | with_reducible refine above_ite (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine above_dite (fun _ => ?_) (fun _ => ?_)
  | with_reducible intro _
  | with_reducible exact above_of_keeps (keeps_freshCapture _) _
  | with_reducible exact above_of_keeps (keeps_lift _) _
  | with_reducible exact above_modifyMemo _ | with_reducible exact above_liftM _ _
  | with_reducible exact ctx_above _ | with_reducible exact nctx_above _
  | with_reducible exact above_set (by first | assumption | (dsimp only at *; omega))
  | (with_reducible refine above_modify fun s hs => ?_; first | assumption | (dsimp only at *; omega) | (split; dsimp only at *; omega))
  | with_reducible apply k1 | with_reducible apply k2 | with_reducible apply k3
  | with_reducible apply k4 | with_reducible apply k5 | with_reducible apply k6
  | with_reducible apply k7 | with_reducible apply k8 | with_reducible apply k9
  | with_reducible apply k10 | with_reducible apply k11 | with_reducible apply k12
  | with_reducible apply k13 | with_reducible apply k14 | with_reducible apply k15
  | with_reducible apply k16 | with_reducible apply k17 | with_reducible apply k18
  | with_reducible apply k19 | with_reducible apply k20 | with_reducible apply k21
  | with_reducible apply k22 | with_reducible apply k23 | with_reducible apply k24
  | with_reducible apply k25 | with_reducible apply k26 | with_reducible apply k27
  | with_reducible apply k28 | with_reducible apply k29 | with_reducible apply k30
  | with_reducible apply k31 | with_reducible apply k32 | with_reducible apply k33
  | with_reducible apply k34 | with_reducible apply k35 | with_reducible apply k36
  | with_reducible apply k37
  | split | dsimp -zeta -zetaHave only))
local macro "above_auto" : tactic => `(tactic| repeat' above_one)


theorem above_iff_le {α : Type} (x : ElabM α) : (∀ n, Above n x) ↔
    ∀ sc st m b st' m', run x sc st m = .ok ((b, st'), m') → st.2 ≤ st'.2 :=
  ⟨fun h sc st m b st' m' hr => h st.2 sc st m b st' m' (Nat.le_refl _) hr,
    fun h _ sc st m b st' m' hn hr => Nat.le_trans hn (h sc st m b st' m' hr)⟩

/-- **The bracket keeps a floor its core keeps**: at a memo hit the core runs from
the recorded start, possibly below `n`, and `leave` returns to `max end n`. -/
theorem above_bracket {α : Type} {n : Nat} (shared : Bool) (f : String) (selfFrame : Bool)
    {x : ElabM α} (hx : Above n x) : Above n (bracket shared f selfFrame x) := by
  intro sc ⟨Γ, k⟩ m b ⟨Γ', k'⟩ m' hn h
  rcases (bracket_ran _ _ _ _ _ _ _ _ _ _ _ _).1 h with ⟨_, hr⟩ | ⟨_, _, hr⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact hx _ _ _ _ _ _ hn hr
  · exact hx _ _ _ _ _ _ hn hr
  · exact Nat.le_trans hn (Nat.le_max_right _ _)

section Floors

variable (C : Contract)

/-- The call arm keeps a floor its core keeps, at every record. -/
theorem elabCallRetWith_above [FreshNames] {n : Nat} (rc : ElabRec C) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (resW : Nat)
    (targets ctor resNew selfFrame : Bool)
    (hcore : Above n (elabCallRetCore C rc f args res resW targets ctor resNew selfFrame)) :
    Above n (elabCallRetWith C rc f args res resW targets ctor resNew selfFrame) := by
  intro sc st m b st' m' hn h
  rw [elabCallRetWith_run] at h
  exact above_bracket _ _ _ hcore sc st m b st' m' hn h

theorem declare_above [FreshNames] (n : Nat) (x : Name) (t : LocalTy) : Above n (declare C x t) := by
  unfold declare
  above_auto
theorem captureAs_above [FreshNames] (n : Nat) (b : String) (t : LocalTy) : Above n (captureAs C b t) := by
  have k1 := declare_above C n
  unfold captureAs
  above_auto
theorem above_withReader [FreshNames] {α : Type} {n : Nat} {x : ElabM α} (g : ElabScope → ElabScope)
    (hx : Above n x) : Above n (withReader g x) :=
  fun sc st m b st' m' hn h => hx (g sc) st m b st' m' hn h
theorem synthM_above [FreshNames] (n : Nat) (e) : Above n (synthM C e) := by
  unfold synthM; above_auto
theorem checkIn_above [FreshNames] (n : Nat) (Γ p e) : Above n (checkIn C Γ p e) := by
  unfold checkIn; above_auto
theorem declareShape_above [FreshNames] (n : Nat) (x ws) : Above n (declareShape x ws) := by
  unfold declareShape; above_auto
theorem captureRef_above [FreshNames] (n : Nat) (b : String) (t : LocalTy) (e : RawExpr) :
    Above n (captureRef C b t e) := by
  have k1 := captureAs_above C n
  unfold captureRef; above_auto
theorem stmtsP_above [FreshNames] (n : Nat) (p : RawStmt → ElabM (SProg C)) (k1 : ∀ s, Above n (p s))
    (ss : List RawStmt) : Above n (elabStmtsPWith C p ss) := by
  induction ss with
  | nil => exact above_pure _ _
  | cons s ss k2 => unfold elabStmtsPWith; above_auto
theorem branch_above [FreshNames] (n : Nat) (p : RawStmt → ElabM (SProg C)) (hp : ∀ s, Above n (p s))
    (ss : List RawStmt) : Above n (elabBranchWith C p ss) := by
  have k1 := stmtsP_above C n p hp
  unfold elabBranchWith
  above_auto
theorem loopExpr_above [FreshNames] (n : Nat) (h : RawExpr → ElabM (SProg C × RawExpr)) (k1 : ∀ e, Above n (h e))
    (Γ : NCtx) (p : PrimTy) (e : RawExpr) (w : String) : Above n (loopExprWith C h Γ p e w) := by
  have k2 := checkIn_above C n
  unfold loopExprWith
  above_auto
theorem narrowCheck_above [FreshNames] (n : Nat) (p : PrimTy) (k : Nat) (e : RawExpr) :
    Above n (narrowCheck C p k e) := by
  have k1 := checkIn_above C n
  unfold narrowCheck; above_auto
theorem signedPowerAfter_above [FreshNames] (n : Nat) (P : SProg C) (k : Nat) (vs : List RawExpr) :
    Above n (signedPowerAfter C P k vs) := by
  have k1 := checkIn_above C n; have k2 := captureAs_above C n; have k3 := narrowCheck_above C n
  unfold signedPowerAfter signedPowerTail; split <;> above_auto
theorem narrowCapture_above [FreshNames] (n : Nat) (e : RawExpr) : Above n (narrowCapture C e) := by
  have k1 := checkIn_above C n; have k2 := captureAs_above C n; have k3 := narrowCheck_above C n
  unfold narrowCapture; above_auto
theorem captureExpr_above [FreshNames] (n : Nat) (e : RawExpr) : Above n (captureExpr C e) := by
  have k1 := synthM_above C n; have k2 := captureAs_above C n; have k3 := captureRef_above C n
  have k4 := declareShape_above n
  unfold captureExpr; above_auto
theorem captureBefore_above [FreshNames] (n : Nat) (e : RawExpr) (l : List RawExpr) : Above n (captureBefore C e l) := by
  have k1 := captureExpr_above C n
  unfold captureBefore; above_auto
theorem abiMem_above [FreshNames] (n : Nat) (p : RawStmt → ElabM (SProg C)) (hp : ∀ s, Above n (p s)) (a : RawExpr) :
    Above n (abiMemBytesWith C p a) := by
  have k1 := stmtsP_above C n p hp
  unfold abiMemBytesWith
  above_auto

theorem afterCapture_above [FreshNames] (n : Nat) (Γ : NCtx) (x : Var) (t : LTy) : Above n (afterCapture Γ x t) := by
  unfold afterCapture; above_auto
theorem simpleOf_above [FreshNames] (n : Nat) (p : PrimTy) (e : RawExpr) : Above n (simpleOf C p e) := by
  have k1 := checkIn_above C n; have k2 := captureAs_above C n; have k3 := afterCapture_above n
  unfold simpleOf; above_auto
theorem enumCapture_above [FreshNames] (n k : Nat) (e : RawExpr) : Above n (enumCapture C k e) := by
  have k1 := checkIn_above C n; have k2 := captureAs_above C n
  unfold enumCapture; above_auto
theorem addressCapture_above [FreshNames] (n : Nat) (e : RawExpr) : Above n (addressCapture C e) := by
  have k1 := checkIn_above C n; have k2 := captureAs_above C n; have k3 := declareShape_above n
  unfold addressCapture; above_auto
theorem castCapture_above [FreshNames] (n : Nat) (f : String) (e : RawExpr) : Above n (castCapture C f e) := by
  have k1 := checkIn_above C n; have k2 := captureAs_above C n; have k3 := declareShape_above n
  unfold castCapture; above_auto
theorem canDiscardArg_above [FreshNames] (n : Nat) (e : RawExpr) : Above n (canDiscardArg C e) := by
  have k1 := synthM_above C n
  unfold canDiscardArg; above_auto
theorem forceArg_above [FreshNames] (n : Nat) (e : RawExpr) (x : Option PrimTy) : Above n (forceArg C e x) := by
  have k1 := synthM_above C n; have k2 := captureAs_above C n; have k3 := captureRef_above C n
  have k4 := declareShape_above n; have k5 := captureExpr_above C n; have k6 := checkIn_above C n
  unfold forceArg; above_auto
theorem hoistArgs_above [FreshNames] (n : Nat) (h : RawExpr → ElabM (SProg C × RawExpr)) (k1 : ∀ e, Above n (h e))
    (es : List RawExpr) : Above n (hoistArgsWith C h es) := by
  have k3 := captureExpr_above C n; have k4 := captureBefore_above C n
  induction es with
  | nil => exact above_pure _ _
  | cons a as k2 => unfold hoistArgsWith; above_auto
theorem abiDecode_above [FreshNames] (n : Nat) (p : RawStmt → ElabM (SProg C)) (hp : ∀ s, Above n (p s))
    (T : String) (d : ByteSrc) (h k : Nat) : Above n (abiDecodeBytesWith C p T d h k) := by
  have k1 := stmtsP_above C n p hp
  unfold abiDecodeBytesWith; above_auto
theorem scope_above [FreshNames] (n : Nat) (br : List RawStmt → ElabM (SProg C)) (k1 : ∀ ss, Above n (br ss))
    (Γ : NCtx) (ss : List RawStmt) : Above n (elabScopeWith C br Γ ss) := by
  unfold elabScopeWith; above_auto
theorem elabCall_above [FreshNames] (n : Nat) (rc : PanicProducerRec C)
    (k1 : ∀ f a r w t c rn sf, Above n (rc.elabCallRet f a r w t c rn sf)) (f : String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (rn : Bool) :
    Above n (elabCallWith C rc f args res w rn) := by
  unfold elabCallWith; above_auto
theorem storageCall_above [FreshNames] (n : Nat) (rc : PanicProducerRec C)
    (k1 : ∀ f a r w t c rn sf, Above n (rc.elabCallRet f a r w t c rn sf)) (f : String)
    (args : List RawExpr) (R : RefTy) (bind : (Γ : NCtx) → Var → Except String (SStmt C)) :
    Above n (elabStorageCallWith C rc f args R bind) := by
  have k2 := declare_above C n
  unfold elabStorageCallWith; above_auto
theorem hoistPair_above [FreshNames] (n : Nat) (h : RawExpr → ElabM (SProg C × RawExpr))
    (k1 : ∀ e, Above n (h e)) (a b : RawExpr) : Above n (hoistPairWith C h a b) := by
  have k2 := captureExpr_above C n; have k3 := captureBefore_above C n
  unfold hoistPairWith; above_auto
theorem hoistBinop_above [FreshNames] (n : Nat) (h : RawExpr → ElabM (SProg C × RawExpr))
    (hh : ∀ e, Above n (h e)) (op : BinOp) (a b : RawExpr) : Above n (hoistBinopWith C h op a b) := by
  have k1 := hoistPair_above C n h hh
  unfold hoistBinopWith; above_auto
theorem hoistTop_above [FreshNames] (n : Nat) (h : RawExpr → ElabM (SProg C × RawExpr))
    (k1 : ∀ e, Above n (h e)) (e : RawExpr) : Above n (hoistTopWith C h e) := by
  have k2 := hoistBinop_above C n h k1
  unfold hoistTopWith; above_auto
/-- **The inlined body keeps a floor the record's block keeps**, at every record. -/
theorem inlinedBody_above [FreshNames] (n : Nat) (rc : ElabRec C) (k1 : ∀ ss, Above n (rc.elabStmtsP ss))
    (f : String) (d : FunDecl) (ρ : List (String × String)) (shared ctor selfFrame : Bool)
    (scope : List (Name × FunDecl)) (k₀ : Nat) (Γ Γf : ECtx) :
    Above n (inlinedBody C rc f d ρ shared ctor selfFrame scope k₀ Γ Γf) := by
  have k2 := fun d ρ c sf Γf => above_of_keeps (calleeBody_keeps C d ρ c sf Γf) n
  unfold inlinedBody CallMemo.body? CallMemo.setBody
  simp only [pure_bind]
  above_auto
theorem elabSize_above [FreshNames] (n : Nat) (e : RawExpr) : Above n (elabSize C e) :=
  simpleOf_above C n .uint e
theorem elabNewTy_above [FreshNames] (n : Nat) (T : RawTy) : Above n (elabNewTy C T) := by
  unfold elabNewTy; above_auto
theorem elabOpTarget_above [FreshNames] (n : Nat) (l : RawExpr) : Above n (elabOpTarget C l) := by
  have k1 := captureAs_above C n; have k2 := afterCapture_above n; have k3 := synthM_above C n
  have k4 := checkIn_above C n; have k5 := simpleOf_above C n
  unfold elabOpTarget; above_auto
theorem elabIncTarget_above [FreshNames] (n : Nat) (l : RawExpr) : Above n (elabIncTarget C l) := by
  have k1 := captureAs_above C n; have k2 := afterCapture_above n; have k3 := elabOpTarget_above C n
  unfold elabIncTarget; above_auto
theorem eagerArgs_above [FreshNames] (n : Nat) (h : RawExpr → ElabM (SProg C × RawExpr))
    (k1 : ∀ e, Above n (h e)) (args : List RawExpr) (d : Bool) (x : List (Option PrimTy)) :
    Above n (eagerArgsWith C h args d x) := by
  have k2 := canDiscardArg_above C n; have k3 := forceArg_above C n
  unfold eagerArgsWith; above_auto
theorem sliceElementCopy_above [FreshNames] (n : Nat) (E : Ty) (ws : List (String × Nat)) (a b : RawExpr) :
    Above n (sliceElementCopy E ws a b) := by
  unfold sliceElementCopy; above_auto

theorem abiMarks_above [FreshNames] (n : Nat) (as : List RawExpr) : Above n (abiMarks C as) := by
  unfold abiMarks; above_auto
theorem hoistERC_above [FreshNames] (n : Nat) (h : RawExpr → ElabM (SProg C × RawExpr))
    (k1 : ∀ e, Above n (h e)) (as : List RawExpr) : Above n (hoistERC7201With C h as) := by
  unfold hoistERC7201With; above_auto
theorem hoistHash_above [FreshNames] (n : Nat) (h : RawExpr → ElabM (SProg C × RawExpr))
    (m : RawExpr → ElabM (SProg C × String)) (p : List RawStmt → ElabM (SProg C))
    (k1 : ∀ e, Above n (h e)) (k2 : ∀ e, Above n (m e)) (k3 : ∀ l, Above n (p l))
    (f : String) (as : List RawExpr) : Above n (hoistHashWith C h m p f as) := by
  unfold hoistHashWith; above_auto


/-- The floors of the record fields `hoistWith` calls. -/
structure HoistFloors [FreshNames] (n : Nat) (rc : ElabRec C) : Prop where
  hoist : ∀ e, Above n (rc.hoist e)
  hoistBinop : ∀ op a b, Above n (rc.hoistBinop op a b)
  hoistArgs : ∀ a, Above n (rc.hoistArgs a)
  abiMemBytes : ∀ a, Above n (rc.abiMemBytes a)
  abiDecodeBytes : ∀ a b c d, Above n (rc.abiDecodeBytes a b c d)
  abiEncode : ∀ a b c d e, Above n (rc.abiEncode a b c d e)
  hoistCallArgs : ∀ a b, Above n (rc.hoistCallArgs a b)
  elabCall : ∀ a b c d e, Above n (rc.elabCall a b c d e)
  elabMemCall : ∀ a b c d, Above n (rc.elabMemCall a b c d)
  elabStorageCall : ∀ a b c d, Above n (rc.elabStorageCall a b c d)
  elabStmtsP : ∀ a, Above n (rc.elabStmtsP a)

-- The floors an arm of `hoistWith` may call (`hr`, `rc`, `C`, `n` are the theorem's).
set_option hygiene false in
local macro "hoist_haves" : tactic => `(tactic| (
  have k1 := hr.hoist; have k2 := hr.hoistBinop; have k3 := hr.hoistArgs
  have k4 := hr.abiMemBytes; have k5 := hr.abiDecodeBytes; have k6 := hr.abiEncode
  have k7 := hr.hoistCallArgs; have k8 := hr.elabCall; have k9 := hr.elabMemCall
  have k10 := hr.elabStorageCall; have k11 := hr.elabStmtsP
  have k12 := captureExpr_above C n; have k13 := captureAs_above C n
  have k14 := captureRef_above C n; have k15 := synthM_above C n; have k16 := checkIn_above C n
  have k17 := narrowCapture_above C n; have k18 := castCapture_above C n
  have k19 := simpleOf_above C n; have k20 := forceArg_above C n; have k21 := declare_above C n
  have k22 := narrowCheck_above C n; have k23 := afterCapture_above n
  have k24 := elabSize_above C n; have k25 := elabNewTy_above C n
  have k26 := elabIncTarget_above C n; have k27 := eagerArgs_above C n rc.hoist hr.hoist
  have k28 := sliceElementCopy_above n; have k29 := declareShape_above n
  have k31 := abiMarks_above C n
  have k32 := hoistERC_above C n rc.hoist hr.hoist
  have k33 := hoistHash_above C n rc.hoist rc.abiMemBytes rc.elabStmtsP hr.hoist hr.abiMemBytes hr.elabStmtsP
  have k35 := enumCapture_above C n; have k36 := addressCapture_above C n))

-- An arm of `hoistWith`: the folded expression is known, the match reduces.
set_option hygiene false in
local macro "hoist_arm" : tactic => `(tactic| (
  hoist_haves
  unfold hoistWith
  refine above_liftM_bind fun s0 hs0 => ?_
  rw [he] at hs0; cases hs0
  dsimp only
  above_auto))

-- A literal-headed call arm: `dsimp` does not decide the string match, `split` does;
-- the other alternatives' equations are contradictory.
set_option hygiene false in
local macro "hoist_call_arm" : tactic => `(tactic| (
  hoist_haves
  unfold hoistWith
  refine above_liftM_bind fun s0 hs0 => ?_
  rw [he] at hs0; cases hs0
  split
  all_goals (first
    | (rename_i hq; simp at hq; done)
    | (exfalso; injection ‹RawExpr.call _ _ = RawExpr.call _ _› with h1 h2; subst h1 h2
       solve_by_elim)
    | above_auto)))

theorem hoistWith_field_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (a : RawExpr) (f : String) (he : e.foldConst = .ok (.field a f)) :
    Above n (hoistWith C rc e) := by
  hoist_arm
theorem hoistWith_index_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (a k : RawExpr) (he : e.foldConst = .ok (.index a k)) :
    Above n (hoistWith C rc e) := by
  hoist_arm
theorem hoistWith_binop_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (op : BinOp) (a b : RawExpr) (he : e.foldConst = .ok (.binop op a b)) :
    Above n (hoistWith C rc e) := by
  have k37 := signedPowerAfter_above C n
  hoist_arm
theorem hoistWith_unop_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (op : UnOp) (a : RawExpr) (he : e.foldConst = .ok (.unop op a)) :
    Above n (hoistWith C rc e) := by
  hoist_arm
theorem hoistWith_incDec_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (op : IncDec) (a : RawExpr) (he : e.foldConst = .ok (.incDec op a)) :
    Above n (hoistWith C rc e) := by
  hoist_arm
theorem hoistWith_named_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (f : String) (ns : List String) (as : List RawExpr) (he : e.foldConst = .ok (.named f ns as)) :
    Above n (hoistWith C rc e) := by
  hoist_arm
theorem hoistWith_modular_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (op : ModOp) (a b k : RawExpr) (he : e.foldConst = .ok (.modular op a b k)) :
    Above n (hoistWith C rc e) := by
  hoist_arm
theorem hoistWith_newArr_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (T : RawTy) (a : RawExpr) (he : e.foldConst = .ok (.newArr T a)) :
    Above n (hoistWith C rc e) := by
  hoist_arm
theorem hoistWith_tuple_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (ts : List RawExpr) (he : e.foldConst = .ok (.tuple ts)) :
    Above n (hoistWith C rc e) := by
  hoist_arm
theorem hoistWith_assign_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (l r : RawExpr) (he : e.foldConst = .ok (.assign l r)) :
    Above n (hoistWith C rc e) := by
  hoist_arm
theorem hoistWith_opAssign_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (op : BinOp) (l r : RawExpr) (he : e.foldConst = .ok (.opAssign op l r)) :
    Above n (hoistWith C rc e) := by
  hoist_arm
theorem hoistWith_sliceLength_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (v : RawExpr) (he : e.foldConst = .ok (.call "#sliceLength" [v])) :
    Above n (hoistWith C rc e) := by
  hoist_call_arm
theorem hoistWith_sliceAt_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (v k : RawExpr) (he : e.foldConst = .ok (.call "#sliceAt" [v, k])) :
    Above n (hoistWith C rc e) := by
  hoist_call_arm
theorem hoistWith_bytesIndex_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (b i : RawExpr) (k : Nat) (he : e.foldConst = .ok (.call "#bytesIndex" [b, i, .num k])) :
    Above n (hoistWith C rc e) := by
  hoist_call_arm
theorem hoistWith_sliceIndex_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (o l k p : RawExpr) (he : e.foldConst = .ok (.call "#sliceIndex" [o, l, k, p])) :
    Above n (hoistWith C rc e) := by
  hoist_call_arm
theorem hoistWith_sliceDecode_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (v : RawExpr) (r : List RawExpr) (he : e.foldConst = .ok (.call "#sliceDecode" (v :: r))) :
    Above n (hoistWith C rc e) := by
  hoist_call_arm
theorem hoistWith_sliceCopy_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (v : RawExpr) (he : e.foldConst = .ok (.call "#sliceCopy" [v])) :
    Above n (hoistWith C rc e) := by
  hoist_call_arm
theorem hoistWith_array_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (as : List RawExpr) (he : e.foldConst = .ok (.call "#array" as)) :
    Above n (hoistWith C rc e) := by
  hoist_call_arm
theorem hoistWith_ternary_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (c a b : RawExpr) (he : e.foldConst = .ok (.ternary c a b)) :
    Above n (hoistWith C rc e) := by
  hoist_arm
/-- **`hoistWith` keeps a floor its record's fields keep**, given its general call
arm (`.call f args`, not proved here): every other arm is proved above. -/
theorem hoistWith_above_of_call [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr)
    (hcall : ∀ f as, e.foldConst = .ok (.call f as) → Above n (hoistWith C rc e)) :
    Above n (hoistWith C rc e) := by
  cases he : e.foldConst with
  | error m =>
    unfold hoistWith
    refine above_liftM_bind fun s0 hs0 => ?_
    rw [he] at hs0; cases hs0
  | ok s0 =>
    cases s0 with
    | num k => hoist_arm
    | name x => hoist_arm
    | bool b => hoist_arm
    | env k => hoist_arm
    | field a f => exact hoistWith_field_above C n rc hr e a f he
    | index a k => exact hoistWith_index_above C n rc hr e a k he
    | binop op a b => exact hoistWith_binop_above C n rc hr e op a b he
    | unop op a => exact hoistWith_unop_above C n rc hr e op a he
    | ternary c a b => exact hoistWith_ternary_above C n rc hr e c a b he
    | incDec op a => exact hoistWith_incDec_above C n rc hr e op a he
    | newArr T a => exact hoistWith_newArr_above C n rc hr e T a he
    | call f as => exact hcall f as he
    | modular op a b k => exact hoistWith_modular_above C n rc hr e op a b k he
    | named f ns as => exact hoistWith_named_above C n rc hr e f ns as he
    | tuple ts => exact hoistWith_tuple_above C n rc hr e ts he
    | assign l r => exact hoistWith_assign_above C n rc hr e l r he
    | opAssign op l r => exact hoistWith_opAssign_above C n rc hr e op l r he

/-- The floors of a producer record's fields. -/
structure ProdFloors [FreshNames] (n : Nat) (pr : PanicProducerRec C) : Prop where
  extDispatch : ∀ a b c d e f g h, Above n (pr.extDispatch a b c d e f g h)
  elabStmtsP : ∀ a, Above n (pr.elabStmtsP a)
  elabScope : ∀ a b, Above n (pr.elabScope a b)
  elabCallRet : ∀ a b c d e f g h, Above n (pr.elabCallRet a b c d e f g h)

-- The floors a producer arm may call (`hp`, `C`, `n` are the theorem's).
set_option hygiene false in
local macro "prod_haves" : tactic => `(tactic| (
  have k1 := hp.extDispatch; have k2 := hp.elabStmtsP; have k3 := hp.elabScope
  have k4 := hp.elabCallRet
  have k12 := captureExpr_above C n; have k13 := captureAs_above C n
  have k14 := captureRef_above C n; have k15 := synthM_above C n; have k16 := checkIn_above C n
  have k17 := narrowCapture_above C n; have k18 := castCapture_above C n
  have k19 := simpleOf_above C n; have k20 := forceArg_above C n; have k21 := declare_above C n
  have k22 := narrowCheck_above C n; have k23 := afterCapture_above n
  have k29 := declareShape_above n))

theorem extCallStmt_above [FreshNames] (n : Nat) (r : RawExpr) (g : String) (as : List RawExpr)
    (rs : List String) (res : Option (Var × PrimTy)) : Above n (extCallStmt r g as rs res) := by
  unfold extCallStmt; above_auto
theorem elabCtor_above [FreshNames] (n : Nat) (pr : PanicProducerRec C) (hp : ProdFloors C n pr)
    (args : List RawExpr) : Above n (elabCtorWith C pr args) := by
  prod_haves; unfold elabCtorWith; above_auto
theorem extDispatch_above [FreshNames] (n : Nat) (br : List RawStmt → ElabM (SProg C))
    (k1 : ∀ ss, Above n (br ss)) (h ty : String) (ps rs : List String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (rn : Bool) :
    Above n (extDispatchWith C br h ty ps rs args res w rn) := by
  have k13 := captureAs_above C n; have k16 := checkIn_above C n; have k21 := declare_above C n
  have k2 := extCallStmt_above n
  unfold extDispatchWith; above_auto

theorem hoistWith_general_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (f : String) (as : List RawExpr) (he : e.foldConst = .ok (.call f as))
    (h1 : ∀ b i k, RawExpr.call f as ≠ .call "#bytesIndex" [b, i, .num k])
    (h2 : ∀ o l k p, RawExpr.call f as ≠ .call "#sliceIndex" [o, l, k, p])
    (h3 : ∀ v k, RawExpr.call f as ≠ .call "#sliceAt" [v, k])
    (h4 : ∀ v, RawExpr.call f as ≠ .call "#sliceLength" [v])
    (h5 : ∀ v r, RawExpr.call f as ≠ .call "#sliceDecode" (v :: r))
    (h6 : ∀ v, RawExpr.call f as ≠ .call "#sliceCopy" [v])
    (h7 : ∀ l, RawExpr.call f as ≠ .call "#array" l)
    (k34 : ∀ g l, Above n (abiDecodeWith C rc.hoist rc.abiMemBytes rc.elabStmtsP rc.abiDecodeBytes g l))
    (k30 : ∀ a b c, Above n (rc.fnMemoryDispatch a b c)) :
    Above n (hoistWith C rc e) := by
  hoist_haves
  unfold hoistWith
  refine above_liftM_bind fun s0 hs0 => ?_
  rw [he] at hs0; cases hs0
  split
  all_goals (first
    | (rename_i hq; simp at hq; done)
    | (rename_i hq; first
        | exact absurd hq (h1 _ _ _) | exact absurd hq (h2 _ _ _ _) | exact absurd hq (h3 _ _)
        | exact absurd hq (h4 _) | exact absurd hq (h5 _ _) | exact absurd hq (h6 _)
        | exact absurd hq (h7 _))
    | above_auto)

-- The general arm at a call that is none of the seven literal heads.
set_option hygiene false in
local macro "call_gen" : tactic => `(tactic|
  exact hoistWith_general_above C n rc hr e _ _ he (by simp [*]) (by simp [*]) (by simp [*])
    (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*]) hd hm)

/-- **Every call arm of `hoistWith`**: the seven literal heads by their arms, any
other call by the general arm. -/
theorem hoistWith_call_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (e : RawExpr) (f : String) (as : List RawExpr) (he : e.foldConst = .ok (.call f as))
    (hd : ∀ g l, Above n (abiDecodeWith C rc.hoist rc.abiMemBytes rc.elabStmtsP rc.abiDecodeBytes g l))
    (hm : ∀ a b c, Above n (rc.fnMemoryDispatch a b c)) :
    Above n (hoistWith C rc e) := by
  by_cases q1 : f = "#bytesIndex"
  · subst q1
    rcases as with _ | ⟨b, _ | ⟨i, _ | ⟨k, _ | ⟨_, _⟩⟩⟩⟩ <;> try cases k
    all_goals first | exact hoistWith_bytesIndex_above C n rc hr e _ _ _ he | call_gen
  by_cases q2 : f = "#sliceIndex"
  · subst q2
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩
    all_goals first | exact hoistWith_sliceIndex_above C n rc hr e _ _ _ _ he | call_gen
  by_cases q3 : f = "#sliceAt"
  · subst q3
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    all_goals first | exact hoistWith_sliceAt_above C n rc hr e _ _ he | call_gen
  by_cases q4 : f = "#sliceLength"
  · subst q4
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
    all_goals first | exact hoistWith_sliceLength_above C n rc hr e _ he | call_gen
  by_cases q5 : f = "#sliceDecode"
  · subst q5
    rcases as with _ | ⟨a, r⟩
    all_goals first | exact hoistWith_sliceDecode_above C n rc hr e _ _ he | call_gen
  by_cases q6 : f = "#sliceCopy"
  · subst q6
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
    all_goals first | exact hoistWith_sliceCopy_above C n rc hr e _ he | call_gen
  by_cases q7 : f = "#array"
  · subst q7; exact hoistWith_array_above C n rc hr e _ he
  call_gen

/-- **`hoistWith` keeps a floor its record's fields keep**, given the floor of
`abiDecodeWith` at those fields (its `abiReadGen` recursion is not proved here). -/
theorem hoistWith_above [FreshNames] (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (hd : ∀ g l, Above n (abiDecodeWith C rc.hoist rc.abiMemBytes rc.elabStmtsP rc.abiDecodeBytes g l))
    (hm : ∀ a b c, Above n (rc.fnMemoryDispatch a b c))
    (e : RawExpr) : Above n (hoistWith C rc e) :=
  hoistWith_above_of_call C n rc hr e fun f as he => hoistWith_call_above C n rc hr e f as he hd hm

end Floors

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
