import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Receipts
import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Origins

/-! Recursive receipts for the actually visited successful list spine. Each head
is an actual production call; nested calls inside that head are not expanded. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- The expression of an actual ordered bare guard, including the empty case. -/
def spineGuard (xs : List String) : RawExpr :=
  match (xs.map fun x => RawExpr.unop .not (.name x)).reverse with
  | g :: rest => RawExpr.andAll rest.reverse g
  | [] => .bool true

/-- One visited production head, with its exact world and derived floor. -/
structure SpineHead [FreshNames] (rs : Option (List String)) (sc : ElabScope)
    (names : List String) (start : Nat) (s head : RawStmt) (ah : List Abrupt)
    (fl mid : LoopFlags) (before st : ECtx × Nat) (memo m : CallMemo) : Prop where
  run : ((((lowerStmt rs s).run fl).run sc).run before).run memo =
    .ok ((((head, ah), mid), st), m)
  locals : st.1 = before.1
  cache : m = memo
  grows : before.2 ≤ st.2
  entryFloor : ValuesV2.nextIndex names start ≤ before.2
  exitFloor : ValuesV2.nextIndex names start ≤ st.2

/-- The actual finishing guard, with order, complete world and reserved origins. -/
structure SpineGuard [FreshNames] (ks : List Abrupt) (fl : LoopFlags) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (names : List String) (start : Nat)
    (xs : List String) (final : LoopFlags) (n : Nat) : Prop where
  order : orderedNames ks fl st.2 = (xs, final, n)
  run : ((((notAny ks).run fl).run sc).run st).run memo =
    .ok (((spineGuard xs, final), (st.1, n)), memo)
  entryFloor : ValuesV2.nextIndex names start ≤ st.2
  exitFloor : ValuesV2.nextIndex names start ≤ n
  grows : st.2 ≤ n
  origins : ∀ x ∈ xs, ReservedOrigin fl st.2 names x
  slots : ∀ k x, selected k final = some x → ReservedOrigin fl st.2 names x

/-- This records exactly the production list branches. A jump has no tail
receipt; every other visited tail is recursively recorded, including an empty one. -/
inductive ListSpine [FreshNames] (rs : Option (List String)) (sc : ElabScope)
    (names : List String) (start : Nat) :
    List RawStmt → LoopFlags → ECtx × Nat → CallMemo →
      List RawStmt → List Abrupt → LoopFlags → ECtx × Nat → CallMemo → Prop where
  | nil (floor : ValuesV2.nextIndex names start ≤ st.2) :
      ListSpine rs sc names start [] fl st memo [] [] fl st memo
  | quiet (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (quiet : ah.isEmpty = true)
      (tailR : ListSpine rs sc names start ss mid st m tail other final after cache) :
      ListSpine rs sc names start (s :: ss) fl before memo (head :: tail) other final after cache
  | jump (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (abrupt : ah.isEmpty = false) (jump : s.isJump = true) :
      ListSpine rs sc names start (s :: ss) fl before memo [head] ah mid st m
  | emptyTail (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (abrupt : ah.isEmpty = false) (notJump : s.isJump = false)
      (tailR : ListSpine rs sc names start ss mid st m [] other final after cache) :
      ListSpine rs sc names start (s :: ss) fl before memo [head] ah final after cache
  | guardedTail (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (abrupt : ah.isEmpty = false) (notJump : s.isJump = false)
      (tailR : ListSpine rs sc names start ss mid st m tail other next st2 m2)
      (nonempty : tail.isEmpty = false)
      (guardR : SpineGuard ah next sc st2 m2 names start xs final n) :
      ListSpine rs sc names start (s :: ss) fl before memo
        [head, .ite (spineGuard xs) tail []] (Abrupt.union ah other) final (st2.1, n) m2

private theorem spine_head [FreshNames] (rs : Option (List String)) (sc : ElabScope)
    (names : List String) (start : Nat) (s head : RawStmt) (ah : List Abrupt)
    (fl mid : LoopFlags) (before st : ECtx × Nat) (memo m : CallMemo)
    (floor : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerStmt rs s).run fl).run sc).run before).run memo =
      .ok ((((head, ah), mid), st), m)) :
    SpineHead rs sc names start s head ah fl mid before st memo m := by
  obtain ⟨ctx, grow, cache⟩ := LoopCounter.lowerStmt_preserves_flags rs s head ah fl mid sc before st memo m run
  exact ⟨run, ctx, cache, grow, floor, Nat.le_trans floor grow⟩

private theorem spine_guard [FreshNames] (ks : List Abrupt) (fl : LoopFlags)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (names : List String) (start : Nat)
    (floor : ValuesV2.nextIndex names start ≤ st.2) :
    let (xs, final, n) := orderedNames ks fl st.2
    SpineGuard ks fl sc st memo names start xs final n := by
  rcases order : orderedNames ks fl st.2 with ⟨xs, final, n⟩
  have run := notAny_ordered_bare ks fl sc st.1 st.2 memo
  have safe := orderedNames_reserved ks fl names start st.2 floor
  have grow := orderedNames_counter ks fl st.2
  simp only [order] at run safe grow ⊢
  refine ⟨order, ?_, floor, safe.1, grow, safe.2.1, safe.2.2⟩
  rcases st with ⟨locals, counter⟩
  exact run

/-- Parent success constructs every actually visited head/tail receipt. The
conditional floor is propagated, never assumed at an intermediate call. -/
theorem list_spine_of_run [FreshNames] (rs : Option (List String))
    (input output : List RawStmt) (ab : List Abrupt) (fl final : LoopFlags)
    (sc : ElabScope) (before after : ECtx × Nat) (memo cache : CallMemo)
    (names : List String) (start : Nat)
    (floor : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerList rs input).run fl).run sc).run before).run memo =
      .ok ((((output, ab), final), after), cache)) :
    ListSpine rs sc names start input fl before memo output ab final after cache := by
  induction input generalizing output ab fl final before after memo cache with
  | nil =>
    rw [LowerKernel.fixed.1] at run
    change Except.ok (((([], []), fl), before), memo) = _ at run
    cases run
    exact .nil floor
  | cons s ss ih =>
    rw [LowerKernel.fixed.1] at run
    simp only [LowerKernel.listStep] at run
    obtain ⟨⟨head, ah⟩, mid, st, m, headRun, rest⟩ :=
      (run_bind_success_iff _ _ fl final sc before after memo cache (output, ab)).mp run
    have headR := spine_head rs sc names start s head ah fl mid before st memo m floor headRun
    cases quiet : ah.isEmpty with
    | true =>
      simp only [quiet, ↓reduceIte] at rest
      obtain ⟨⟨tail, other⟩, next, st2, m2, tailRun, finish⟩ :=
        (run_bind_success_iff _ _ mid final sc st after m cache (output, ab)).mp rest
      have tailR := ih tail other mid next st st2 m m2 headR.exitFloor tailRun
      change Except.ok ((((head :: tail, other), next), st2), m2) = _ at finish
      cases finish
      exact .quiet headR quiet tailR
    | false =>
      simp only [quiet, Bool.false_eq_true, ↓reduceIte] at rest
      cases jump : s.isJump with
      | true =>
        simp only [jump, ↓reduceIte] at rest
        change Except.ok (((([head], ah), mid), st), m) = _ at rest
        cases rest
        exact .jump headR quiet jump
      | false =>
        simp only [jump, Bool.false_eq_true, ↓reduceIte] at rest
        obtain ⟨⟨tail, other⟩, next, st2, m2, tailRun, finish⟩ :=
          (run_bind_success_iff _ _ mid final sc st after m cache (output, ab)).mp rest
        have tailR := ih tail other mid next st st2 m m2 headR.exitFloor tailRun
        obtain ⟨ctx2, grow2, cache2⟩ := LoopCounter.lowerList_preserves_flags
          rs ss tail other mid next sc st st2 m m2 tailRun
        cases empty : tail.isEmpty with
        | true =>
          have nilTail := List.isEmpty_iff.mp empty
          subst tail
          simp only [List.isEmpty_nil, ↓reduceIte] at finish
          change Except.ok (((([head], ah), next), st2), m2) = _ at finish
          cases finish
          exact .emptyTail headR quiet jump tailR
        | false =>
          simp only [empty, Bool.false_eq_true, ↓reduceIte] at finish
          have guardR := spine_guard ah next sc st2 m2 names start (Nat.le_trans headR.exitFloor grow2)
          rcases order : orderedNames ah next st2.2 with ⟨xs, guardFlags, n⟩
          simp only [order] at guardR
          rw [run_bind_ok _ _ next guardFlags sc st2 (st2.1, n) m2 m2 _ guardR.run] at finish
          change Except.ok (((([head, RawStmt.ite (spineGuard xs) tail []], Abrupt.union ah other),
            guardFlags), (st2.1, n)), m2) = _ at finish
          cases finish
          exact .guardedTail headR quiet jump tailR empty guardR


/-- A spine receipt replays the exact actual production result. No trace node
can invent a child world, skip a called tail or silently omit a reached guard. -/
theorem ListSpine.run [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    (receipt : ListSpine rs sc names start input fl before memo output ab final after cache) :
    ((((lowerList rs input).run fl).run sc).run before).run memo =
      .ok ((((output, ab), final), after), cache) := by
  induction receipt with
  | nil => rw [LowerKernel.fixed.1]; rfl
  | quiet headR quiet tailR ih =>
    rw [LowerKernel.fixed.1]
    simp only [LowerKernel.listStep]
    rw [run_bind_ok _ _ _ _ _ _ _ _ _ _ headR.run]
    simp only [quiet, ↓reduceIte]
    rw [run_bind_ok _ _ _ _ _ _ _ _ _ _ ih]
    rfl
  | jump headR abrupt jump =>
    rw [LowerKernel.fixed.1]
    simp only [LowerKernel.listStep]
    rw [run_bind_ok _ _ _ _ _ _ _ _ _ _ headR.run]
    simp only [abrupt, jump, Bool.false_eq_true, ↓reduceIte]
    rfl
  | emptyTail headR abrupt notJump tailR ih =>
    rw [LowerKernel.fixed.1]
    simp only [LowerKernel.listStep]
    rw [run_bind_ok _ _ _ _ _ _ _ _ _ _ headR.run]
    simp only [abrupt, notJump, Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_ok _ _ _ _ _ _ _ _ _ _ ih]
    rfl
  | guardedTail headR abrupt notJump tailR nonempty guardR ih =>
    rw [LowerKernel.fixed.1]
    simp only [LowerKernel.listStep]
    rw [run_bind_ok _ _ _ _ _ _ _ _ _ _ headR.run]
    simp only [abrupt, notJump, Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_ok _ _ _ _ _ _ _ _ _ _ ih]
    simp only [nonempty, Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_ok _ _ _ _ _ _ _ _ _ _ guardR.run]
    rfl

/-- At original computed reservation setup there is no floor premise and no
restriction on accepted inputs, held spellings or incoming/outgoing flags. -/
theorem reserved_list_spine [FreshNames] (rs : Option (List String))
    (input output : List RawStmt) (ab : List Abrupt) (fl final : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo cache : CallMemo) (after : ECtx × Nat)
    (extra : List String) (start : Nat)
    (run : ((((lowerList rs input).run fl).run sc).run
      (locals, ValuesV2.nextIndex (LoopFlags.protectedNames extra sc locals) start)).run memo =
        .ok ((((output, ab), final), after), cache)) :
    ListSpine rs sc (LoopFlags.protectedNames extra sc locals) start input fl
      (locals, ValuesV2.nextIndex (LoopFlags.protectedNames extra sc locals) start) memo
      output ab final after cache :=
  list_spine_of_run rs input output ab fl final sc _ after memo cache _ start (Nat.le_refl _) run


/-- A reached ordered guard in a successful spine, at its root or in a visited
recursive tail. There is no route through a suppressed tail or inside an atomic head. -/
inductive GuardVisit [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} :
    {input output : List RawStmt} → {ab : List Abrupt} → {fl final : LoopFlags} →
    {before after : ECtx × Nat} → {memo cache : CallMemo} →
    ListSpine rs sc names start input fl before memo output ab final after cache → List String → Prop where
  | quiet (seen : GuardVisit tailR xs) : GuardVisit (.quiet headR quiet tailR) xs
  | emptyTail (seen : GuardVisit tailR xs) : GuardVisit (.emptyTail headR abrupt notJump tailR) xs
  | guardedTail (seen : GuardVisit tailR ys) :
      GuardVisit (.guardedTail headR abrupt notJump tailR nonempty guardR) ys
  | here (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (tailR : ListSpine rs sc names start ss mid st m tail other next st2 m2)
      (guardR : SpineGuard ah next sc st2 m2 names start xs final n) :
      GuardVisit (.guardedTail headR abrupt notJump tailR nonempty guardR) xs

private theorem origin_lift [FreshNames] {initial mid : LoopFlags} {lower counter : Nat}
    {names : List String} {x : String}
    (held : ∀ k y, selected k mid = some y → ReservedOrigin initial lower names y)
    (bound : lower ≤ counter) (origin : ReservedOrigin mid counter names x) :
    ReservedOrigin initial lower names x := by
  rcases origin with ⟨k, kept⟩ | ⟨k, n, grow, spelling, parse, absent, aliases⟩
  · exact held k x kept
  · exact Or.inr ⟨k, n, Nat.le_trans bound grow, spelling, parse, absent, aliases⟩

private theorem guard_visit_invariant [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo} {xs : List String}
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    (seen : GuardVisit receipt xs) (initial : LoopFlags) (lower : Nat)
    (held : ∀ k x, selected k fl = some x → ReservedOrigin initial lower names x)
    (bound : lower ≤ before.2) : ∀ x ∈ xs, ReservedOrigin initial lower names x := by
  have advance {s head ah f mid pre st m m'}
      (headR : SpineHead rs sc names start s head ah f mid pre st m m')
      (held : ∀ k x, selected k f = some x → ReservedOrigin initial lower names x)
      (bound : lower ≤ pre.2) :
      (∀ k x, selected k mid = some x → ReservedOrigin initial lower names x) ∧ lower ≤ st.2 := by
    have origins := Origins.lowerStmt_slot_origins_v2 rs s head ah f mid sc pre st m m'
      names start headR.entryFloor headR.run
    exact ⟨fun k x selected => origin_lift held bound (origins k x selected), Nat.le_trans bound headR.grows⟩
  revert held bound
  induction seen with
  | quiet seen ih =>
    intro held bound
    obtain ⟨nextHeld, nextBound⟩ := advance (by assumption) held bound
    exact ih nextHeld nextBound
  | emptyTail seen ih =>
    intro held bound
    obtain ⟨nextHeld, nextBound⟩ := advance (by assumption) held bound
    exact ih nextHeld nextBound
  | guardedTail seen ih =>
    intro held bound
    obtain ⟨nextHeld, nextBound⟩ := advance (by assumption) held bound
    exact ih nextHeld nextBound
  | here headR tailR guardR =>
    intro held bound
    obtain ⟨nextHeld, nextBound⟩ := advance headR held bound
    rename_i src hd kinds f0 f1 w0 w1 c0 c1 ss tail other f2 w2 c2 guards gf gn abrupt notJump nonempty
    have origins := Origins.guard_after_list_slot_origins_v2 rs _ _ _ kinds _ _ sc _ _ _ _
      names start headR.exitFloor tailR.run
    simp only [guardR.order] at origins
    exact fun x member => origin_lift nextHeld nextBound (origins.1 x member)

/-- Every reached guard's names are attributed to the original spine caller,
including names allocated by earlier heads or anywhere inside a visited tail. -/
theorem GuardVisit.root_origins [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo} {xs : List String}
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    (seen : GuardVisit receipt xs) : ∀ x ∈ xs, ReservedOrigin fl before.2 names x :=
  guard_visit_invariant seen fl before.2 (fun k _ kept => Or.inl ⟨k, kept⟩) (Nat.le_refl _)

/-- Original computed setup constructs the trace and attributes every reached
ordered guard to that caller, without a trace or intermediate-floor premise. -/
theorem reserved_spine_guard_origins [FreshNames] (rs : Option (List String))
    (input output : List RawStmt) (ab : List Abrupt) (fl final : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo cache : CallMemo) (after : ECtx × Nat)
    (extra : List String) (start : Nat)
    (run : ((((lowerList rs input).run fl).run sc).run
      (locals, ValuesV2.nextIndex (LoopFlags.protectedNames extra sc locals) start)).run memo =
        .ok ((((output, ab), final), after), cache)) :
    let names := LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    ∃ receipt : ListSpine rs sc names start input fl (locals, n) memo output ab final after cache,
      ∀ xs, GuardVisit receipt xs → ∀ x ∈ xs, ReservedOrigin fl n names x := by
  exact ⟨reserved_list_spine rs input output ab fl final sc locals memo cache after extra start run,
    fun _ seen => seen.root_origins⟩

/-- The actually visited list path to its first atomic statement refusal.
There is no final error world and no suppressed-tail or finishing-guard visit. -/
inductive ListRefusal [FreshNames] (rs : Option (List String)) (sc : ElabScope)
    (names : List String) (start : Nat) :
    List RawStmt → LoopFlags → ECtx × Nat → CallMemo → String → Prop where
  | head (floor : ValuesV2.nextIndex names start ≤ before.2)
      (run : ((((lowerStmt rs s).run fl).run sc).run before).run memo = .error why) :
      ListRefusal rs sc names start (s :: ss) fl before memo why
  | tail (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (called : ah.isEmpty = true ∨ s.isJump = false)
      (tailR : ListRefusal rs sc names start ss mid st m why) :
      ListRefusal rs sc names start (s :: ss) fl before memo why

/-- Actual parent refusal derives every successful prefix world and floor. -/
theorem list_refusal_of_run [FreshNames] (rs : Option (List String))
    (input : List RawStmt) (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat)
    (memo : CallMemo) (why : String) (names : List String) (start : Nat)
    (floor : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerList rs input).run fl).run sc).run before).run memo = .error why) :
    ListRefusal rs sc names start input fl before memo why := by
  induction input generalizing fl before memo with
  | nil => exact False.elim (list_nil_ne_error rs fl sc before memo why run)
  | cons s ss ih =>
    rcases list_error_prefix_reserved rs s ss fl sc before memo why names start floor run with
      bad | ⟨head, ah, mid, st, m, child, ctx, cache, grow, exitFloor, called, tailBad⟩
    · exact .head floor bad
    · exact .tail ⟨child, ctx, cache, grow, floor, exitFloor⟩ called
        (ih mid st m exitFloor tailBad)

/-- Replay the exact error text, with no error-state claim or extra premise. -/
theorem ListRefusal.run [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input : List RawStmt} {fl : LoopFlags}
    {before : ECtx × Nat} {memo : CallMemo} {why : String}
    (receipt : ListRefusal rs sc names start input fl before memo why) :
    ((((lowerList rs input).run fl).run sc).run before).run memo = .error why := by
  induction receipt with
  | head floor bad => exact (list_error_iff _ _ _ _ _ _ _ _).mpr (Or.inl bad)
  | tail headR called tailR ih =>
    exact (list_error_iff _ _ _ _ _ _ _ _).mpr
      (Or.inr ⟨_, _, _, _, _, headR.run, called, ih⟩)

/-- Original computed reservation removes the conditional floor premise. -/
theorem reserved_list_refusal [FreshNames] (rs : Option (List String))
    (input : List RawStmt) (fl : LoopFlags) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) (why : String) (extra : List String) (start : Nat)
    (run : ((((lowerList rs input).run fl).run sc).run
      (locals, ValuesV2.nextIndex (LoopFlags.protectedNames extra sc locals) start)).run memo =
        .error why) :
    ListRefusal rs sc (LoopFlags.protectedNames extra sc locals) start input fl
      (locals, ValuesV2.nextIndex (LoopFlags.protectedNames extra sc locals) start) memo why :=
  list_refusal_of_run rs input fl sc _ memo why _ start (Nat.le_refl _) run


/-- A head actually visited along the list spine. Jumping heads have no
recursive tail route; heads internal to a wrapper remain atomic. -/
inductive HeadVisit [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} :
    {input output : List RawStmt} → {ab : List Abrupt} → {fl final : LoopFlags} →
    {before after : ECtx × Nat} → {memo cache : CallMemo} →
    ListSpine rs sc names start input fl before memo output ab final after cache →
    {s head : RawStmt} → {ah : List Abrupt} → {incoming outgoing : LoopFlags} →
    {pre post : ECtx × Nat} → {m m' : CallMemo} →
    SpineHead rs sc names start s head ah incoming outgoing pre post m m' → Prop where
  | hereQuiet (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (tailR : ListSpine rs sc names start ss mid st m tail other final after cache) :
      HeadVisit (.quiet headR quiet tailR) headR
  | hereJump (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (ss : List RawStmt) : HeadVisit (ListSpine.jump (ss := ss) headR abrupt jump) headR
  | hereEmpty (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (tailR : ListSpine rs sc names start ss mid st m [] other final after cache) :
      HeadVisit (.emptyTail headR abrupt notJump tailR) headR
  | hereGuarded (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (tailR : ListSpine rs sc names start ss mid st m tail other next st2 m2)
      (guardR : SpineGuard ah next sc st2 m2 names start xs final n) :
      HeadVisit (.guardedTail headR abrupt notJump tailR nonempty guardR) headR
  | quiet (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (seen : HeadVisit tailR visit) : HeadVisit (.quiet headR quiet tailR) visit
  | emptyTail (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (seen : HeadVisit tailR visit) : HeadVisit (.emptyTail headR abrupt notJump tailR) visit
  | guardedTail (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (seen : HeadVisit tailR visit) :
      HeadVisit (.guardedTail headR abrupt notJump tailR nonempty guardR) visit

private theorem head_visit_invariant [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {s head : RawStmt} {ah : List Abrupt} {incoming outgoing : LoopFlags}
    {pre post : ECtx × Nat} {m m' : CallMemo}
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    {visit : SpineHead rs sc names start s head ah incoming outgoing pre post m m'}
    (seen : HeadVisit receipt visit) (initial : LoopFlags) (lower : Nat)
    (held : ∀ k x, selected k fl = some x → ReservedOrigin initial lower names x)
    (bound : lower ≤ before.2) :
    lower ≤ pre.2 ∧ ∀ k x, selected k incoming = some x → ReservedOrigin initial lower names x := by
  have advance {s head ah f mid before st m m'}
      (headR : SpineHead rs sc names start s head ah f mid before st m m')
      (held : ∀ k x, selected k f = some x → ReservedOrigin initial lower names x)
      (bound : lower ≤ before.2) :
      (∀ k x, selected k mid = some x → ReservedOrigin initial lower names x) ∧ lower ≤ st.2 := by
    have origins := Origins.lowerStmt_slot_origins_v2 rs s head ah f mid sc before st m m'
      names start headR.entryFloor headR.run
    exact ⟨fun k x selected => origin_lift held bound (origins k x selected), Nat.le_trans bound headR.grows⟩
  revert held bound
  induction seen with
  | hereQuiet headR tailR => intro held bound; exact ⟨bound, held⟩
  | hereJump headR ss => intro held bound; exact ⟨bound, held⟩
  | hereEmpty headR tailR => intro held bound; exact ⟨bound, held⟩
  | hereGuarded headR tailR guardR => intro held bound; exact ⟨bound, held⟩
  | quiet headR seen ih =>
    intro held bound
    obtain ⟨nextHeld, nextBound⟩ := advance headR held bound
    exact ih nextHeld nextBound
  | emptyTail headR seen ih =>
    intro held bound
    obtain ⟨nextHeld, nextBound⟩ := advance headR held bound
    exact ih nextHeld nextBound
  | guardedTail headR seen ih =>
    intro held bound
    obtain ⟨nextHeld, nextBound⟩ := advance headR held bound
    exact ih nextHeld nextBound

/-- The selected head's incoming slots and counter are attributed to the
original caller, before advancing through that queried head. -/
theorem HeadVisit.incoming_origins [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {s head : RawStmt} {ah : List Abrupt} {incoming outgoing : LoopFlags}
    {pre post : ECtx × Nat} {m m' : CallMemo}
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    {visit : SpineHead rs sc names start s head ah incoming outgoing pre post m m'}
    (seen : HeadVisit receipt visit) :
    before.2 ≤ pre.2 ∧ ∀ k x, selected k incoming = some x → ReservedOrigin fl before.2 names x :=
  head_visit_invariant seen fl before.2 (fun k _ kept => Or.inl ⟨k, kept⟩) (Nat.le_refl _)

/-- Actual parent success constructs the spine and attributes every visited
head's incoming world at the original computed reservation setup. -/
theorem reserved_spine_head_origins [FreshNames] (rs : Option (List String))
    (input output : List RawStmt) (ab : List Abrupt) (fl final : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo cache : CallMemo) (after : ECtx × Nat)
    (extra : List String) (start : Nat)
    (run : ((((lowerList rs input).run fl).run sc).run
      (locals, ValuesV2.nextIndex (LoopFlags.protectedNames extra sc locals) start)).run memo =
        .ok ((((output, ab), final), after), cache)) :
    let names := LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    ∃ receipt : ListSpine rs sc names start input fl (locals, n) memo output ab final after cache,
      ∀ {s head ah incoming outgoing pre post m m'}
        (visit : SpineHead rs sc names start s head ah incoming outgoing pre post m m'),
        HeadVisit receipt visit → n ≤ pre.2 ∧
          ∀ k x, selected k incoming = some x → ReservedOrigin fl n names x := by
  refine ⟨reserved_list_spine rs input output ab fl final sc locals memo cache after extra start run, ?_⟩
  intro s head ah incoming outgoing pre post m m' visit seen
  exact seen.incoming_origins

/-- A visited successful continue reaches its actual flag call. Mode is
derived from success; both reuse and fresh allocation retain the exact postworld. -/
theorem HeadVisit.continue_receipt [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {head : RawStmt} {ah : List Abrupt} {incoming outgoing : LoopFlags}
    {pre post : ECtx × Nat} {m m' : CallMemo}
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    {visit : SpineHead rs sc names start .cont head ah incoming outgoing pre post m m'}
    (seen : HeadVisit receipt visit) :
    incoming.inLoop = true ∧ ∃ x,
      ((((Solidity.LoopFlags.flag .cnt).run incoming).run sc).run pre).run m =
        .ok (((x, outgoing), post), m') ∧
      head = .setBool x true ∧ ah = [.cnt] ∧ ReservedOrigin fl before.2 names x := by
  have inside : incoming.inLoop = true := by
    cases loop : incoming.inLoop with
    | true => rfl
    | false =>
      have bad := visit.run
      rw [cnt_outside rs incoming loop sc pre.1 pre.2 m] at bad
      cases bad
  have actual := visit.run
  rw [cnt_site rs incoming inside sc pre.1 pre.2 m, flag_run] at actual
  cases held : selected .cnt incoming with
  | some x =>
    rw [held] at actual
    change Except.ok (((((RawStmt.setBool x true), [Abrupt.cnt]), incoming), pre), m) = _ at actual
    cases actual
    exact ⟨inside, x, flag_reuse .cnt incoming x sc pre.1 pre.2 m held,
      rfl, rfl, seen.incoming_origins.2 .cnt x held⟩
  | none =>
    rw [held] at actual
    change Except.ok (((((RawStmt.setBool (FreshNames.name "cnt" pre.2) true), [Abrupt.cnt]),
      install .cnt incoming (FreshNames.name "cnt" pre.2)), (pre.1, pre.2 + 1)), m) = _ at actual
    cases actual
    have safe := fresh_disjoint .cnt names start pre.2 visit.entryFloor
    exact ⟨inside, FreshNames.name "cnt" pre.2, flag_fresh .cnt incoming sc pre.1 pre.2 m held,
      rfl, rfl, Or.inr ⟨.cnt, pre.2, seen.incoming_origins.1, rfl, safe.1, safe.2.1, safe.2.2⟩⟩

/-- Each visited head's exact postworld and slots retain the original caller's
counter bound and origins, including allocations internal to that atomic head. -/
theorem HeadVisit.outgoing_world [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {s head : RawStmt} {ah : List Abrupt} {incoming outgoing : LoopFlags}
    {pre post : ECtx × Nat} {m m' : CallMemo}
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    {visit : SpineHead rs sc names start s head ah incoming outgoing pre post m m'}
    (seen : HeadVisit receipt visit) :
    post.1 = pre.1 ∧ m' = m ∧ before.2 ≤ post.2 ∧
      ∀ k x, selected k outgoing = some x → ReservedOrigin fl before.2 names x := by
  have incoming := seen.incoming_origins
  have origins := Origins.lowerStmt_slot_origins_v2 rs s head ah _ _ sc pre post m m'
    names start visit.entryFloor visit.run
  exact ⟨visit.locals, visit.cache, Nat.le_trans incoming.1 visit.grows,
    fun k x held => origin_lift incoming.2 incoming.1 (origins k x held)⟩

/-- A visited block exposes its actual child spine and attributes every
reached child guard to the original caller, even when outer metadata is erased. -/
theorem HeadVisit.block_body_spine [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {body : List RawStmt} {head : RawStmt} {ah : List Abrupt}
    {incoming outgoing : LoopFlags} {pre post : ECtx × Nat} {m m' : CallMemo}
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    {visit : SpineHead rs sc names start (.block body) head ah incoming outgoing pre post m m'}
    (seen : HeadVisit receipt visit) :
    ∃ lowered kinds, head = RawStmt.block lowered ∧
      ah = (if incoming.inLoop then kinds else []) ∧
      ∃ child : ListSpine rs sc names start body incoming pre m lowered kinds outgoing post m',
        ∀ xs, GuardVisit child xs → ∀ x ∈ xs, ReservedOrigin fl before.2 names x := by
  obtain ⟨lowered, kinds, run, shape, metadata⟩ :=
    (block_run_success_iff rs body head ah incoming outgoing sc pre post m m').mp visit.run
  let child := list_spine_of_run rs body lowered kinds incoming outgoing sc pre post m m'
    names start visit.entryFloor run
  refine ⟨lowered, kinds, shape, metadata, child, ?_⟩
  intro xs reached x member
  exact origin_lift seen.incoming_origins.2 seen.incoming_origins.1
    (reached.root_origins x member)

/-- A visited unchecked exposes its actual child spine and attributes every
reached child guard to the original caller, even when outer metadata is erased. -/
theorem HeadVisit.unchecked_body_spine [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {body : List RawStmt} {head : RawStmt} {ah : List Abrupt}
    {incoming outgoing : LoopFlags} {pre post : ECtx × Nat} {m m' : CallMemo}
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    {visit : SpineHead rs sc names start (.unchecked body) head ah incoming outgoing pre post m m'}
    (seen : HeadVisit receipt visit) :
    ∃ lowered kinds, head = RawStmt.unchecked lowered ∧
      ah = (if incoming.inLoop then kinds else []) ∧
      ∃ child : ListSpine rs sc names start body incoming pre m lowered kinds outgoing post m',
        ∀ xs, GuardVisit child xs → ∀ x ∈ xs, ReservedOrigin fl before.2 names x := by
  obtain ⟨lowered, kinds, run, shape, metadata⟩ :=
    (unchecked_run_success_iff rs body head ah incoming outgoing sc pre post m m').mp visit.run
  let child := list_spine_of_run rs body lowered kinds incoming outgoing sc pre post m m'
    names start visit.entryFloor run
  refine ⟨lowered, kinds, shape, metadata, child, ?_⟩
  intro xs reached x member
  exact origin_lift seen.incoming_origins.2 seen.incoming_origins.1
    (reached.root_origins x member)

/-- A visited checked exposes its actual child spine and attributes every
reached child guard to the original caller, even when outer metadata is erased. -/
theorem HeadVisit.checked_body_spine [FreshNames] {rs : Option (List String)} {sc : ElabScope} {mode : OFMode}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {body : List RawStmt} {head : RawStmt} {ah : List Abrupt}
    {incoming outgoing : LoopFlags} {pre post : ECtx × Nat} {m m' : CallMemo}
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    {visit : SpineHead rs sc names start (.checked mode body) head ah incoming outgoing pre post m m'}
    (seen : HeadVisit receipt visit) :
    ∃ lowered kinds, head = RawStmt.checked mode lowered ∧
      ah = (if incoming.inLoop then kinds else []) ∧
      ∃ child : ListSpine rs sc names start body incoming pre m lowered kinds outgoing post m',
        ∀ xs, GuardVisit child xs → ∀ x ∈ xs, ReservedOrigin fl before.2 names x := by
  obtain ⟨lowered, kinds, run, shape, metadata⟩ :=
    (checked_run_success_iff mode rs body head ah incoming outgoing sc pre post m m').mp visit.run
  let child := list_spine_of_run rs body lowered kinds incoming outgoing sc pre post m m'
    names start visit.entryFloor run
  refine ⟨lowered, kinds, shape, metadata, child, ?_⟩
  intro xs reached x member
  exact origin_lift seen.incoming_origins.2 seen.incoming_origins.1
    (reached.root_origins x member)

private theorem rewritten_loop_guard (s : RawStmt) :
    LowerKernel.loopGuard (LowerKernel.loopRewrite s) = false := by
  rcases parts : LowerKernel.loopParts s with ⟨spec, c, init, upd, body, isDo⟩
  simp only [LowerKernel.loopRewrite, parts]
  apply Coverage.whileGuard_false
  simp [RawExpr.hasIncDec, RawExpr.any]

/-- An actually visited loop exposes its actual direct or rewritten body spine.
The rewrite branch and full parent endpoint are retained; child guards keep the
original caller's origins across loop entry/reset and arbitrary return sharing. -/
theorem HeadVisit.loop_body_spine [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {s head : RawStmt} {ah : List Abrupt} {incoming outgoing : LoopFlags}
    {pre post : ECtx × Nat} {m m' : CallMemo}
    (shape : (s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..) = true)
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    {visit : SpineHead rs sc names start s head ah incoming outgoing pre post m m'}
    (seen : HeadVisit receipt visit) :
    let target := if LowerKernel.loopGuard s then LowerKernel.loopRewrite s else s
    ((((lowerLoop rs target).run incoming).run sc).run pre).run m =
      .ok ((((head, ah), outgoing), post), m') ∧
    ∃ body kinds flags st bodyMemo,
      st.1 = pre.1 ∧ bodyMemo = m ∧ pre.2 ≤ st.2 ∧
      ∃ child : ListSpine rs sc names start (LowerKernel.loopBody target)
          (entry incoming) pre m body kinds flags st bodyMemo,
        ∀ xs, GuardVisit child xs → ∀ x ∈ xs, ReservedOrigin fl before.2 names x := by
  let target := if LowerKernel.loopGuard s then LowerKernel.loopRewrite s else s
  have actual := visit.run
  rw [loop_stmt_dispatch rs s shape] at actual
  have targetRun : ((((lowerLoop rs target).run incoming).run sc).run pre).run m =
      .ok ((((head, ah), outgoing), post), m') := by
    have cut := loop_success_prefixes_reserved rs s head ah incoming outgoing sc
      pre post m m' names start visit.entryFloor actual
    cases guard : LowerKernel.loopGuard s with
    | false => simpa only [target, guard, Bool.false_eq_true, ↓reduceIte] using actual
    | true => simpa only [target, guard, ↓reduceIte] using cut
  have direct : LowerKernel.loopGuard target = false := by
    cases guard : LowerKernel.loopGuard s with
    | false => simp only [target, guard, Bool.false_eq_true, ↓reduceIte]
    | true => simpa only [target, guard, ↓reduceIte] using rewritten_loop_guard s
  have cut := loop_success_prefixes_reserved rs target head ah incoming outgoing sc
    pre post m m' names start visit.entryFloor targetRun
  simp only [direct, Bool.false_eq_true, ↓reduceIte] at cut
  obtain ⟨body, kinds, flags, st, bodyMemo, bodyRun, ctx, threaded, grows, floor⟩ := cut
  let child := list_spine_of_run rs _ body kinds (entry incoming) flags sc pre st m bodyMemo
    names start visit.entryFloor bodyRun
  have held : ∀ k x, selected k (entry incoming) = some x → ReservedOrigin fl before.2 names x := by
    intro k x kept
    cases k with
    | brk => cases kept
    | cnt => cases kept
    | ret =>
      cases mode : incoming.inLoop with
      | false => simp [entry, selected, mode] at kept
      | true => exact seen.incoming_origins.2 .ret x (by simpa [entry, selected, mode] using kept)
  refine ⟨targetRun, body, kinds, flags, st, bodyMemo, ctx, threaded, grows, child, ?_⟩
  intro xs reached x member
  exact origin_lift held seen.incoming_origins.1 (reached.root_origins x member)

/-- The actual refusing statement reached through successful list prefixes.
There is no route through a suppressed tail and no returned error-world claim. -/
inductive RefusalVisit [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} :
    {input : List RawStmt} → {fl : LoopFlags} → {before : ECtx × Nat} →
    {memo : CallMemo} → {why : String} → ListRefusal rs sc names start input fl before memo why →
      RawStmt → LoopFlags → ECtx × Nat → CallMemo → Prop where
  | here (floor : ValuesV2.nextIndex names start ≤ st.2)
      (run : ((((lowerStmt rs s).run fl).run sc).run st).run memo = .error why) :
      RefusalVisit (ListRefusal.head (ss := ss) floor run) s fl st memo
  | tail (headR : SpineHead rs sc names start s head ah fl mid before st memo m)
      (called : ah.isEmpty = true ∨ s.isJump = false)
      (seen : RefusalVisit tailR bad incoming pre childMemo) :
      RefusalVisit (.tail headR called tailR) bad incoming pre childMemo

/-- The queried statement actually refuses with the parent's identical error text. -/
theorem RefusalVisit.run [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input : List RawStmt} {fl : LoopFlags}
    {before : ECtx × Nat} {memo : CallMemo} {why : String}
    {receipt : ListRefusal rs sc names start input fl before memo why}
    {s : RawStmt} {incoming : LoopFlags} {pre : ECtx × Nat} {childMemo : CallMemo}
    (seen : RefusalVisit receipt s incoming pre childMemo) :
    ((((lowerStmt rs s).run incoming).run sc).run pre).run childMemo = .error why := by
  induction seen with
  | here floor run => exact run
  | tail headR called seen ih => exact ih

/-- Every successful prefix preserves the queried input locals/memo and the
original counter bound, reservation floor and arbitrary held-slot origins. -/
theorem RefusalVisit.incoming_world [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input : List RawStmt} {fl : LoopFlags}
    {before : ECtx × Nat} {memo : CallMemo} {why : String}
    {receipt : ListRefusal rs sc names start input fl before memo why}
    {s : RawStmt} {incoming : LoopFlags} {pre : ECtx × Nat} {childMemo : CallMemo}
    (seen : RefusalVisit receipt s incoming pre childMemo) :
    pre.1 = before.1 ∧ childMemo = memo ∧ before.2 ≤ pre.2 ∧
      ValuesV2.nextIndex names start ≤ pre.2 ∧
      ∀ k x, selected k incoming = some x → ReservedOrigin fl before.2 names x := by
  induction seen with
  | here floor run => exact ⟨rfl, rfl, Nat.le_refl _, floor, fun k x held => Or.inl ⟨k, held⟩⟩
  | tail headR called seen ih =>
    have origins := Origins.lowerStmt_slot_origins_v2 _ _ _ _ _ _ _ _ _ _ _
      names start headR.entryFloor headR.run
    exact ⟨ih.1.trans headR.locals, ih.2.1.trans headR.cache,
      Nat.le_trans headR.grows ih.2.2.1, ih.2.2.2.1,
      fun k x held => origin_lift origins headR.grows (ih.2.2.2.2 k x held)⟩

/-- Every actual refusal receipt has a reached failing head, not merely a
conditional property about a possibly absent visit. -/
theorem ListRefusal.first_visit [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input : List RawStmt} {fl : LoopFlags}
    {before : ECtx × Nat} {memo : CallMemo} {why : String}
    (receipt : ListRefusal rs sc names start input fl before memo why) :
    ∃ s incoming pre childMemo, RefusalVisit receipt s incoming pre childMemo := by
  induction receipt with
  | head floor run => exact ⟨_, _, _, _, .here floor run⟩
  | tail headR called tailR ih =>
    obtain ⟨s, incoming, pre, childMemo, seen⟩ := ih
    exact ⟨s, incoming, pre, childMemo, .tail headR called seen⟩

/-- Original computed setup and parent refusal construct the visited atomic
refusal and all its actual incoming-world facts, without a trace/floor premise. -/
theorem reserved_refusal_frontier [FreshNames] (rs : Option (List String))
    (input : List RawStmt) (fl : LoopFlags) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) (why : String) (extra : List String) (start : Nat)
    (run : ((((lowerList rs input).run fl).run sc).run
      (locals, ValuesV2.nextIndex (LoopFlags.protectedNames extra sc locals) start)).run memo =
        .error why) :
    let names := LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    ∃ receipt : ListRefusal rs sc names start input fl (locals, n) memo why,
      ∃ s incoming pre childMemo, RefusalVisit receipt s incoming pre childMemo ∧
        ((((lowerStmt rs s).run incoming).run sc).run pre).run childMemo = .error why ∧
        pre.1 = locals ∧ childMemo = memo ∧ n ≤ pre.2 ∧
        ValuesV2.nextIndex names start ≤ pre.2 ∧
        ∀ k x, selected k incoming = some x → ReservedOrigin fl n names x := by
  let receipt := reserved_list_refusal rs input fl sc locals memo why extra start run
  obtain ⟨s, incoming, pre, childMemo, seen⟩ := receipt.first_visit
  exact ⟨receipt, s, incoming, pre, childMemo, seen, seen.run, seen.incoming_world⟩

private theorem refusal_child_receipt [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input : List RawStmt} {fl : LoopFlags}
    {before : ECtx × Nat} {memo : CallMemo} {why : String}
    {receipt : ListRefusal rs sc names start input fl before memo why}
    {s : RawStmt} {incoming : LoopFlags} {pre : ECtx × Nat} {childMemo : CallMemo}
    (seen : RefusalVisit receipt s incoming pre childMemo) (body : List RawStmt)
    (run : ((((lowerList rs body).run incoming).run sc).run pre).run childMemo = .error why) :
    ∃ child : ListRefusal rs sc names start body incoming pre childMemo why,
      ((((lowerList rs body).run incoming).run sc).run pre).run childMemo = .error why ∧
      ∀ bad flags state cache (_nested : RefusalVisit child bad flags state cache),
        ((((lowerStmt rs bad).run flags).run sc).run state).run cache = .error why ∧
        state.1 = before.1 ∧ cache = memo ∧ before.2 ≤ state.2 ∧
        ValuesV2.nextIndex names start ≤ state.2 ∧
        ∀ k x, selected k flags = some x → ReservedOrigin fl before.2 names x := by
  have outer := seen.incoming_world
  let child := list_refusal_of_run rs body incoming sc pre childMemo why names start outer.2.2.2.1 run
  refine ⟨child, run, ?_⟩
  intro bad flags state cache nested
  have inner := nested.incoming_world
  exact ⟨nested.run, inner.1.trans outer.1, inner.2.1.trans outer.2.1,
    Nat.le_trans outer.2.2.1 inner.2.2.1, inner.2.2.2.1,
    fun k x held => origin_lift outer.2.2.2.2 outer.2.2.1 (inner.2.2.2.2 k x held)⟩

/-- An actually refusing block exposes its actual child refusal and keeps
all queried child-prefix inputs attributable to the original caller. -/
theorem RefusalVisit.block_body_refusal [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input : List RawStmt} {fl : LoopFlags}
    {before : ECtx × Nat} {memo : CallMemo} {why : String}
    {receipt : ListRefusal rs sc names start input fl before memo why}
    {body : List RawStmt} {incoming : LoopFlags} {pre : ECtx × Nat} {childMemo : CallMemo}
    (seen : RefusalVisit receipt (.block body) incoming pre childMemo) :
    ((((lowerStmt rs (.block body)).run incoming).run sc).run pre).run childMemo = .error why ∧
    ∃ child : ListRefusal rs sc names start body incoming pre childMemo why,
      ((((lowerList rs body).run incoming).run sc).run pre).run childMemo = .error why ∧
      ∀ bad flags state cache (_nested : RefusalVisit child bad flags state cache),
        ((((lowerStmt rs bad).run flags).run sc).run state).run cache = .error why ∧
        state.1 = before.1 ∧ cache = memo ∧ before.2 ≤ state.2 ∧
        ValuesV2.nextIndex names start ≤ state.2 ∧
        ∀ k x, selected k flags = some x → ReservedOrigin fl before.2 names x := by
  exact ⟨seen.run, refusal_child_receipt seen body
    ((block_error_iff rs body incoming sc pre childMemo why).mp seen.run)⟩

/-- An actually refusing unchecked exposes its actual child refusal and keeps
all queried child-prefix inputs attributable to the original caller. -/
theorem RefusalVisit.unchecked_body_refusal [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input : List RawStmt} {fl : LoopFlags}
    {before : ECtx × Nat} {memo : CallMemo} {why : String}
    {receipt : ListRefusal rs sc names start input fl before memo why}
    {body : List RawStmt} {incoming : LoopFlags} {pre : ECtx × Nat} {childMemo : CallMemo}
    (seen : RefusalVisit receipt (.unchecked body) incoming pre childMemo) :
    ((((lowerStmt rs (.unchecked body)).run incoming).run sc).run pre).run childMemo = .error why ∧
    ∃ child : ListRefusal rs sc names start body incoming pre childMemo why,
      ((((lowerList rs body).run incoming).run sc).run pre).run childMemo = .error why ∧
      ∀ bad flags state cache (_nested : RefusalVisit child bad flags state cache),
        ((((lowerStmt rs bad).run flags).run sc).run state).run cache = .error why ∧
        state.1 = before.1 ∧ cache = memo ∧ before.2 ≤ state.2 ∧
        ValuesV2.nextIndex names start ≤ state.2 ∧
        ∀ k x, selected k flags = some x → ReservedOrigin fl before.2 names x := by
  exact ⟨seen.run, refusal_child_receipt seen body
    ((unchecked_error_iff rs body incoming sc pre childMemo why).mp seen.run)⟩

/-- An actually refusing checked exposes its actual child refusal and keeps
all queried child-prefix inputs attributable to the original caller. -/
theorem RefusalVisit.checked_body_refusal [FreshNames] {rs : Option (List String)} {sc : ElabScope} {mode : OFMode}
    {names : List String} {start : Nat} {input : List RawStmt} {fl : LoopFlags}
    {before : ECtx × Nat} {memo : CallMemo} {why : String}
    {receipt : ListRefusal rs sc names start input fl before memo why}
    {body : List RawStmt} {incoming : LoopFlags} {pre : ECtx × Nat} {childMemo : CallMemo}
    (seen : RefusalVisit receipt (.checked mode body) incoming pre childMemo) :
    ((((lowerStmt rs (.checked mode body)).run incoming).run sc).run pre).run childMemo = .error why ∧
    ∃ child : ListRefusal rs sc names start body incoming pre childMemo why,
      ((((lowerList rs body).run incoming).run sc).run pre).run childMemo = .error why ∧
      ∀ bad flags state cache (_nested : RefusalVisit child bad flags state cache),
        ((((lowerStmt rs bad).run flags).run sc).run state).run cache = .error why ∧
        state.1 = before.1 ∧ cache = memo ∧ before.2 ≤ state.2 ∧
        ValuesV2.nextIndex names start ≤ state.2 ∧
        ∀ k x, selected k flags = some x → ReservedOrigin fl before.2 names x := by
  exact ⟨seen.run, refusal_child_receipt seen body
    ((checked_error_iff mode rs body incoming sc pre childMemo why).mp seen.run)⟩

/-- Actual loop refusal reaches its direct or rewritten body. Entry resets
break/continue and conditionally shares return; every reached child input keeps
its original caller's world facts. No returned error world is asserted. -/
theorem RefusalVisit.loop_body_refusal [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input : List RawStmt} {fl : LoopFlags}
    {before : ECtx × Nat} {memo : CallMemo} {why : String}
    {s : RawStmt} {incoming : LoopFlags} {pre : ECtx × Nat} {childMemo : CallMemo}
    (shape : (s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..) = true)
    {receipt : ListRefusal rs sc names start input fl before memo why}
    (seen : RefusalVisit receipt s incoming pre childMemo) :
    let target := if LowerKernel.loopGuard s then LowerKernel.loopRewrite s else s
    ((((lowerStmt rs s).run incoming).run sc).run pre).run childMemo = .error why ∧
    ((((lowerLoop rs target).run incoming).run sc).run pre).run childMemo = .error why ∧
    ∃ child : ListRefusal rs sc names start (LowerKernel.loopBody target)
        (entry incoming) pre childMemo why,
      ((((lowerList rs (LowerKernel.loopBody target)).run (entry incoming)).run sc).run pre).run
        childMemo = .error why ∧
      ∀ bad flags state cache (_nested : RefusalVisit child bad flags state cache),
        ((((lowerStmt rs bad).run flags).run sc).run state).run cache = .error why ∧
        state.1 = before.1 ∧ cache = memo ∧ before.2 ≤ state.2 ∧
        ValuesV2.nextIndex names start ≤ state.2 ∧
        ∀ k x, selected k flags = some x → ReservedOrigin fl before.2 names x := by
  let target := if LowerKernel.loopGuard s then LowerKernel.loopRewrite s else s
  have actual := seen.run
  rw [loop_stmt_dispatch rs s shape] at actual
  have targetRun : ((((lowerLoop rs target).run incoming).run sc).run pre).run childMemo = .error why := by
    have cut := (loop_error_iff rs s incoming sc pre childMemo why).mp actual
    cases guard : LowerKernel.loopGuard s with
    | false => simpa only [target, guard, Bool.false_eq_true, ↓reduceIte] using actual
    | true => simpa only [target, guard, ↓reduceIte] using cut
  have direct : LowerKernel.loopGuard target = false := by
    cases guard : LowerKernel.loopGuard s with
    | false => simp only [target, guard, Bool.false_eq_true, ↓reduceIte]
    | true => simpa only [target, guard, ↓reduceIte] using rewritten_loop_guard s
  have bodyRun := (loop_error_iff rs target incoming sc pre childMemo why).mp targetRun
  simp only [direct, Bool.false_eq_true, ↓reduceIte] at bodyRun
  have outer := seen.incoming_world
  let child := list_refusal_of_run rs _ (entry incoming) sc pre childMemo why
    names start outer.2.2.2.1 bodyRun
  have held : ∀ k x, selected k (entry incoming) = some x → ReservedOrigin fl before.2 names x := by
    intro k x kept
    cases k with
    | brk => cases kept
    | cnt => cases kept
    | ret =>
      cases mode : incoming.inLoop with
      | false => simp [entry, selected, mode] at kept
      | true => exact outer.2.2.2.2 .ret x (by simpa [entry, selected, mode] using kept)
  refine ⟨seen.run, targetRun, child, bodyRun, ?_⟩
  intro bad flags state cache nested
  have inner := nested.incoming_world
  exact ⟨nested.run, inner.1.trans outer.1, inner.2.1.trans outer.2.1,
    Nat.le_trans outer.2.2.1 inner.2.2.1, inner.2.2.2.1,
    fun k x kept => origin_lift held outer.2.2.1 (inner.2.2.2.2 k x kept)⟩

/-- A refusing conditional visits either its then-list, or its else-list after
an actual successful then-prefix. Both paths retain the original caller's world
facts for every reached child refusal input. -/
theorem RefusalVisit.ite_branch_refusal [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input : List RawStmt} {fl : LoopFlags}
    {before : ECtx × Nat} {memo : CallMemo} {why : String}
    {receipt : ListRefusal rs sc names start input fl before memo why}
    {c : RawExpr} {t e : List RawStmt} {incoming : LoopFlags}
    {pre : ECtx × Nat} {childMemo : CallMemo}
    (seen : RefusalVisit receipt (.ite c t e) incoming pre childMemo) :
    ((((lowerStmt rs (.ite c t e)).run incoming).run sc).run pre).run childMemo = .error why ∧
    ∃ body flags state cache,
      ((body = t ∧ flags = incoming ∧ state = pre ∧ cache = childMemo) ∨
        ∃ lowered kinds, body = e ∧
          ((((lowerList rs t).run incoming).run sc).run pre).run childMemo =
            .ok ((((lowered, kinds), flags), state), cache) ∧
          ListSpine rs sc names start t incoming pre childMemo lowered kinds flags state cache) ∧
      ∃ child : ListRefusal rs sc names start body flags state cache why,
        ((((lowerList rs body).run flags).run sc).run state).run cache = .error why ∧
        ∀ bad next siteState m (_nested : RefusalVisit child bad next siteState m),
          ((((lowerStmt rs bad).run next).run sc).run siteState).run m = .error why ∧
          siteState.1 = before.1 ∧ m = memo ∧ before.2 ≤ siteState.2 ∧
          ValuesV2.nextIndex names start ≤ siteState.2 ∧
          ∀ k x, selected k next = some x → ReservedOrigin fl before.2 names x := by
  refine ⟨seen.run, ?_⟩
  rcases (ite_error_iff rs c t e incoming sc pre childMemo why).mp seen.run with
    failed | ⟨lowered, kinds, flags, state, cache, prefixRun, failed⟩
  · exact ⟨t, incoming, pre, childMemo, Or.inl ⟨rfl, rfl, rfl, rfl⟩,
      refusal_child_receipt seen t failed⟩
  · have outer := seen.incoming_world
    have floor := outer.2.2.2.1
    have prefixR := list_spine_of_run rs t lowered kinds incoming flags sc pre state
      childMemo cache names start floor prefixRun
    obtain ⟨ctx, grows, threaded⟩ := LoopCounter.lowerList_preserves_flags
      rs t lowered kinds incoming flags sc pre state childMemo cache prefixRun
    have slots := Origins.lowerList_slot_origins_v2 rs t lowered kinds incoming flags sc
      pre state childMemo cache names start floor prefixRun
    let child := list_refusal_of_run rs e flags sc state cache why names start
      (Nat.le_trans floor grows) failed
    refine ⟨e, flags, state, cache, Or.inr ⟨lowered, kinds, rfl, prefixRun, prefixR⟩,
      child, failed, ?_⟩
    intro bad next siteState m nested
    have inner := nested.incoming_world
    have held : ∀ k x, selected k flags = some x → ReservedOrigin fl before.2 names x :=
      fun k x kept => origin_lift outer.2.2.2.2 outer.2.2.1 (slots k x kept)
    exact ⟨nested.run, (inner.1.trans ctx).trans outer.1,
      (inner.2.1.trans threaded).trans outer.2.1,
      Nat.le_trans outer.2.2.1 (Nat.le_trans grows inner.2.2.1), inner.2.2.2.1,
      fun k x kept => origin_lift held (Nat.le_trans outer.2.2.1 grows) (inner.2.2.2.2 k x kept)⟩

/-- A successful visited conditional exposes both actual branch spines, in
lowering order, and attributes their reached guards to the original caller. -/
theorem HeadVisit.ite_branch_spines [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {c : RawExpr} {t e : List RawStmt} {head : RawStmt} {ah : List Abrupt}
    {incoming outgoing : LoopFlags} {pre post : ECtx × Nat} {m m' : CallMemo}
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    {visit : SpineHead rs sc names start (.ite c t e) head ah incoming outgoing pre post m m'}
    (seen : HeadVisit receipt visit) :
    ((((lowerStmt rs (.ite c t e)).run incoming).run sc).run pre).run m =
      .ok ((((head, ah), outgoing), post), m') ∧
    ∃ t' e' a b mid st branchMemo,
      ((((lowerList rs t).run incoming).run sc).run pre).run m =
        .ok ((((t', a), mid), st), branchMemo) ∧
      ((((lowerList rs e).run mid).run sc).run st).run branchMemo =
        .ok ((((e', b), outgoing), post), m') ∧
      head = RawStmt.ite c t' e' ∧ ah = (if incoming.inLoop then Abrupt.union a b else []) ∧
      ∃ left : ListSpine rs sc names start t incoming pre m t' a mid st branchMemo,
        ∃ right : ListSpine rs sc names start e mid st branchMemo e' b outgoing post m',
          (∀ xs, GuardVisit left xs → ∀ x ∈ xs, ReservedOrigin fl before.2 names x) ∧
          (∀ xs, GuardVisit right xs → ∀ x ∈ xs, ReservedOrigin fl before.2 names x) := by
  obtain ⟨t', e', a, b, mid, st, branchMemo, ht, he, shape, metadata,
      _ctx, _postCtx, _memo, _postMemo, grow, _postGrow, floor, _postFloor⟩ :=
    ite_success_reserved rs c t e head ah incoming outgoing sc pre post m m'
      names start visit.entryFloor visit.run
  let left := list_spine_of_run rs t t' a incoming mid sc pre st m branchMemo
    names start visit.entryFloor ht
  let right := list_spine_of_run rs e e' b mid outgoing sc st post branchMemo m'
    names start floor he
  have outer := seen.incoming_origins
  have slots := Origins.lowerList_slot_origins_v2 rs t t' a incoming mid sc pre st m branchMemo
    names start visit.entryFloor ht
  have held : ∀ k x, selected k mid = some x → ReservedOrigin fl before.2 names x :=
    fun k x kept => origin_lift outer.2 outer.1 (slots k x kept)
  refine ⟨visit.run, t', e', a, b, mid, st, branchMemo, ht, he, shape, metadata, left, right, ?_, ?_⟩
  · intro xs reached x member
    exact origin_lift outer.2 outer.1 (reached.root_origins x member)
  · intro xs reached x member
    exact origin_lift held (Nat.le_trans outer.1 grow) (reached.root_origins x member)

/-- The actual successful clause-list prefixes before the first refusing list.
Only production `lowerList` calls occur here; no returned error world is stored. -/
inductive ClauseRefusal [FreshNames] (rs : Option (List String)) (sc : ElabScope)
    (names : List String) (start : Nat) (why : String) :
    List (List RawStmt) → LoopFlags → ECtx × Nat → CallMemo → Prop where
  | here (child : ListRefusal rs sc names start body fl st memo why) :
      ClauseRefusal rs sc names start why (body :: rest) fl st memo
  | next (prefixR : ListSpine rs sc names start body fl before memo lowered kinds mid st cache)
      (tail : ClauseRefusal rs sc names start why rest mid st cache) :
      ClauseRefusal rs sc names start why (body :: rest) fl before memo

/-- A genuinely reached primitive or atomic refusal inside the refusing clause,
following precisely the successful clause prefixes and child-list prefixes. -/
inductive ClauseRefusalVisit [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {why : String} :
    {bodies : List (List RawStmt)} → {fl : LoopFlags} → {before : ECtx × Nat} →
    {memo : CallMemo} → ClauseRefusal rs sc names start why bodies fl before memo →
      RawStmt → LoopFlags → ECtx × Nat → CallMemo → Prop where
  | here (child : ListRefusal rs sc names start body fl st memo why)
      (seen : RefusalVisit child bad incoming pre childMemo) :
      ClauseRefusalVisit (ClauseRefusal.here (rest := rest) child) bad incoming pre childMemo
  | next (prefixR : ListSpine rs sc names start body fl before memo lowered kinds mid st cache)
      (seen : ClauseRefusalVisit tail bad incoming pre childMemo) :
      ClauseRefusalVisit (.next prefixR tail) bad incoming pre childMemo

/-- The entry floor is recorded by every actual successful list spine. -/
theorem ListSpine.entry_floor [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    (receipt : ListSpine rs sc names start input fl before memo output ab final after cache) :
    ValuesV2.nextIndex names start ≤ before.2 := by
  cases receipt with
  | nil reserved => exact reserved
  | quiet headR _ _ => exact headR.entryFloor
  | jump headR _ _ => exact headR.entryFloor
  | emptyTail headR _ _ _ => exact headR.entryFloor
  | guardedTail headR _ _ _ _ _ => exact headR.entryFloor

/-- Every reached clause refusal retains its actual error and derives its input
world and reservation from all preceding actual successful clause calls. -/
theorem ClauseRefusalVisit.incoming_world [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {why : String} {bodies : List (List RawStmt)}
    {fl : LoopFlags} {before : ECtx × Nat} {memo : CallMemo}
    {receipt : ClauseRefusal rs sc names start why bodies fl before memo}
    {bad : RawStmt} {incoming : LoopFlags} {pre : ECtx × Nat} {childMemo : CallMemo}
    (seen : ClauseRefusalVisit receipt bad incoming pre childMemo) :
    ((((lowerStmt rs bad).run incoming).run sc).run pre).run childMemo = .error why ∧
    pre.1 = before.1 ∧ childMemo = memo ∧ before.2 ≤ pre.2 ∧
    ValuesV2.nextIndex names start ≤ pre.2 ∧
    ∀ k x, selected k incoming = some x → ReservedOrigin fl before.2 names x := by
  induction seen with
  | here child seen => exact ⟨seen.run, seen.incoming_world⟩
  | next prefixR seen ih =>
    obtain ⟨ctx, grow, cache⟩ := LoopCounter.lowerList_preserves_flags _ _ _ _ _ _ _ _ _ _ _ prefixR.run
    have floor := prefixR.entry_floor
    have slots := Origins.lowerList_slot_origins_v2 _ _ _ _ _ _ _ _ _ _ _ names start floor prefixR.run
    exact ⟨ih.1, ih.2.1.trans ctx, ih.2.2.1.trans cache,
      Nat.le_trans grow ih.2.2.2.1, ih.2.2.2.2.1,
      fun k x held => origin_lift slots grow (ih.2.2.2.2.2 k x held)⟩

/-- Every actual clause refusal has a reached failing site. -/
theorem ClauseRefusal.first_visit [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {why : String} {bodies : List (List RawStmt)}
    {fl : LoopFlags} {before : ECtx × Nat} {memo : CallMemo}
    (receipt : ClauseRefusal rs sc names start why bodies fl before memo) :
    ∃ bad incoming pre childMemo, ClauseRefusalVisit receipt bad incoming pre childMemo := by
  induction receipt with
  | here child =>
    obtain ⟨bad, incoming, pre, childMemo, seen⟩ := child.first_visit
    exact ⟨bad, incoming, pre, childMemo, .here child seen⟩
  | next prefixR tail ih =>
    obtain ⟨bad, incoming, pre, childMemo, seen⟩ := ih
    exact ⟨bad, incoming, pre, childMemo, .next prefixR seen⟩

/-- Actual try refusal supplies either its immediate rejection or the complete
successful clause-prefix spines and the first actual refusing clause list. -/
theorem try_clause_refusal_of_run [FreshNames] (rs : Option (List String))
    (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt)
    (fl : LoopFlags) (sc : ElabScope) (before : ECtx × Nat) (memo : CallMemo) (why : String)
    (names : List String) (start : Nat) (floor : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerStmt rs (.tryCall e g args rets ok err code pnc other)).run fl).run sc).run before).run memo = .error why) :
    (fl.inLoop = true ∧ (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = true ∧
      why = "`break`, `continue` or `return` inside `try` inside a loop") ∨
    ((fl.inLoop = true → (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = false) ∧
      ClauseRefusal rs sc names start why [ok, err, pnc, other]
        (if fl.inLoop then ({} : LoopFlags) else fl) before memo) := by
  rcases try_error_prefixes_reserved rs e g args rets ok err code pnc other fl sc before memo why
      names start floor run with rejected | ⟨allowed, cases⟩
  · exact Or.inl rejected
  · refine Or.inr ⟨allowed, ?_⟩
    rcases cases with bad | ⟨ok', a, f1, s1, m1, h1, _, _, _, floor1, rest1⟩
    · exact .here (list_refusal_of_run _ _ _ _ _ _ _ _ _ floor bad)
    · apply ClauseRefusal.next (list_spine_of_run _ _ _ _ _ _ _ _ _ _ _ _ _ floor h1)
      rcases rest1 with bad | ⟨err', b, f2, s2, m2, h2, _, _, _, floor2, rest2⟩
      · exact .here (list_refusal_of_run _ _ _ _ _ _ _ _ _ floor1 bad)
      · apply ClauseRefusal.next (list_spine_of_run _ _ _ _ _ _ _ _ _ _ _ _ _ floor1 h2)
        rcases rest2 with bad | ⟨pnc', c, f3, s3, m3, h3, _, _, _, floor3, bad⟩
        · exact .here (list_refusal_of_run _ _ _ _ _ _ _ _ _ floor2 bad)
        · exact .next (list_spine_of_run _ _ _ _ _ _ _ _ _ _ _ _ _ floor2 h3)
            (.here (list_refusal_of_run _ _ _ _ _ _ _ _ _ floor3 bad))

/-- A visited try refusal lifts each reached clause input to the original caller,
including the production flag reset when a jump-free try is lowered in a loop. -/
theorem RefusalVisit.try_clause_refusal [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input : List RawStmt} {fl : LoopFlags}
    {before : ECtx × Nat} {memo : CallMemo} {why : String}
    {receipt : ListRefusal rs sc names start input fl before memo why}
    {e : RawExpr} {g : String} {args : List RawExpr} {rets : List (RawTy × String)}
    {ok err : List RawStmt} {code : Option String} {pnc other : List RawStmt}
    {incoming : LoopFlags} {pre : ECtx × Nat} {childMemo : CallMemo}
    (seen : RefusalVisit receipt (.tryCall e g args rets ok err code pnc other) incoming pre childMemo) :
    ((((lowerStmt rs (.tryCall e g args rets ok err code pnc other)).run incoming).run sc).run pre).run childMemo = .error why ∧
    ((incoming.inLoop = true ∧ (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = true ∧
      why = "`break`, `continue` or `return` inside `try` inside a loop") ∨
    ((incoming.inLoop = true → (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = false) ∧
      ∃ child : ClauseRefusal rs sc names start why [ok, err, pnc, other]
          (if incoming.inLoop then ({} : LoopFlags) else incoming) pre childMemo,
        (∃ bad flags state cache, ClauseRefusalVisit child bad flags state cache) ∧
        ∀ bad flags state cache (_nested : ClauseRefusalVisit child bad flags state cache),
          ((((lowerStmt rs bad).run flags).run sc).run state).run cache = .error why ∧
          state.1 = before.1 ∧ cache = memo ∧ before.2 ≤ state.2 ∧
          ValuesV2.nextIndex names start ≤ state.2 ∧
          ∀ k x, selected k flags = some x → ReservedOrigin fl before.2 names x)) := by
  have outer := seen.incoming_world
  refine ⟨seen.run, ?_⟩
  rcases try_clause_refusal_of_run rs e g args rets ok err code pnc other incoming sc pre childMemo why
      names start outer.2.2.2.1 seen.run with rejected | ⟨allowed, child⟩
  · exact Or.inl rejected
  · refine Or.inr ⟨allowed, child, child.first_visit, ?_⟩
    have held : ∀ k x, selected k (if incoming.inLoop then ({} : LoopFlags) else incoming) = some x →
        ReservedOrigin fl before.2 names x := by
      intro k x kept
      cases mode : incoming.inLoop with
      | false => exact outer.2.2.2.2 k x (by simpa only [mode, Bool.false_eq_true, ↓reduceIte] using kept)
      | true => cases k <;> simp [mode, selected] at kept
    intro bad flags state cache nested
    have inner := nested.incoming_world
    exact ⟨inner.1, inner.2.1.trans outer.1, inner.2.2.1.trans outer.2.1,
      Nat.le_trans outer.2.2.1 inner.2.2.2.1, inner.2.2.2.2.1,
      fun k x kept => origin_lift held outer.2.2.1 (inner.2.2.2.2.2 k x kept)⟩

/-- The actual input world of every visited successful list head. -/
theorem HeadVisit.incoming_world [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {s head : RawStmt} {ah : List Abrupt} {incoming outgoing : LoopFlags}
    {pre post : ECtx × Nat} {m m' : CallMemo}
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    {visit : SpineHead rs sc names start s head ah incoming outgoing pre post m m'}
    (seen : HeadVisit receipt visit) :
    pre.1 = before.1 ∧ m = memo ∧ before.2 ≤ pre.2 ∧
    ValuesV2.nextIndex names start ≤ pre.2 ∧
    ∀ k x, selected k incoming = some x → ReservedOrigin fl before.2 names x := by
  have worlds : pre.1 = before.1 ∧ m = memo := by
    induction seen with
    | hereQuiet headR tailR => exact ⟨rfl, rfl⟩
    | hereJump headR ss => exact ⟨rfl, rfl⟩
    | hereEmpty headR tailR => exact ⟨rfl, rfl⟩
    | hereGuarded headR tailR guardR => exact ⟨rfl, rfl⟩
    | quiet headR seen ih => exact ⟨ih.1.trans headR.locals, ih.2.trans headR.cache⟩
    | emptyTail headR seen ih => exact ⟨ih.1.trans headR.locals, ih.2.trans headR.cache⟩
    | guardedTail headR seen ih => exact ⟨ih.1.trans headR.locals, ih.2.trans headR.cache⟩
  exact ⟨worlds.1, worlds.2, seen.incoming_origins.1, visit.entryFloor, seen.incoming_origins.2⟩

/-- Actual successful clause calls, retaining every complete intermediate world. -/
inductive ClauseSpine [FreshNames] (rs : Option (List String)) (sc : ElabScope)
    (names : List String) (start : Nat) :
    List (List RawStmt) → LoopFlags → ECtx × Nat → CallMemo →
      List (List RawStmt) → LoopFlags → ECtx × Nat → CallMemo → Prop where
  | nil : ClauseSpine rs sc names start [] fl st memo [] fl st memo
  | next (prefixR : ListSpine rs sc names start body fl before memo lowered kinds mid st cache)
      (tail : ClauseSpine rs sc names start rest mid st cache outputs final after lastMemo) :
      ClauseSpine rs sc names start (body :: rest) fl before memo (lowered :: outputs) final after lastMemo

/-- A head actually visited inside one of the sequential successful clauses. -/
inductive ClauseHeadVisit [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} :
    {bodies : List (List RawStmt)} → {fl : LoopFlags} → {before : ECtx × Nat} → {memo : CallMemo} →
    {outputs : List (List RawStmt)} → {final : LoopFlags} → {after : ECtx × Nat} → {cache : CallMemo} →
    ClauseSpine rs sc names start bodies fl before memo outputs final after cache →
    {s head : RawStmt} → {ah : List Abrupt} → {incoming outgoing : LoopFlags} →
    {pre post : ECtx × Nat} → {m m' : CallMemo} →
      SpineHead rs sc names start s head ah incoming outgoing pre post m m' → Prop where
  | here (prefixR : ListSpine rs sc names start body fl before memo lowered kinds mid st cache)
      (tail : ClauseSpine rs sc names start rest mid st cache outputs final after lastMemo)
      (seen : HeadVisit prefixR visit) : ClauseHeadVisit (.next prefixR tail) visit
  | next (prefixR : ListSpine rs sc names start body fl before memo lowered kinds mid st cache)
      (seen : ClauseHeadVisit tail visit) : ClauseHeadVisit (.next prefixR tail) visit

/-- All successful clause prefixes preserve a reached head's original input
locals/memo, reservation and arbitrary selected-slot origins. -/
theorem ClauseHeadVisit.incoming_world [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {bodies outputs : List (List RawStmt)}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {s head : RawStmt} {ah : List Abrupt} {incoming outgoing : LoopFlags}
    {pre post : ECtx × Nat} {m m' : CallMemo}
    {receipt : ClauseSpine rs sc names start bodies fl before memo outputs final after cache}
    {visit : SpineHead rs sc names start s head ah incoming outgoing pre post m m'}
    (seen : ClauseHeadVisit receipt visit) :
    pre.1 = before.1 ∧ m = memo ∧ before.2 ≤ pre.2 ∧
    ValuesV2.nextIndex names start ≤ pre.2 ∧
    ∀ k x, selected k incoming = some x → ReservedOrigin fl before.2 names x := by
  induction seen with
  | here prefixR tail seen => exact seen.incoming_world
  | next prefixR seen ih =>
    obtain ⟨ctx, grow, cache⟩ := LoopCounter.lowerList_preserves_flags _ _ _ _ _ _ _ _ _ _ _ prefixR.run
    have slots := Origins.lowerList_slot_origins_v2 _ _ _ _ _ _ _ _ _ _ _
      names start prefixR.entry_floor prefixR.run
    exact ⟨ih.1.trans ctx, ih.2.1.trans cache, Nat.le_trans grow ih.2.2.1, ih.2.2.2.1,
      fun k x held => origin_lift slots grow (ih.2.2.2.2 k x held)⟩

/-- The actual output world of a queried successful clause head, relative to
its original sequence input rather than only the head's own input. -/
theorem ClauseHeadVisit.outgoing_world [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {bodies outputs : List (List RawStmt)}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {s head : RawStmt} {ah : List Abrupt} {incoming outgoing : LoopFlags}
    {pre post : ECtx × Nat} {m m' : CallMemo}
    {receipt : ClauseSpine rs sc names start bodies fl before memo outputs final after cache}
    {visit : SpineHead rs sc names start s head ah incoming outgoing pre post m m'}
    (seen : ClauseHeadVisit receipt visit) :
    post.1 = before.1 ∧ m' = memo ∧ before.2 ≤ post.2 ∧
    ValuesV2.nextIndex names start ≤ post.2 ∧
    ∀ k x, selected k outgoing = some x → ReservedOrigin fl before.2 names x := by
  have world := seen.incoming_world
  have slots := Origins.lowerStmt_slot_origins_v2 _ _ _ _ _ _ _ _ _ _ _
    names start visit.entryFloor visit.run
  exact ⟨visit.locals.trans world.1, visit.cache.trans world.2.1,
    Nat.le_trans world.2.2.1 visit.grows, visit.exitFloor,
    fun k x held => origin_lift world.2.2.2.2 world.2.2.1 (slots k x held)⟩

/-- Successful try lowering exposes all four actual clause spines, its emitted
syntax/metadata and flag restoration; queried clause heads retain caller worlds. -/
theorem HeadVisit.try_clause_spines [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {e : RawExpr} {g : String} {args : List RawExpr} {rets : List (RawTy × String)}
    {ok err : List RawStmt} {code : Option String} {pnc other : List RawStmt}
    {head : RawStmt} {ah : List Abrupt} {incoming outgoing : LoopFlags}
    {pre post : ECtx × Nat} {m m' : CallMemo}
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    {visit : SpineHead rs sc names start (.tryCall e g args rets ok err code pnc other)
      head ah incoming outgoing pre post m m'} (seen : HeadVisit receipt visit) :
    ((((lowerStmt rs (.tryCall e g args rets ok err code pnc other)).run incoming).run sc).run pre).run m =
      .ok ((((head, ah), outgoing), post), m') ∧
    ∃ ok' err' pnc' other' flags,
      head = RawStmt.tryCall e g args rets ok' err' code pnc' other' ∧ ah = [] ∧
      outgoing = (if incoming.inLoop then incoming else flags) ∧
      (incoming.inLoop = true → (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = false) ∧
      ∃ child : ClauseSpine rs sc names start [ok, err, pnc, other]
          (if incoming.inLoop then ({} : LoopFlags) else incoming) pre m
          [ok', err', pnc', other'] flags post m',
        ∀ {s out kinds f f' st st' hm hm'}
          {headR : SpineHead rs sc names start s out kinds f f' st st' hm hm'}
          (_nested : ClauseHeadVisit child headR),
          st.1 = before.1 ∧ hm = memo ∧ before.2 ≤ st.2 ∧
          ValuesV2.nextIndex names start ≤ st.2 ∧
          (∀ k x, selected k f = some x → ReservedOrigin fl before.2 names x) ∧
          st'.1 = before.1 ∧ hm' = memo ∧ before.2 ≤ st'.2 ∧
          ValuesV2.nextIndex names start ≤ st'.2 ∧
          ∀ k x, selected k f' = some x → ReservedOrigin fl before.2 names x := by
  obtain ⟨ok', err', pnc', other', a, b, c, d, f1, f2, f3, f4, s1, s2, s3, m1, m2, m3,
      h1, h2, h3, h4, shape, metadata, restored, allowed,
      _ctx1, _ctx2, _ctx3, _ctx4, _memo1, _memo2, _memo3, _memo4,
      _g1, _g2, _g3, _g4, floor1, floor2, floor3, _floor4⟩ :=
    try_success_clauses_reserved rs e g args rets ok err code pnc other head ah incoming outgoing
      sc pre post m m' names start visit.entryFloor visit.run
  let child := ClauseSpine.next
    (list_spine_of_run _ _ _ _ _ _ _ _ _ _ _ _ _ visit.entryFloor h1)
    (.next (list_spine_of_run _ _ _ _ _ _ _ _ _ _ _ _ _ floor1 h2)
      (.next (list_spine_of_run _ _ _ _ _ _ _ _ _ _ _ _ _ floor2 h3)
        (.next (list_spine_of_run _ _ _ _ _ _ _ _ _ _ _ _ _ floor3 h4) .nil)))
  have outer := seen.incoming_world
  have held : ∀ k x, selected k (if incoming.inLoop then ({} : LoopFlags) else incoming) = some x →
      ReservedOrigin fl before.2 names x := by
    intro k x kept
    cases mode : incoming.inLoop with
    | false => exact outer.2.2.2.2 k x (by simpa only [mode, Bool.false_eq_true, ↓reduceIte] using kept)
    | true => cases k <;> simp [mode, selected] at kept
  refine ⟨visit.run, ok', err', pnc', other', f4, shape, metadata, restored, allowed, child, ?_⟩
  intro s out kinds f f' st st' hm hm' headR nested
  have wi := nested.incoming_world
  have wo := nested.outgoing_world
  exact ⟨wi.1.trans outer.1, wi.2.1.trans outer.2.1, Nat.le_trans outer.2.2.1 wi.2.2.1,
    wi.2.2.2.1, fun k x kept => origin_lift held outer.2.2.1 (wi.2.2.2.2 k x kept),
    wo.1.trans outer.1, wo.2.1.trans outer.2.1, Nat.le_trans outer.2.2.1 wo.2.2.1,
    wo.2.2.2.1, fun k x kept => origin_lift held outer.2.2.1 (wo.2.2.2.2 k x kept)⟩

/-- A reached successful clause loop expands its actual direct or rewritten
body, attributing every reached child guard to the clause sequence input. -/
theorem ClauseHeadVisit.loop_body_spine [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {bodies outputs : List (List RawStmt)}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {s head : RawStmt} {ah : List Abrupt} {incoming outgoing : LoopFlags}
    {pre post : ECtx × Nat} {m m' : CallMemo}
    (shape : (s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..) = true)
    {receipt : ClauseSpine rs sc names start bodies fl before memo outputs final after cache}
    {visit : SpineHead rs sc names start s head ah incoming outgoing pre post m m'}
    (seen : ClauseHeadVisit receipt visit) :
    let target := if LowerKernel.loopGuard s then LowerKernel.loopRewrite s else s
    ((((lowerLoop rs target).run incoming).run sc).run pre).run m =
      .ok ((((head, ah), outgoing), post), m') ∧
    ∃ body kinds flags st bodyMemo,
      st.1 = pre.1 ∧ bodyMemo = m ∧ pre.2 ≤ st.2 ∧
      ∃ child : ListSpine rs sc names start (LowerKernel.loopBody target)
          (entry incoming) pre m body kinds flags st bodyMemo,
        ∀ xs, GuardVisit child xs → ∀ x ∈ xs, ReservedOrigin fl before.2 names x := by
  induction seen with
  | here prefixR tail seen => exact seen.loop_body_spine shape
  | next prefixR seen ih =>
    obtain ⟨actual, body, kinds, flags, st, bodyMemo, ctx, threaded, grows, child, origins⟩ := ih shape
    obtain ⟨_ctx, grow, _cache⟩ := LoopCounter.lowerList_preserves_flags _ _ _ _ _ _ _ _ _ _ _ prefixR.run
    have slots := Origins.lowerList_slot_origins_v2 _ _ _ _ _ _ _ _ _ _ _
      names start prefixR.entry_floor prefixR.run
    refine ⟨actual, body, kinds, flags, st, bodyMemo, ctx, threaded, grows, child, ?_⟩
    intro xs reached x member
    exact origin_lift slots grow (origins xs reached x member)

/-- Actual try success and an actually reached clause-loop head expose its body
and guard origins at the original parent caller, including reset/restoration. -/
theorem HeadVisit.try_clause_loop_body [FreshNames] {rs : Option (List String)} {sc : ElabScope}
    {names : List String} {start : Nat} {input output : List RawStmt} {ab : List Abrupt}
    {fl final : LoopFlags} {before after : ECtx × Nat} {memo cache : CallMemo}
    {e : RawExpr} {g : String} {args : List RawExpr} {rets : List (RawTy × String)}
    {ok err : List RawStmt} {code : Option String} {pnc other : List RawStmt}
    {head : RawStmt} {ah : List Abrupt} {incoming outgoing : LoopFlags}
    {pre post : ECtx × Nat} {m m' : CallMemo}
    {receipt : ListSpine rs sc names start input fl before memo output ab final after cache}
    {visit : SpineHead rs sc names start (.tryCall e g args rets ok err code pnc other)
      head ah incoming outgoing pre post m m'} (seen : HeadVisit receipt visit) :
    ((((lowerStmt rs (.tryCall e g args rets ok err code pnc other)).run incoming).run sc).run pre).run m =
      .ok ((((head, ah), outgoing), post), m') ∧
    ∃ ok' err' pnc' other' flags,
      head = RawStmt.tryCall e g args rets ok' err' code pnc' other' ∧ ah = [] ∧
      outgoing = (if incoming.inLoop then incoming else flags) ∧
      (incoming.inLoop = true → (RawStmt.tryCall e g args rets ok err code pnc other).hasJump = false) ∧
      ∃ child : ClauseSpine rs sc names start [ok, err, pnc, other]
          (if incoming.inLoop then ({} : LoopFlags) else incoming) pre m
          [ok', err', pnc', other'] flags post m',
        ∀ {s out kinds f f' st st' hm hm'}
          (_shape : (s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..) = true)
          {headR : SpineHead rs sc names start s out kinds f f' st st' hm hm'}
          (_nested : ClauseHeadVisit child headR),
          let target := if LowerKernel.loopGuard s then LowerKernel.loopRewrite s else s
          ((((lowerLoop rs target).run f).run sc).run st).run hm =
            .ok ((((out, kinds), f'), st'), hm') ∧
          ∃ body bodyKinds bodyFlags bodyState bodyMemo,
            bodyState.1 = st.1 ∧ bodyMemo = hm ∧ st.2 ≤ bodyState.2 ∧
            ∃ expanded : ListSpine rs sc names start (LowerKernel.loopBody target)
                (entry f) st hm body bodyKinds bodyFlags bodyState bodyMemo,
              ∀ xs, GuardVisit expanded xs → ∀ x ∈ xs, ReservedOrigin fl before.2 names x := by
  obtain ⟨actual, ok', err', pnc', other', flags, headShape, metadata, restored, allowed, child, _worlds⟩ :=
    seen.try_clause_spines
  have outer := seen.incoming_world
  have held : ∀ k x, selected k (if incoming.inLoop then ({} : LoopFlags) else incoming) = some x →
      ReservedOrigin fl before.2 names x := by
    intro k x kept
    cases mode : incoming.inLoop with
    | false => exact outer.2.2.2.2 k x (by simpa only [mode, Bool.false_eq_true, ↓reduceIte] using kept)
    | true => cases k <;> simp [mode, selected] at kept
  refine ⟨actual, ok', err', pnc', other', flags, headShape, metadata, restored, allowed, child, ?_⟩
  intro s out kinds f f' st st' hm hm' shape headR nested
  obtain ⟨loopRun, body, bodyKinds, bodyFlags, bodyState, bodyMemo, ctx, threaded, grows, expanded, origins⟩ :=
    nested.loop_body_spine shape
  refine ⟨loopRun, body, bodyKinds, bodyFlags, bodyState, bodyMemo, ctx, threaded, grows, expanded, ?_⟩
  intro xs reached x member
  exact origin_lift held outer.2.2.1 (origins xs reached x member)

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites
