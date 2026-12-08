import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Receipts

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

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites
