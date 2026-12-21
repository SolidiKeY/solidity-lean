import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Receipts

namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Origins

open Solidity.LowerKernel

private def Held (P : String → Prop) (fl : LoopFlags) : Prop :=
  ∀ k x, selected k fl = some x → P x

private def Track (P : String → Prop) (floor : Nat) {α : Type} (x : LowerM α) : Prop :=
  ∀ fl scope before memo value final after cache,
    Held P fl → floor ≤ before.2 →
    ((((x.run fl).run scope).run before).run memo) = .ok (((value, final), after), cache) → Held P final

private def Grows {α : Type} (x : LowerM α) : Prop :=
  ∀ fl scope before memo value final after cache,
    ((((x.run fl).run scope).run before).run memo) = .ok (((value, final), after), cache) → before.2 ≤ after.2

private theorem held_entry {P : String → Prop} (outer : LoopFlags) (h : Held P outer) :
    Held P (entry outer) := by
  cases mode : outer.inLoop <;> intro k x held <;> cases k <;>
    simp only [entry, mode, selected] at held <;>
    first | exact h .ret x held | cases held

private theorem held_restore {P : String → Prop} (outer fl : LoopFlags)
    (ho : Held P outer) (hf : Held P fl) :
    Held P { outer with ret := if !outer.inLoop then outer.ret else fl.ret } := by
  cases mode : outer.inLoop <;> intro k x held <;> cases k <;>
    simp only [selected, Bool.not_false, Bool.not_true, ↓reduceIte] at held <;>
    first | exact ho .brk x held | exact ho .cnt x held | exact ho .ret x held | exact hf .ret x held

private theorem track_pure {P : String → Prop} {floor : Nat} {α : Type} (a : α) :
    Track P floor (pure a : LowerM α) := by
  intro fl scope before memo value final after cache held bound run
  cases run
  exact held

private theorem track_throw {P : String → Prop} {floor : Nat} {α : Type} (why : String) :
    Track P floor (throw why : LowerM α) := by
  intro fl scope before memo value final after cache held bound run
  cases run

private theorem track_throw_bind {P : String → Prop} {floor : Nat} {α β : Type}
    (why : String) (f : α → LowerM β) : Track P floor ((throw why : LowerM α) >>= f) := by
  intro fl scope before memo value final after cache held bound run
  cases run

private theorem track_get_bind {P : String → Prop} {floor : Nat} {α : Type}
    (f : LoopFlags → LowerM α) (hf : ∀ fl, Held P fl → Track P floor (f fl)) :
    Track P floor (get >>= f) := by
  intro fl scope before memo value final after cache held bound run
  exact hf fl held fl scope before memo value final after cache held bound run

private theorem track_set_bind {P : String → Prop} {floor : Nat} {α : Type}
    (fl : LoopFlags) (held : Held P fl) (f : PUnit → LowerM α)
    (hf : Track P floor (f PUnit.unit)) : Track P floor (set fl >>= f) := by
  intro old scope before memo value final after cache oldHeld bound run
  exact hf fl scope before memo value final after cache held bound run

private theorem track_bind {P : String → Prop} {floor : Nat} {α β : Type}
    {x : LowerM α} {f : α → LowerM β} (hx : Track P floor x) (grow : Grows x)
    (hf : ∀ a, Track P floor (f a)) : Track P floor (x >>= f) := by
  intro fl scope before memo value final after cache held bound run
  obtain ⟨a, mid, st, m, child, finish⟩ :=
    (run_bind_success_iff x f fl final scope before after memo cache value).mp run
  exact hf a mid scope st m value final after cache
    (hx fl scope before memo a mid st m held bound child)
    (Nat.le_trans bound (grow fl scope before memo a mid st m child)) finish

private theorem track_capture_bind {P : String → Prop} {floor : Nat} {α : Type}
    (base : String) (f : Var → LowerM α) (hf : ∀ v, Track P floor (f v)) :
    Track P floor ((show LowerM Var from freshCapture base) >>= f) := by
  intro fl scope before memo value final after cache held bound run
  rcases before with ⟨locals, counter⟩
  rw [run_bind_ok _ _ fl fl scope (locals, counter) (locals, counter + 1)
    memo memo (.fresh base counter) rfl] at run
  exact hf (.fresh base counter) fl scope (locals, counter + 1) memo value final after cache
    held (Nat.le_trans bound (Nat.le_succ _)) run

private theorem track_lift_bind {P : String → Prop} {floor : Nat} {α β : Type}
    (x : Except String α) (f : α → LowerM β) (hf : ∀ a, Track P floor (f a)) :
    Track P floor ((show LowerM α from liftM (ElabM.lift x)) >>= f) := by
  cases x with
  | error why => exact track_throw why
  | ok a => exact hf a

private theorem track_flag_bind [FreshNames] {P : String → Prop} {floor : Nat} {α : Type}
    (fresh : ∀ k n, floor ≤ n → P (FreshNames.name (base k) n))
    (k : Abrupt) (f : String → LowerM α) (hf : ∀ x, Track P floor (f x)) :
    Track P floor (LoopFlags.flag k >>= f) := by
  intro fl scope before memo value final after cache held bound run
  rcases before with ⟨locals, counter⟩
  rcases step : selectStep k fl counter with ⟨x, next, n⟩
  have visit := selectStep_invariant P k fl counter held (fresh k counter bound)
  have flag := flag_selectStep k fl scope locals counter memo
  simp only [step] at visit flag
  rw [run_bind_ok _ _ fl next scope _ _ memo memo x flag] at run
  exact hf x next scope (locals, n) memo value final after cache visit.2.2
    (Nat.le_trans bound visit.1) run

private theorem track_guard_bind [FreshNames] {P : String → Prop} {floor : Nat} {α : Type}
    (fresh : ∀ k n, floor ≤ n → P (FreshNames.name (base k) n))
    (ks : List Abrupt) (cond : Option RawExpr) (f : RawExpr → LowerM α)
    (hf : ∀ g, Track P floor (f g)) : Track P floor (notAny ks cond >>= f) := by
  intro fl scope before memo value final after cache held bound run
  rcases before with ⟨locals, counter⟩
  rcases order : orderedNames ks fl counter with ⟨xs, next, n⟩
  have invariant := orderedNames_invariant ks fl counter P held
    (fun k i grows => fresh k i (Nat.le_trans bound grows))
  simp only [order] at invariant
  obtain ⟨g, guardRun⟩ : ∃ g, ((((notAny ks cond).run fl).run scope).run
      (locals, counter)).run memo = .ok (((g, next), (locals, n)), memo) := by
    cases cond with
    | none => exact ⟨_, by simpa only [order] using notAny_ordered_bare ks fl scope locals counter memo⟩
    | some c => exact ⟨_, by simpa only [order] using
        notAny_ordered_condition ks fl c scope locals counter memo⟩
  rw [run_bind_ok _ _ fl next scope _ _ memo memo g guardRun] at run
  exact hf g next scope (locals, n) memo value final after cache invariant.2.2
    (Nat.le_trans bound invariant.1) run

private theorem track_outside [FreshNames] {P : String → Prop} {floor : Nat} {α : Type}
    (x : LowerM α) : Track P floor (LowerM.outside x) := by
  intro fl scope before memo value final after cache held bound run
  rcases before with ⟨locals, counter⟩
  rw [outside_run] at run
  cases child : ((((x.run {}).run scope).run (locals, counter)).run memo) with
  | error why => simp only [child, Except.map] at run; cases run
  | ok receipt =>
    rcases receipt with ⟨⟨⟨a, flags⟩, st⟩, m⟩
    simp only [child, Except.map] at run
    cases run
    exact held

attribute [local irreducible] Track

set_option hygiene false in
scoped macro "origin_step" : tactic => `(tactic|
  first
    | assumption
    | rw [pure_bind]
    | rw [bind_pure]
    | rw [bind_assoc]
    | with_reducible apply pureCall
    | with_reducible apply throwCall
    | with_reducible apply throwBindCall
    | (with_reducible apply getCall; intro outer outerHeld)
    | with_reducible apply captureCall
    | with_reducible apply liftCall
    | with_reducible apply flagCall fresh
    | with_reducible apply guardCall fresh
    | with_reducible apply outsideCall
    | with_reducible apply hL
    | with_reducible apply hS
    | with_reducible apply hP
    | with_reducible apply track_bind h g
    | with_reducible apply track_bind (hL _ _) (gL _ _)
    | with_reducible apply track_bind (hS _ _) (gS _ _)
    | split
    | dsimp only
    | (intro a; rcases a with ⟨_, _⟩; dsimp only)
    | intro _)
scoped macro "origin_steps" : tactic => `(tactic| repeat' origin_step)
scoped macro "origin_tail" next:ident : tactic =>
  `(tactic| repeat' first | with_reducible apply $next | origin_step)

private theorem track_loopFinish [FreshNames] (P : String → Prop) (floor : Nat)
    (fresh : ∀ k n, floor ≤ n → P (FreshNames.name (base k) n))
    (spec : RawLoopSpec) (c : RawExpr) (init upd : List RawStmt) (isDo : Bool)
    {x : LowerM (List RawStmt × List Abrupt)} (h : Track P floor x) (g : Grows x) :
    Track P floor (loopFinish spec c init upd isDo x) := by
  let pureCall := @track_pure P floor
  let getCall := @track_get_bind P floor
  let setCall := @track_set_bind P floor
  let captureCall := @track_capture_bind P floor
  let guardCall := @track_guard_bind _ P floor
  unfold loopFinish
  with_reducible apply getCall
  intro outer outerHeld
  with_reducible apply setCall
  · exact held_entry outer outerHeld
  with_reducible apply track_bind h g
  intro out
  split
  extract_lets exits before iter cond heads returns ab' afterUpdate afterContinue afterFirst
  have safeUpdate : ∀ a b c d y, Track P floor (afterUpdate a b c d y) := by
    intro a b c d y
    simp -zeta only [afterUpdate]
    extract_lets afterExitGuard
    have safeExitGuard : ∀ a b c y, Track P floor (afterExitGuard a b c y) := by
      intro a b c y
      simp -zeta only [afterExitGuard]
      with_reducible apply getCall
      intro fl flHeld
      extract_lets retX afterReturnHead afterBreakHead
      have safeReturnHead : ∀ a b y, Track P floor (afterReturnHead a b y) := by
        intro a b y
        simp -zeta only [afterReturnHead]
        extract_lets spec' w afterState afterResult
        have safeState : ∀ a y, Track P floor (afterState a y) := by
          intro a y
          simp -zeta only [afterState]
          with_reducible apply setCall
          · exact held_restore outer fl outerHeld flHeld
          extract_lets afterReturn afterPlain
          have safeReturn : ∀ y, Track P floor (afterReturn y) := by
            intro y
            exact track_pure _
          clear_value afterReturn
          have safePlain : ∀ y, Track P floor (afterPlain y) := by
            intro y
            simp -zeta only [afterPlain]
            origin_tail safeReturn
          clear_value afterPlain
          origin_tail safePlain
        clear_value afterState
        have safeResult : ∀ a y, Track P floor (afterResult a y) := by
          intro a y
          simp -zeta only [afterResult]
          origin_tail safeState
        clear_value afterResult
        origin_tail safeResult
      clear_value afterReturnHead
      have safeBreakHead : ∀ a b y, Track P floor (afterBreakHead a b y) := by
        intro a b y
        simp -zeta only [afterBreakHead]
        origin_tail safeReturnHead
      clear_value afterBreakHead
      origin_tail safeBreakHead
    clear_value afterExitGuard
    origin_tail safeExitGuard
  clear_value afterUpdate
  have safeContinue : ∀ a b c d y, Track P floor (afterContinue a b c d y) := by
    intro a b c d y
    simp -zeta only [afterContinue]
    origin_tail safeUpdate
  clear_value afterContinue
  have safeFirst : ∀ a b c d y, Track P floor (afterFirst a b c d y) := by
    intro a b c d y
    simp -zeta only [afterFirst]
    origin_tail safeContinue
  clear_value afterFirst
  simp only [before, iter]
  origin_tail safeFirst

private theorem track_steps [FreshNames] (P : String → Prop) (floor : Nat)
    (fresh : ∀ k n, floor ≤ n → P (FreshNames.name (base k) n))
    (L : ListCalls) (S : StmtCalls) (K : StmtCalls)
    (hL : ∀ rs ss, Track P floor (L rs ss)) (gL : ∀ rs ss, Grows (L rs ss))
    (hS : ∀ rs s, Track P floor (S rs s)) (gS : ∀ rs s, Grows (S rs s))
    (hP : ∀ rs s, Track P floor (K rs s)) :
    (∀ rs ss, Track P floor (LowerKernel.listStep L S rs ss)) ∧
    (∀ rs s, Track P floor (LowerKernel.stmtStep L K rs s)) ∧
    (∀ rs s, Track P floor (LowerKernel.loopStep L K rs s)) := by
  let pureCall := @track_pure P floor
  let throwCall := @track_throw P floor
  let throwBindCall := @track_throw_bind P floor
  let getCall := @track_get_bind P floor
  let flagCall := @track_flag_bind _ P floor
  let guardCall := @track_guard_bind _ P floor
  let liftCall := @track_lift_bind P floor
  let outsideCall := @track_outside _ P floor
  refine ⟨?_, ?_, ?_⟩
  · intro rs ss
    cases ss <;> simp only [LowerKernel.listStep] <;> origin_steps
  · intro rs s
    cases s <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside,
      bind_assoc, pure_bind, bind_pure] <;> origin_steps
  · intro rs s
    rw [← factoredStep_eq]
    unfold factoredStep
    generalize loopParts s = parts
    rcases parts with ⟨spec, c, init, upd, body, isDo⟩
    dsimp only
    split
    · simpa only [bind_pure] using hP rs (loopRewrite s)
    · exact track_loopFinish P floor fresh spec c init upd isDo (hL rs body) (gL rs body)

private theorem track_derive [FreshNames] (P : String → Prop) (floor : Nat)
    (fresh : ∀ k n, floor ≤ n → P (FreshNames.name (base k) n)) (depth : Nat) :
    (∀ rs input, Track P floor ((derive depth).list rs input)) ∧
    (∀ rs input, Track P floor ((derive depth).stmt rs input)) ∧
    (∀ rs input, Track P floor ((derive depth).loop rs input)) := by
  induction depth with
  | zero => exact ⟨fun _ _ => track_throw _, fun _ _ => track_throw _, fun _ _ => track_throw _⟩
  | succ depth ih =>
    have bounds := LoopCounter.derive_preserves_flags depth
    have gL : ∀ rs input, Grows ((derive depth).list rs input) :=
      fun rs input fl scope before memo value final after cache run =>
        (bounds.1 rs input fl scope before memo value final after cache run).2.1
    have gS : ∀ rs input, Grows ((derive depth).stmt rs input) :=
      fun rs input fl scope before memo value final after cache run =>
        (bounds.2.1 rs input fl scope before memo value final after cache run).2.1
    exact track_steps P floor fresh _ _ _ ih.1 gL ih.2.1 gS ih.2.2

private theorem reserved_seed [FreshNames] (initial : LoopFlags) (names : List String)
    (start counter : Nat) (reserved : ValuesV2.nextIndex names start ≤ counter) :
    Held (ReservedOrigin initial counter names) initial ∧
      ∀ k n, counter ≤ n → ReservedOrigin initial counter names (FreshNames.name (base k) n) := by
  refine ⟨fun k x held => Or.inl ⟨k, held⟩, ?_⟩
  intro k n bound
  exact Or.inr ⟨k, n, bound, rfl, fresh_disjoint k names start n (Nat.le_trans reserved bound)⟩

/-- Every surviving list flag is an arbitrary incoming spelling or a reserved fresh allocation.
This classifies final selected slots, not discarded flags or names in emitted syntax. -/
theorem lowerList_slot_origins_v2 [FreshNames] (rs : Option (List String))
    (input output : List RawStmt) (ab : List Abrupt) (initial final : LoopFlags)
    (scope : ElabScope) (before after : ECtx × Nat) (memo cache : CallMemo)
    (names : List String) (start : Nat) (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerList rs input).run initial).run scope).run before).run memo =
      .ok ((((output, ab), final), after), cache)) :
    ∀ k x, selected k final = some x → ReservedOrigin initial before.2 names x := by
  obtain ⟨held, fresh⟩ := reserved_seed initial names start before.2 reserved
  have proof := (track_derive _ before.2 fresh (listMeasure input + 1)).1 rs input
  unfold Track at proof
  apply proof initial scope before memo (output, ab) final after cache held (Nat.le_refl _)
  rw [derive_list_eq_lowerList _ rs input (Nat.lt_succ_self _)]
  exact run

/-- The same universal final-slot origin classification for actual statement lowering. -/
theorem lowerStmt_slot_origins_v2 [FreshNames] (rs : Option (List String))
    (input output : RawStmt) (ab : List Abrupt) (initial final : LoopFlags)
    (scope : ElabScope) (before after : ECtx × Nat) (memo cache : CallMemo)
    (names : List String) (start : Nat) (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerStmt rs input).run initial).run scope).run before).run memo =
      .ok ((((output, ab), final), after), cache)) :
    ∀ k x, selected k final = some x → ReservedOrigin initial before.2 names x := by
  obtain ⟨held, fresh⟩ := reserved_seed initial names start before.2 reserved
  have proof := (track_derive _ before.2 fresh (stmtMeasure input + 1)).2.1 rs input
  unfold Track at proof
  apply proof initial scope before memo (output, ab) final after cache held (Nat.le_refl _)
  rw [derive_stmt_eq_lowerStmt _ rs input (Nat.lt_succ_self _)]
  exact run

/-- Loop entry, nested return sharing and restoration preserve the concrete origin classification. -/
theorem lowerLoop_slot_origins_v2 [FreshNames] (rs : Option (List String))
    (input output : RawStmt) (ab : List Abrupt) (initial final : LoopFlags)
    (scope : ElabScope) (before after : ECtx × Nat) (memo cache : CallMemo)
    (names : List String) (start : Nat) (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerLoop rs input).run initial).run scope).run before).run memo =
      .ok ((((output, ab), final), after), cache)) :
    ∀ k x, selected k final = some x → ReservedOrigin initial before.2 names x := by
  obtain ⟨held, fresh⟩ := reserved_seed initial names start before.2 reserved
  have proof := (track_derive _ before.2 fresh (loopMeasure input + 1)).2.2 rs input
  unfold Track at proof
  apply proof initial scope before memo (output, ab) final after cache held (Nat.le_refl _)
  rw [derive_loop_eq_lowerLoop _ rs input (Nat.lt_succ_self _)]
  exact run

/-- Ordered guard names after an actual list are attributed to the original caller,
including names inherited from allocations anywhere in that list. -/
theorem guard_after_list_slot_origins_v2 [FreshNames] (rs : Option (List String))
    (input output : List RawStmt) (ab ks : List Abrupt) (initial mid : LoopFlags)
    (scope : ElabScope) (before st : ECtx × Nat) (memo cache : CallMemo)
    (names : List String) (start : Nat) (reserved : ValuesV2.nextIndex names start ≤ before.2)
    (run : ((((lowerList rs input).run initial).run scope).run before).run memo =
      .ok ((((output, ab), mid), st), cache)) :
    let (xs, final, _) := orderedNames ks mid st.2
    (∀ x ∈ xs, ReservedOrigin initial before.2 names x) ∧
      ∀ k x, selected k final = some x → ReservedOrigin initial before.2 names x := by
  have held := lowerList_slot_origins_v2 rs input output ab initial mid scope before st
    memo cache names start reserved run
  have grow := (LoopCounter.lowerList_preserves_flags rs input output ab initial mid scope
    before st memo cache run).2.1
  have invariant := orderedNames_invariant ks mid st.2 (ReservedOrigin initial before.2 names)
    held (fun k n bound => Or.inr ⟨k, n, Nat.le_trans grow bound, rfl,
      fresh_disjoint k names start n (Nat.le_trans reserved (Nat.le_trans grow bound))⟩)
  rcases order : orderedNames ks mid st.2 with ⟨xs, final, n⟩
  simp only [order] at invariant ⊢
  exact invariant.2

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Origins
