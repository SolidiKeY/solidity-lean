import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.Receipts

/-! Cached loop-flag provenance for the standalone raw loop lowerer: the finite
lowerer induction carries the cache bound through every constructor, nested loop
entry, return sharing, restoration and `try` isolation. Only brk/cnt/ret slots are
bounded: `first` names and other names in emitted syntax are not traced. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopProvenance

open Solidity.LowerKernel
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- From any counter at or above `lo`, a successful run keeps locals and memo,
never lowers the counter and keeps the cache inside `[floor, counter)`. -/
private def Tr [FreshNames] (floor lo : Nat) {α : Type} (x : LowerM α) : Prop :=
  ∀ fl scope locals counter memo value final after cache,
    lo ≤ counter → CacheBetween floor counter fl →
    ((((x.run fl).run scope).run (locals, counter)).run memo) = .ok (((value, final), after), cache) →
    after.1 = locals ∧ cache = memo ∧ counter ≤ after.2 ∧ CacheBetween floor after.2 final

private theorem tr_pure [FreshNames] {floor lo : Nat} {α : Type} (a : α) :
    Tr floor lo (pure a : LowerM α) := by
  intro fl scope locals counter memo value final after cache bound held run
  cases run
  exact ⟨rfl, rfl, Nat.le_refl _, held⟩

private theorem tr_throw [FreshNames] {floor lo : Nat} {α : Type} (why : String) :
    Tr floor lo (throw why : LowerM α) := by
  intro fl scope locals counter memo value final after cache bound held run
  cases run

private theorem tr_throw_bind [FreshNames] {floor lo : Nat} {α β : Type}
    (why : String) (f : α → LowerM β) : Tr floor lo ((throw why : LowerM α) >>= f) := by
  intro fl scope locals counter memo value final after cache bound held run
  cases run

private theorem tr_bind [FreshNames] {floor lo : Nat} {α β : Type} {x : LowerM α}
    {f : α → LowerM β} (hx : Tr floor lo x) (hf : ∀ a, Tr floor lo (f a)) :
    Tr floor lo (x >>= f) := by
  intro fl scope locals counter memo value final after cache bound held run
  obtain ⟨a, mid, st, m, child, finish⟩ :=
    (run_bind_success_iff x f fl final scope (locals, counter) after memo cache value).mp run
  rcases st with ⟨locals1, c1⟩
  obtain ⟨h1, h2, h3, h4⟩ := hx fl scope locals counter memo a mid _ m bound held child
  dsimp only at h1 h3 h4
  subst h1 h2
  obtain ⟨g1, g2, g3, g4⟩ := hf a mid scope _ c1 _ value final after cache
    (Nat.le_trans bound h3) h4 finish
  exact ⟨g1, g2, Nat.le_trans h3 g3, g4⟩

private theorem tr_get_bind [FreshNames] {floor lo : Nat} {α : Type}
    (f : LoopFlags → LowerM α) (hf : ∀ fl, Tr floor lo (f fl)) : Tr floor lo (get >>= f) := by
  intro fl scope locals counter memo value final after cache bound held run
  exact hf fl fl scope locals counter memo value final after cache bound held run

/-- Reading the flags also records their bound at the reading counter. -/
private theorem tr_get_know [FreshNames] {floor lo : Nat} {α : Type} (f : LoopFlags → LowerM α)
    (hf : ∀ lo', lo ≤ lo' → ∀ fl, CacheBetween floor lo' fl → Tr floor lo' (f fl)) :
    Tr floor lo (get >>= f) := by
  intro fl scope locals counter memo value final after cache bound held run
  exact hf counter bound fl held fl scope locals counter memo value final after cache
    (Nat.le_refl _) held run

private theorem tr_set_bind [FreshNames] {floor lo : Nat} {α : Type}
    (fl : LoopFlags) (held : CacheBetween floor lo fl) (f : PUnit → LowerM α)
    (hf : Tr floor lo (f PUnit.unit)) : Tr floor lo (set fl >>= f) := by
  intro old scope locals counter memo value final after cache bound oldHeld run
  exact hf fl scope locals counter memo value final after cache bound (held.mono bound) run

/-- The `first` capture, the only capture the walk meets, only advances the counter. -/
private theorem tr_capture_bind [FreshNames] {floor lo : Nat} {α : Type}
    (f : Var → LowerM α) (hf : ∀ v, Tr floor lo (f v)) :
    Tr floor lo ((show LowerM Var from freshCapture "first") >>= f) := by
  intro fl scope locals counter memo value final after cache bound held run
  rw [run_bind_ok _ _ fl fl scope (locals, counter) (locals, counter + 1)
    memo memo (.fresh "first" counter) rfl] at run
  obtain ⟨g1, g2, g3, g4⟩ := hf _ fl scope locals (counter + 1) memo value final after cache
    (Nat.le_succ_of_le bound) (held.mono (Nat.le_succ _)) run
  exact ⟨g1, g2, Nat.le_trans (Nat.le_succ _) g3, g4⟩

private theorem tr_lift_bind [FreshNames] {floor lo : Nat} {α β : Type}
    (x : Except String α) (f : α → LowerM β) (hf : ∀ a, Tr floor lo (f a)) :
    Tr floor lo ((show LowerM α from liftM (ElabM.lift x)) >>= f) := by
  cases x with
  | error why => exact tr_throw why
  | ok a => exact hf a

/-- The real abrupt-flag site, reusing or allocating. -/
private theorem tr_flag [FreshNames] {floor lo : Nat} (k : Abrupt) :
    Tr floor lo (LoopFlags.flag k) := by
  intro fl scope locals counter memo value final after cache bound held run
  rcases after with ⟨locals', stop⟩
  have cached := (flag_cache_between floor counter k fl final scope locals locals' memo cache
    value stop held run).1
  rcases fl with ⟨b, c, r, inside⟩
  cases k <;> cases b <;> cases c <;> cases r <;> cases run <;>
    exact ⟨rfl, rfl, by first | exact Nat.le_refl _ | exact Nat.le_succ _, cached⟩

private theorem tr_flags [FreshNames] {floor lo : Nat} (kinds : List Abrupt) :
    Tr floor lo (kinds.mapM fun k => do pure (RawExpr.unop .not (.name (← LoopFlags.flag k)))) := by
  induction kinds with
  | nil => exact tr_pure _
  | cons k ks ih =>
    rw [List.mapM_cons]
    exact tr_bind (tr_bind (tr_flag k) fun _ => tr_pure _) fun _ => tr_bind ih fun _ => tr_pure _

private theorem tr_guard_bind [FreshNames] {floor lo : Nat} {α : Type}
    (ks : List Abrupt) (cond : Option RawExpr) (f : RawExpr → LowerM α)
    (hf : ∀ g, Tr floor lo (f g)) : Tr floor lo (notAny ks cond >>= f) := by
  refine tr_bind ?_ hf
  unfold notAny
  refine tr_bind (tr_flags ks) ?_
  intro names
  split <;> exact tr_pure _

/-- Isolation runs from an empty cache and restores the caller's cache. -/
private theorem tr_outside [FreshNames] {floor lo : Nat} {α : Type} (x : LowerM α)
    (hx : Tr floor lo x) : Tr floor lo (LowerM.outside x) := by
  intro fl scope locals counter memo value final after cache bound held run
  rw [outside_run] at run
  cases child : ((((x.run {}).run scope).run (locals, counter)).run memo) with
  | error why => simp only [child, Except.map] at run; cases run
  | ok receipt =>
    rcases receipt with ⟨⟨⟨a, flags⟩, st⟩, m⟩
    simp only [child, Except.map] at run
    obtain ⟨g1, g2, g3, _⟩ := hx {} scope locals counter memo a flags st m bound
      ⟨held.1, trivial, trivial, trivial⟩ child
    cases run
    exact ⟨g1, g2, g3, held.mono g3⟩

private theorem restore_between [FreshNames] {floor n : Nat} (outer fl : LoopFlags)
    (ho : CacheBetween floor n outer) (hf : CacheBetween floor n fl) :
    CacheBetween floor n { outer with ret := if !outer.inLoop then outer.ret else fl.ret } := by
  refine ⟨ho.1, ho.2.1, ho.2.2.1, ?_⟩
  dsimp only
  split
  · exact ho.2.2.2
  · exact hf.2.2.2

attribute [local irreducible] Tr

set_option hygiene false in
scoped macro "cache_step" : tactic => `(tactic|
  first
    | assumption
    | rw [pure_bind]
    | rw [bind_pure]
    | rw [bind_assoc]
    | with_reducible apply tr_pure
    | with_reducible apply tr_throw
    | with_reducible apply tr_throw_bind
    | (with_reducible apply tr_get_bind; intro outer)
    | with_reducible apply tr_capture_bind
    | with_reducible apply tr_lift_bind
    | with_reducible apply tr_bind (tr_flag _)
    | with_reducible apply tr_guard_bind
    | with_reducible apply tr_outside
    | with_reducible apply hL
    | with_reducible apply hS
    | with_reducible apply hP
    | with_reducible apply tr_bind (h _)
    | with_reducible apply tr_bind (hL _ _)
    | with_reducible apply tr_bind (hS _ _)
    | split
    | dsimp only
    | (intro a; rcases a with ⟨_, _⟩; dsimp only)
    | intro _)
scoped macro "cache_steps" : tactic => `(tactic| repeat' cache_step)
scoped macro "cache_tail" next:ident : tactic =>
  `(tactic| repeat' first | with_reducible apply $next | cache_step)

private theorem tr_loopFinish [FreshNames] (floor : Nat)
    (spec : RawLoopSpec) (c : RawExpr) (init upd : List RawStmt) (isDo : Bool)
    {x : LowerM (List RawStmt × List Abrupt)} (h : ∀ lo, Tr floor lo x) (lo : Nat) :
    Tr floor lo (loopFinish spec c init upd isDo x) := by
  unfold loopFinish
  with_reducible apply tr_get_know
  intro lo1 _ outer outerHeld
  with_reducible apply tr_set_bind
  · exact outerHeld.loopEntry
  with_reducible apply tr_bind (h lo1)
  intro out
  split
  extract_lets exits before iter cond heads returns ab' afterUpdate afterContinue afterFirst
  have safeUpdate : ∀ a b c d y, Tr floor lo1 (afterUpdate a b c d y) := by
    intro a b c d y
    simp -zeta only [afterUpdate]
    extract_lets afterExitGuard
    have safeExitGuard : ∀ a b c y, Tr floor lo1 (afterExitGuard a b c y) := by
      intro a b c y
      simp -zeta only [afterExitGuard]
      with_reducible apply tr_get_know
      intro lo2 le2 fl flHeld
      extract_lets retX afterReturnHead afterBreakHead
      have safeReturnHead : ∀ a b y, Tr floor lo2 (afterReturnHead a b y) := by
        intro a b y
        simp -zeta only [afterReturnHead]
        extract_lets spec' w afterState afterResult
        have safeState : ∀ a y, Tr floor lo2 (afterState a y) := by
          intro a y
          simp -zeta only [afterState]
          with_reducible apply tr_set_bind
          · exact restore_between outer fl (outerHeld.mono le2) flHeld
          extract_lets afterReturn afterPlain
          have safeReturn : ∀ y, Tr floor lo2 (afterReturn y) := by
            intro y
            exact tr_pure _
          clear_value afterReturn
          have safePlain : ∀ y, Tr floor lo2 (afterPlain y) := by
            intro y
            simp -zeta only [afterPlain]
            cache_tail safeReturn
          clear_value afterPlain
          cache_tail safePlain
        clear_value afterState
        have safeResult : ∀ a y, Tr floor lo2 (afterResult a y) := by
          intro a y
          simp -zeta only [afterResult]
          cache_tail safeState
        clear_value afterResult
        cache_tail safeResult
      clear_value afterReturnHead
      have safeBreakHead : ∀ a b y, Tr floor lo2 (afterBreakHead a b y) := by
        intro a b y
        simp -zeta only [afterBreakHead]
        cache_tail safeReturnHead
      clear_value afterBreakHead
      cache_tail safeBreakHead
    clear_value afterExitGuard
    cache_tail safeExitGuard
  clear_value afterUpdate
  have safeContinue : ∀ a b c d y, Tr floor lo1 (afterContinue a b c d y) := by
    intro a b c d y
    simp -zeta only [afterContinue]
    cache_tail safeUpdate
  clear_value afterContinue
  have safeFirst : ∀ a b c d y, Tr floor lo1 (afterFirst a b c d y) := by
    intro a b c d y
    simp -zeta only [afterFirst]
    cache_tail safeContinue
  clear_value afterFirst
  simp only [before, iter]
  cache_tail safeFirst

private theorem tr_derive [FreshNames] (floor : Nat) (depth : Nat) :
    (∀ lo rs input, Tr floor lo ((derive depth).list rs input)) ∧
    (∀ lo rs input, Tr floor lo ((derive depth).stmt rs input)) ∧
    (∀ lo rs input, Tr floor lo ((derive depth).loop rs input)) := by
  induction depth with
  | zero => exact ⟨fun _ _ _ => tr_throw _, fun _ _ _ => tr_throw _, fun _ _ _ => tr_throw _⟩
  | succ depth ih =>
    obtain ⟨listCalls, stmtCalls, loopCalls⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro lo rs ss
      have hL := listCalls lo
      have hS := stmtCalls lo
      change Tr floor lo (LowerKernel.listStep _ _ rs ss)
      cases ss <;> simp only [LowerKernel.listStep] <;> cache_steps
    · intro lo rs s
      have hL := listCalls lo
      have hP := loopCalls lo
      change Tr floor lo (LowerKernel.stmtStep _ _ rs s)
      cases s <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside,
        bind_assoc, pure_bind, bind_pure] <;> cache_steps
    · intro lo rs s
      change Tr floor lo (LowerKernel.loopStep _ _ rs s)
      rw [← factoredStep_eq]
      unfold factoredStep
      generalize loopParts s = parts
      rcases parts with ⟨spec, c, init, upd, body, isDo⟩
      dsimp only
      split
      · simpa only [bind_pure] using loopCalls lo rs (loopRewrite s)
      · exact tr_loopFinish floor spec c init upd isDo (fun lo' => listCalls lo' rs body) lo

/-- From any cache bounded by `[floor, counter)`, a successful run keeps locals and
memo, never lowers the counter and leaves every cached flag a canonical spelling
of its own base with index in `[floor, final counter)`. -/
def Keeps [FreshNames] (floor : Nat) {α : Type} (x : LowerM α) : Prop :=
  ∀ fl scope locals counter memo value final after cache, CacheBetween floor counter fl →
    ((((x.run fl).run scope).run (locals, counter)).run memo) = .ok (((value, final), after), cache) →
    after.1 = locals ∧ cache = memo ∧ counter ≤ after.2 ∧ CacheBetween floor after.2 final

/-- Actual list lowering keeps cache provenance for all raw constructors, nested
loops and return paths; no input, flag-shape or child-success premise is added. -/
theorem lowerList_cache_between [FreshNames] (floor : Nat) (rs : Option (List String))
    (input : List RawStmt) : Keeps floor (lowerList rs input) := by
  intro fl scope locals counter memo value final after cache held run
  have proof := (tr_derive floor (listMeasure input + 1)).1 counter rs input
  unfold Tr at proof
  rw [derive_list_eq_lowerList _ rs input (Nat.lt_succ_self _)] at proof
  exact proof fl scope locals counter memo value final after cache (Nat.le_refl _) held run

/-- The same cache provenance for actual statement lowering. -/
theorem lowerStmt_cache_between [FreshNames] (floor : Nat) (rs : Option (List String))
    (input : RawStmt) : Keeps floor (lowerStmt rs input) := by
  intro fl scope locals counter memo value final after cache held run
  have proof := (tr_derive floor (stmtMeasure input + 1)).2.1 counter rs input
  unfold Tr at proof
  rw [derive_stmt_eq_lowerStmt _ rs input (Nat.lt_succ_self _)] at proof
  exact proof fl scope locals counter memo value final after cache (Nat.le_refl _) held run

/-- The same for actual loop lowering: entry reset, nested return sharing, restoration. -/
theorem lowerLoop_cache_between [FreshNames] (floor : Nat) (rs : Option (List String))
    (input : RawStmt) : Keeps floor (lowerLoop rs input) := by
  intro fl scope locals counter memo value final after cache held run
  have proof := (tr_derive floor (loopMeasure input + 1)).2.2 counter rs input
  unfold Tr at proof
  rw [derive_loop_eq_lowerLoop _ rs input (Nat.lt_succ_self _)] at proof
  exact proof fl scope locals counter memo value final after cache (Nat.le_refl _) held run

/-- A generated loop-flag identity of any supported base in the interval. -/
def Separated [FreshNames] (names : List String) (base : String) (i : Nat) : Prop :=
  FreshNames.parse (FreshNames.name base i) = some (base, i) ∧
    FreshNames.name base i ∉ names ∧
    ∀ spelling ∈ names, FreshNames.parse spelling ≠ some (base, i)

/-- Every loop-flag base at an index at or above a reserved floor round-trips and
differs from each protected spelling and each protected parsed alias. -/
theorem interval_separated [FreshNames] (names : List String) (start floor i : Nat)
    (base : String) (reserved : ValuesV2.nextIndex names start ≤ floor) (above : floor ≤ i)
    (supported : base ∈ ["first", "brk", "cnt", "ret"]) : Separated names base i := by
  apply atOrAbove_safe names start i base (Nat.le_trans reserved above)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at supported ⊢
  rcases supported with rfl | rfl | rfl | rfl <;> simp

/-- Each cached flag is the canonical spelling of its own base at an index of the
interval, hence separated from the protected names. -/
theorem cache_separated [FreshNames] (names : List String) (start floor stop : Nat)
    (fl : LoopFlags) (reserved : ValuesV2.nextIndex names start ≤ floor)
    (held : CacheBetween floor stop fl) (k : Abrupt) (x : String)
    (slot : selected k fl = some x) :
    ∃ i, floor ≤ i ∧ i < stop ∧ x = FreshNames.name (base k) i ∧ Separated names (base k) i := by
  have between : FlagBetween floor stop (base k) (selected k fl) := by
    cases k
    · exact held.2.1
    · exact held.2.2.1
    · exact held.2.2.2
  rw [slot] at between
  obtain ⟨i, above, below, rfl⟩ := between
  exact ⟨i, above, below, rfl, fresh_disjoint k names start i (Nat.le_trans reserved above)⟩

/-- A real abrupt-flag call from a bounded cache returns a separated identity in
the interval of its final counter, whether it reuses a cached flag or allocates. -/
theorem flag_site_separated [FreshNames] (names : List String) (start floor counter : Nat)
    (k : Abrupt) (fl fl' : LoopFlags) (scope : ElabScope) (locals locals' : ECtx)
    (memo memo' : CallMemo) (name : String) (stop : Nat)
    (reserved : ValuesV2.nextIndex names start ≤ floor) (held : CacheBetween floor counter fl)
    (run : Solidity.LoopFlags.flag k fl scope (locals, counter) memo =
      .ok (((name, fl'), (locals', stop)), memo')) :
    CacheBetween floor stop fl' ∧
      ∃ i, floor ≤ i ∧ i < stop ∧ name = FreshNames.name (base k) i ∧ Separated names (base k) i := by
  obtain ⟨cached, i, above, below, spelled⟩ := flag_cache_between floor counter k fl fl' scope
    locals locals' memo memo' name stop held run
  refine ⟨cached, i, above, below, ?_, fresh_disjoint k names start i (Nat.le_trans reserved above)⟩
  cases k <;> exact spelled

/-- A successful reserved run is the actual empty-cache `lowerList` run at the
reserved floor, keeping caller locals and memo. Interval separation follows from
the floor alone; it does not show which identities the run generated. -/
theorem reserved_run_provenance [FreshNames] (extra : List String) (rs : Option (List String))
    (input output : List RawStmt) (scope : ElabScope) (locals : ECtx) (start : Nat)
    (memo memo' : CallMemo) (after : ECtx × Nat)
    (run : (((lowerWithReservedFlags extra rs input).run scope).run (locals, start)).run memo =
      .ok ((output, after), memo')) :
    let names := protectedNames extra scope locals
    let floor := ValuesV2.nextIndex names start
    ∃ kinds flags,
      ((((lowerList rs input).run {}).run scope).run (locals, floor)).run memo =
        .ok ((((output, kinds), flags), after), memo') ∧
      after.1 = locals ∧ memo' = memo ∧ floor ≤ after.2 ∧ CacheBetween floor after.2 flags ∧
      (∀ k x, selected k flags = some x →
        ∃ i, floor ≤ i ∧ i < after.2 ∧ x = FreshNames.name (base k) i ∧ Separated names (base k) i) ∧
      ∀ base ∈ ["first", "brk", "cnt", "ret"], ∀ i, floor ≤ i → i < after.2 →
        Separated names base i := by
  intro names floor
  obtain ⟨kinds, flags, body, _, _, _⟩ := reserved_entry_receipt extra rs input output scope
    locals start memo memo' after run
  obtain ⟨keptLocals, keptMemo, grows, cached⟩ := lowerList_cache_between floor rs input {} scope
    locals floor memo (output, kinds) flags after memo' ⟨Nat.le_refl _, trivial, trivial, trivial⟩ body
  exact ⟨kinds, flags, body, keptLocals, keptMemo, grows, cached,
    fun k x slot => cache_separated names start floor after.2 flags (Nat.le_refl _) cached k x slot,
    fun base supported i above _ =>
      interval_separated names start floor i base (Nat.le_refl _) above supported⟩

#print axioms lowerStmt_cache_between
#print axioms lowerLoop_cache_between
#print axioms reserved_run_provenance

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopProvenance
