import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopProvenance
import Solidity.Examples.Lowering.Total.BoundaryV2

namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.FlagAliases

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites (selected base)
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopProvenance
open Solidity.Examples.Lowering.Total.BoundaryV2 (caller scope input)

private abbrev lowered := Solidity.Examples.Lowering.Total.BoundaryV2.Reserved.lowered

/-- The actual raw producer skips the incoming caller alias for `first0`. -/
theorem reserved_alias_run :
    (((lowerWithReservedFlags [] none input).run scope).run (caller, 0)).run {} =
      .ok ((lowered, (caller, 2)), {}) := by
  rw [lowerWithReservedFlags_run]
  change (((lowerLoops none input).run scope).run (caller, 1)).run {} = _
  unfold lowerLoops
  rw [lowerList_from_derive]
  rfl

/-- The noncanonical incoming spelling cannot parse to the new flag. -/
theorem callerAliasProtected : FreshNames.parse "first00" ≠ some ("first", 1) := by
  obtain ⟨_, _, safe⟩ := atOrAbove_safe (protectedNames [] scope caller) 0 1 "first"
    (by decide +kernel) (by decide)
  exact safe _ (by decide +kernel)

/-- With the caller alias already protected, the old counter and lowering are unchanged. -/
theorem alreadySafeUsesLegacyCounter :
    (((lowerWithReservedFlags [] none input).run scope).run (caller, 2)).run {} =
      (((lowerLoops none input).run scope).run (caller, 2)).run {} := rfl

/-- The reserved raw producer feeds the successful intrinsic receipt at its
actual outgoing state. The caller binding survives placement. -/
theorem reserved_placed (hk : Solidity.Goals.elabKernelTotal) :
    (do
      let ((raw, st), memo) ← lowerWithReservedFlags [] none input scope (caller, 0) {}
      let ((parts, st'), memo') ← elabStmtsP
        Solidity.Examples.Lowering.Total.BoundaryV2.contract raw scope st memo
      let block ← SProg.chain (ECtx.toNCtx caller).names (ECtx.toNCtx caller).ctx parts
      pure (block, st', memo')) =
    .ok (Solidity.Examples.Lowering.Total.BoundaryV2.Reserved.program, (caller, 2), {}) := by
  have rawRun := reserved_alias_run
  simp only [ReaderT.run, StateT.run] at rawRun
  rw [rawRun]
  simp only [bind, Except.bind]
  rw [Solidity.Examples.Lowering.Total.BoundaryV2.Reserved.elaborated hk]
  dsimp only
  rw [Solidity.Examples.Lowering.Total.BoundaryV2.Reserved.program_placed]
  rfl

/-- Independent control: the input condition is constant, the new and the caller
spellings parse to different identities, and the caller binding is in scope. -/
theorem reserved_identity_control :
    FreshNames.parse "first1" = some ("first", 1) ∧
    FreshNames.parse "first00" = some ("first", 0) ∧
    ("first00", .val .bool) ∈ caller ∧
    input = [.doWhile {} [] (.bool false)] := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- A collision-free caller needs no reservation and still allocates first0. -/
theorem no_collision_control :
    lowerWithReservedFlags [] none input scope ([], 0) {} =
      .ok ((Solidity.Examples.Lowering.Total.BoundaryV2.lowered, ([], 1)), {}) := by
  change lowerLoops none input scope ([], 0) {} = _
  exact doWhile_empty_run none (.bool false) scope [] 0 {}

/-- Run equality cannot identify the allocation site: a different capture
followed by a pure renaming is the same action. A per-site trace therefore has to
be stated over the emitted syntax; that theorem is not proved here. -/
theorem capture_site_erasure :
    (liftM (freshCapture "first") : LowerM Var) =
      (do
        let v ← liftM (freshCapture "brk")
        pure (match v with | .fresh _ i => .fresh "first" i | other => other)) := rfl

/-- Counter reservation alone does not bound an arbitrary cached flag. The
recursive invariant excludes the noncanonical caller spelling from every cache. -/
theorem cached_alias_excluded (stop : Nat) :
    ¬ CacheBetween 1 stop { ret := some "first00", inLoop := true } := by
  rintro ⟨_, _, _, i, _, _, spelled⟩
  have parsed := FreshNames.roundTrip "ret" (by decide) i
  rw [← spelled, show FreshNames.parse "first00" = some ("first", 0) by decide +kernel] at parsed
  exact absurd (congrArg Prod.fst (Option.some.inj parsed))
    (show ("first" : String) ≠ "ret" by decide)

/-- The alias witness at the entry theorem: floor one, the caller spelling protected
and in scope, the actual empty-cache body run; index 1 is separated by the floor. -/
theorem reserved_witness_provenance :
    ValuesV2.nextIndex (protectedNames [] scope caller) 0 = 1 ∧
    "first00" ∈ protectedNames [] scope caller ∧ ("first00", .val .bool) ∈ caller ∧
    Separated (protectedNames [] scope caller) "first" 1 ∧
    ∃ kinds flags, ((((lowerList none input).run {}).run scope).run (caller, 1)).run {} =
      .ok ((((lowered, kinds), flags), (caller, 2)), {}) ∧ CacheBetween 1 2 flags := by
  have floor : ValuesV2.nextIndex (protectedNames [] scope caller) 0 = 1 := by decide +kernel
  have traced := reserved_run_provenance [] none input lowered scope caller 0 {} {} (caller, 2)
    reserved_alias_run
  dsimp only at traced
  rw [floor] at traced
  obtain ⟨kinds, flags, body, _, _, _, cached, _, separated⟩ := traced
  exact ⟨floor, by decide +kernel, by decide +kernel,
    separated "first" (by decide) 1 (Nat.le_refl _) (by decide), kinds, flags, body, cached⟩

/-- Nested loops with a break and a return path under three protected aliases. -/
def nested : List RawStmt :=
  [.doWhile {} [.doWhile {} [.ite (.bool false) [.brk] [.ret none]] (.bool false)] (.bool true)]

/-- The actual reserved nested run starts above `first00`, `ret02` and `brk0003`,
retains the caller context, ends at counter 8 and declares `first7` and `ret5`. -/
theorem nested_return_control :
    ValuesV2.nextIndex (protectedNames ["ret02", "brk0003"] scope caller) 0 = 4 ∧
    ∃ rest, lowerWithReservedFlags ["ret02", "brk0003"] (some []) nested scope (caller, 0) {} =
      .ok (([.block (.declBool "first7" true :: .declBool "ret5" false :: rest)], (caller, 8)), {}) ∧
      ∀ base ∈ ["first", "brk", "cnt", "ret"], ∀ i, 4 ≤ i → i < 8 →
        Separated (protectedNames ["ret02", "brk0003"] scope caller) base i := by
  have floor : ValuesV2.nextIndex (protectedNames ["ret02", "brk0003"] scope caller) 0 = 4 := by
    decide +kernel
  obtain ⟨rest, run⟩ : ∃ rest,
      lowerWithReservedFlags ["ret02", "brk0003"] (some []) nested scope (caller, 0) {} = .ok
        (([.block (.declBool "first7" true :: .declBool "ret5" false :: rest)], (caller, 8)), {}) := by
    apply Exists.intro
    change lowerLoops (some []) nested scope (caller, 4) {} = _
    unfold lowerLoops
    rw [lowerList_from_derive]
    rfl
  have traced := reserved_run_provenance ["ret02", "brk0003"] (some []) nested _ scope
    caller 0 {} {} (caller, 8) run
  dsimp only at traced
  rw [floor] at traced
  obtain ⟨_, _, _, _, _, _, _, _, separated⟩ := traced
  exact ⟨floor, rest, run, separated⟩

/-- Refusal control: without return slots the reserved entry point refuses the
same input with the legacy refusal, at the reserved counter. -/
theorem nested_refusal_control :
    lowerWithReservedFlags ["ret02", "brk0003"] none nested scope (caller, 0) {} =
      .error "`return` outside a function's body" := by
  change lowerLoops none nested scope (caller, 4) {} = _
  unfold lowerLoops
  rw [lowerList_from_derive]
  rfl

/-- The name the witness run declares is tied to its allocation: the input declares
none, so the emitted `first1` is a supported flag spelling at an index of the real
counter interval `[1, 2)`, separated from the caller's `first00`. -/
theorem witness_declarations :
    ∃ base ∈ ["first", "brk", "cnt", "ret"], ∃ i, 1 ≤ i ∧ i < 2 ∧
      "first1" = FreshNames.name base i ∧ Separated (protectedNames [] scope caller) base i := by
  have floor : ValuesV2.nextIndex (protectedNames [] scope caller) 0 = 1 := by decide +kernel
  have declared := reserved_run_declarations [] none input lowered scope caller 0 {} {} (caller, 2)
    (fun _ => False) (okL_cons (ok_node rfl rfl (by simpa [RawStmt.blocks] using okL_nil)) okL_nil)
    reserved_alias_run
  dsimp only at declared
  rw [floor] at declared
  have block := ((ok_iff _ _).mp (declared _ List.mem_cons_self)).2 _ List.mem_cons_self
  exact (((ok_iff _ _).mp (block _ List.mem_cons_self)).1 "first1" (.inl rfl)).resolve_left id

/-- The same through nesting, break and return: both names the nested run declares
at its top level are supported flag spellings allocated in `[4, 8)`, separated from
`first00`, `ret02` and `brk0003`. -/
theorem nested_declarations : ∀ x ∈ ["first7", "ret5"],
    ∃ base ∈ ["first", "brk", "cnt", "ret"], ∃ i, 4 ≤ i ∧ i < 8 ∧ x = FreshNames.name base i ∧
      Separated (protectedNames ["ret02", "brk0003"] scope caller) base i := by
  obtain ⟨floor, rest, run, _⟩ := nested_return_control
  have leaf : OkL (fun _ => False) [RawStmt.ite (.bool false) [.brk] [.ret none]] :=
    okL_cons (ok_ite (okL_cons (ok_node rfl rfl (by simp [RawStmt.blocks])) okL_nil)
      (okL_cons (ok_ret _) okL_nil)) okL_nil
  have inner : OkL (fun _ => False) [RawStmt.doWhile {} [.ite (.bool false) [.brk] [.ret none]]
      (.bool false)] := okL_cons (ok_node rfl rfl (by simpa [RawStmt.blocks] using leaf)) okL_nil
  have declared := reserved_run_declarations ["ret02", "brk0003"] (some []) nested _ scope caller 0
    {} {} (caller, 8) (fun _ => False)
    (okL_cons (ok_node rfl rfl (by simpa [RawStmt.blocks] using inner)) okL_nil) run
  dsimp only at declared
  rw [floor] at declared
  have block := ((ok_iff _ _).mp (declared _ List.mem_cons_self)).2 _ List.mem_cons_self
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact (((ok_iff _ _).mp (block _ List.mem_cons_self)).1 _ (.inl rfl)).resolve_left id
  · exact (((ok_iff _ _).mp (block _ (List.mem_cons_of_mem _ List.mem_cons_self))).1 _
      (.inl rfl)).resolve_left id

#print axioms reserved_placed
#print axioms nested_declarations
#print axioms nested_return_control

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.FlagAliases
