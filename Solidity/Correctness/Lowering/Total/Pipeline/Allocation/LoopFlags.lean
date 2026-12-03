import Solidity.Syntax.Elab.Lower
import Solidity.Syntax.Elab.ValuesV2

/-! Counter reservation for the standalone raw loop lowerer.

The reservation uses the supplied protected names, caller locals and reader
scope. The existing lowerer still handles every constructor and refusal.
The allocation trace and completeness of the supplied names belong to the
pipeline's concrete allocation proof. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags

/-- The caller's local spellings and the reader's explicit names are protected
    together with the caller-supplied list. -/
def protectedNames (extra : List String) (scope : ElabScope) (locals : ECtx) : List String :=
  extra ++ locals.map Prod.fst ++ scope.mutableFreshNames ++ scope.funs.map Prod.fst

/-- Reserve the initial counter before invoking the actual legacy raw lowerer. -/
def lowerWithReservedFlags [FreshNames] (extra : List String) (returnSlots : Option (List String))
    (input : List RawStmt) : ElabM (List RawStmt) := do
  let (locals, counter) ← get
  let scope ← read
  set (locals, ValuesV2.nextIndex (protectedNames extra scope locals) counter)
  lowerLoops returnSlots input

theorem lowerWithReservedFlags_run [FreshNames] (extra : List String)
    (returnSlots : Option (List String)) (input : List RawStmt) (scope : ElabScope)
    (locals : ECtx) (start : Nat) (memo : CallMemo) :
    (((lowerWithReservedFlags extra returnSlots input).run scope).run (locals, start)).run memo =
      (((lowerLoops returnSlots input).run scope).run
        (locals, ValuesV2.nextIndex (protectedNames extra scope locals) start)).run memo := rfl

/-- Nothing changes when the caller's counter is already above every protected parsed index. -/
theorem nextIndex_unchanged [FreshNames] (names : List String) (start : Nat)
    (protectedBelow : ∀ spelling ∈ names, ∀ id, FreshNames.parse spelling = some id → id.2 < start) :
    ValuesV2.nextIndex names start = start := by
  induction names with
  | nil => rfl
  | cons name names ih =>
    have tailBelow : ∀ spelling ∈ names, ∀ id, FreshNames.parse spelling = some id → id.2 < start :=
      fun spelling member id parses => protectedBelow spelling (List.mem_cons_of_mem _ member) id parses
    unfold ValuesV2.nextIndex
    cases parsed : FreshNames.parse name with
    | none => exact ih tailBelow
    | some id =>
      have below := protectedBelow name (by simp) id parsed
      change ValuesV2.nextIndex names (max start (id.2 + 1)) = start
      rw [Nat.max_eq_left (Nat.succ_le_of_lt below)]
      exact ih tailBelow

/-- Protect every generated index at or above the reserved counter, including
    parsed aliases that differ from the canonical spelling. -/
theorem atOrAbove_safe [FreshNames] (names : List String) (start counter : Nat) (base : String)
    (reserved : ValuesV2.nextIndex names start ≤ counter)
    (supported : base ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"]) :
    FreshNames.parse (FreshNames.name base counter) = some (base, counter) ∧
      FreshNames.name base counter ∉ names ∧
      ∀ spelling ∈ names, FreshNames.parse spelling ≠ some (base, counter) := by
  have roundTrip := FreshNames.roundTrip base supported counter
  have parseNe : ∀ spelling ∈ names, FreshNames.parse spelling ≠ some (base, counter) := by
    intro spelling member parsed
    have below := ValuesV2.parsed_lt_nextIndex names start spelling (base, counter) member parsed
    exact (Nat.not_lt_of_ge reserved) below
  exact ⟨roundTrip, fun member => parseNe _ member roundTrip, parseNe⟩

/-- Reservation preserves the exact legacy execution if the supplied names
are already protected by the incoming counter. -/
theorem lowerWithReservedFlags_agrees [FreshNames] (extra : List String)
    (returnSlots : Option (List String)) (input : List RawStmt) (scope : ElabScope)
    (locals : ECtx) (start : Nat) (memo : CallMemo)
    (protectedBelow : ∀ spelling ∈ protectedNames extra scope locals, ∀ id,
      FreshNames.parse spelling = some id → id.2 < start) :
    (((lowerWithReservedFlags extra returnSlots input).run scope).run (locals, start)).run memo =
      (((lowerLoops returnSlots input).run scope).run (locals, start)).run memo := by
  rw [lowerWithReservedFlags_run, nextIndex_unchanged _ _ protectedBelow]

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags
