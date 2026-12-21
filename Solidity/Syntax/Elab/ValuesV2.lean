import Solidity.Syntax.Elab.Values

/-! Additive alias-aware allocation. No production consumer uses this API.
The explicit protection list must include unread binders, return slots and
callee renamings. Live locals and reader-scope names are added automatically.
A migration must separately establish completeness of that list and stability
of allocations when a memoized callee is reused. -/
namespace Solidity.ValuesV2

variable [FreshNames]

/-- One past every parsed protected index, retaining the caller's counter.
All bases are considered: the parser may admit noncanonical aliases. -/
def nextIndex : List String → Nat → Nat
  | [], start => start
  | name :: rest, start =>
    nextIndex rest (match FreshNames.parse name with
      | none => start
      | some id => max start (id.2 + 1))

/-- Allocation never rewinds the caller counter. -/
theorem le_nextIndex (names : List String) (start : Nat) :
    start ≤ nextIndex names start := by
  induction names generalizing start with
  | nil => exact Nat.le_refl _
  | cons name rest ih =>
    unfold nextIndex
    cases h : FreshNames.parse name with
    | none => exact ih start
    | some id => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

/-- Every protected parsed index lies strictly below the allocated index. -/
theorem parsed_lt_nextIndex (names : List String) (start : Nat)
    (name : String) (id : String × Nat) (mem : name ∈ names)
    (parsed : FreshNames.parse name = some id) :
    id.2 < nextIndex names start := by
  induction names generalizing start with
  | nil => cases mem
  | cons head rest ih =>
    rcases List.mem_cons.mp mem with same | tail
    · subst head
      simp only [nextIndex, parsed]
      have h := le_nextIndex rest (max start (id.2 + 1))
      have m := Nat.le_max_right start (id.2 + 1)
      omega
    · unfold nextIndex
      exact ih _ tail

/-- Even a noncanonical spelling cannot parse to the new identifier. -/
theorem parse_ne (names : List String) (start : Nat) (base name : String)
    (mem : name ∈ names) :
    FreshNames.parse name ≠ some (base, nextIndex names start) := by
  intro parsed
  have h := parsed_lt_nextIndex names start name _ mem parsed
  exact Nat.lt_irrefl _ h

/-- The printer cannot select a protected spelling for a supported base. -/
theorem spelling_not_mem (names : List String) (start : Nat) (base : String)
    (supported : base ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"]) :
    FreshNames.name base (nextIndex names start) ∉ names := by
  intro mem
  exact parse_ne names start base _ mem (FreshNames.roundTrip base supported _)

/-- Allocate outside explicit, local and reader-scope names. Unsupported bases
are refused because the spelling interface guarantees no round trip for them.
The memo and local context are preserved. -/
def freshCapture (protectedNames : List String) (base : String) : ElabM Var := do
  unless base ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"] do
    throw s!"unsupported fresh-name base {base}"
  let (locals, start) ← get
  let scope ← read
  let names := protectedNames ++ locals.map Prod.fst ++
    scope.mutableFreshNames ++ scope.funs.map Prod.fst
  let index := nextIndex names start
  set (locals, index + 1)
  pure (.fresh base index)

/-- Exact successful transition, including the untouched memo and locals. -/
theorem freshCapture_run (protectedNames : List String) (base : String)
    (supported : base ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"])
    (scope : ElabScope) (locals : ECtx) (start : Nat) (memo : CallMemo) :
    (((freshCapture protectedNames base).run scope).run (locals, start)).run memo =
      let index := nextIndex (protectedNames ++ locals.map Prod.fst ++
        scope.mutableFreshNames ++ scope.funs.map Prod.fst) start
      .ok ((.fresh base index, (locals, index + 1)), memo) := by
  simp only [freshCapture, supported, ↓reduceIte]
  rfl

/-- Declare a capture, also protecting contract roots, enums and functions. -/
def captureAs (C : Contract) (protectedNames : List String) (base : String)
    (t : LocalTy) : ElabM Var := do
  let x ← freshCapture (protectedNames ++ C.vars.map Prod.fst ++
    C.enums.map Prod.fst ++ C.funs.map Prod.fst) base
  declare C (toString x) t
  pure x

/-- Reference capture retains the same inferred shape metadata as v1. -/
def captureRef (C : Contract) (protectedNames : List String) (base : String)
    (t : LocalTy) (e : RawExpr) : ElabM Var := do
  let shape := exprShape C (← ctx) e
  captureAs C protectedNames base (t.withShape shape)

end Solidity.ValuesV2
