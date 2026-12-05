import Solidity.Syntax.Elab.Lower
import Solidity.Syntax.Elab.ValuesV2
import Solidity.Correctness.Lowering.Total.Relation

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

/-- The other actual allocation site: an absent abrupt flag is allocated
at the incoming counter. All reader, local and memo data are retained. -/
theorem abrupt_flag_allocates [FreshNames] (k : Abrupt) (fl : Solidity.LoopFlags)
    (scope : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo)
    (missing : (match k with | .brk => fl.brk | .cnt => fl.cnt | .ret => fl.ret) = none) :
    ∃ fl', Solidity.LoopFlags.flag k fl scope (locals, counter) memo =
      .ok (((toString (Var.fresh
        (match k with | .brk => "brk" | .cnt => "cnt" | .ret => "ret") counter), fl'),
        (locals, counter + 1)), memo) := by
  cases k <;> rcases fl with ⟨b, c, r, i⟩ <;>
    dsimp only at missing <;> subst_vars <;> exact ⟨_, rfl⟩

/-- Separation attached to the real abrupt-flag allocation equation, with
its exact one-step counter interval. Cached flags require a separate
recursive provenance invariant. -/
theorem abrupt_allocation_safe [FreshNames] (names : List String) (start counter : Nat)
    (k : Abrupt) (fl : Solidity.LoopFlags) (scope : ElabScope) (locals : ECtx) (memo : CallMemo)
    (reserved : ValuesV2.nextIndex names start ≤ counter)
    (missing : (match k with | .brk => fl.brk | .cnt => fl.cnt | .ret => fl.ret) = none) :
    let base := match k with | .brk => "brk" | .cnt => "cnt" | .ret => "ret"
    (∃ fl', Solidity.LoopFlags.flag k fl scope (locals, counter) memo =
      .ok (((toString (Var.fresh base counter), fl'), (locals, counter + 1)), memo)) ∧
    FreshNames.parse (FreshNames.name base counter) = some (base, counter) ∧
    FreshNames.name base counter ∉ names ∧
    ∀ spelling ∈ names, FreshNames.parse spelling ≠ some (base, counter) := by
  cases k <;> dsimp only
  all_goals
    refine ⟨abrupt_flag_allocates _ fl scope locals counter memo missing, ?_⟩
    exact atOrAbove_safe names start counter _ reserved (by decide)

open LowerKernel in
/-- The actual mutual lowerer equals its finite unfolding at sufficient depth,
for all constructors and all states, including refusals. This exposes the
induction bridge without asserting that computation equality retains sites. -/
theorem derive_eq_production [FreshNames] (d : Nat) :
    (∀ rs ss, listMeasure ss < d → (derive d).list rs ss = lowerList rs ss) ∧
    (∀ rs s, stmtMeasure s < d → (derive d).stmt rs s = lowerStmt rs s) ∧
    (∀ rs s, loopMeasure s < d → (derive d).loop rs s = lowerLoop rs s) := by
  induction d with
  | zero =>
    exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ d ih =>
    have below (n : Nat) (hn : n ≤ d) :=
      contractive n (derive d).list lowerList (derive d).stmt lowerStmt (derive d).loop lowerLoop
        (fun rs ss h => ih.1 rs ss (Nat.lt_of_lt_of_le h hn))
        (fun rs s h => ih.2.1 rs s (Nat.lt_of_lt_of_le h hn))
        (fun rs s h => ih.2.2 rs s (Nat.lt_of_lt_of_le h hn))
    exact ⟨fun rs ss h => ((below _ (Nat.le_of_lt_succ h)).1 rs ss rfl).trans (fixed.1 rs ss).symm,
      fun rs s h => ((below _ (Nat.le_of_lt_succ h)).2.1 rs s rfl).trans (fixed.2.1 rs s).symm,
      fun rs s h => ((below _ (Nat.le_of_lt_succ h)).2.2 rs s rfl).trans (fixed.2.2 rs s).symm⟩

/-- A syntax-derived depth suffices without restricting accepted raw inputs. -/
theorem lowerList_from_derive [FreshNames] (rs : Option (List String)) (ss : List RawStmt) :
    lowerList rs ss = (derive (LowerKernel.listMeasure ss + 1)).list rs ss :=
  ((derive_eq_production _).1 rs ss (Nat.lt_succ_self _)).symm

/-- The first-iteration allocation site in the actual loop pass, for an
empty body and any condition. This is a run
receipt, not a separately recorded list of generated names. -/
theorem doWhile_empty_run [FreshNames] (rs : Option (List String)) (c : RawExpr)
    (scope : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    lowerLoops rs [.doWhile {} [] c] scope (locals, counter) memo =
      .ok (([.block [RawStmt.declBool (toString (Var.fresh "first" counter)) true,
        .loop {} (.binop .or (.name (toString (Var.fresh "first" counter))) c)
          [RawStmt.setBool (toString (Var.fresh "first" counter)) false]]],
        (locals, counter + 1)), memo) := by
  unfold lowerLoops
  rw [lowerList_from_derive]
  rfl

/-- A cached spelling has its specified base and an index in the interval. -/
def FlagBetween [FreshNames] (floor stop : Nat) (base : String) : Option String → Prop
  | none => True
  | some name => ∃ i, floor ≤ i ∧ i < stop ∧ name = FreshNames.name base i

/-- The counter bounds canonical spellings for every cached abrupt flag. -/
def CacheBetween [FreshNames] (floor stop : Nat) (fl : Solidity.LoopFlags) : Prop :=
  floor ≤ stop ∧ FlagBetween floor stop "brk" fl.brk ∧
    FlagBetween floor stop "cnt" fl.cnt ∧ FlagBetween floor stop "ret" fl.ret

private theorem FlagBetween.mono [FreshNames] {floor stop stop' : Nat} {base : String}
    {name : Option String} (h : FlagBetween floor stop base name) (le : stop ≤ stop') :
    FlagBetween floor stop' base name := by
  cases name with
  | none => trivial
  | some _ => exact h.imp fun i hi => ⟨hi.1, Nat.lt_of_lt_of_le hi.2.1 le, hi.2.2⟩

/-- Cached flag bounds survive further counter allocation. -/
theorem CacheBetween.mono [FreshNames] {floor stop stop' : Nat} {fl : Solidity.LoopFlags}
    (h : CacheBetween floor stop fl) (le : stop ≤ stop') : CacheBetween floor stop' fl :=
  ⟨Nat.le_trans h.1 le, h.2.1.mono le, h.2.2.1.mono le, h.2.2.2.mono le⟩

/-- The actual loop-entry reset preserves bounds, including an enclosing return flag. -/
theorem CacheBetween.loopEntry [FreshNames] {floor stop : Nat} {fl : Solidity.LoopFlags}
    (h : CacheBetween floor stop fl) :
    CacheBetween floor stop { ret := if !fl.inLoop then none else fl.ret, inLoop := true } :=
  ⟨h.1, trivial, trivial, by split <;> first | trivial | exact h.2.2.2⟩

/-- A real abrupt-flag call preserves cached spelling/index bounds and returns an
identity in the interval, whether the call allocates or reuses a flag. -/
theorem flag_cache_between [FreshNames] (floor counter : Nat) (k : Abrupt)
    (fl fl' : Solidity.LoopFlags) (scope : ElabScope) (locals locals' : ECtx)
    (memo memo' : CallMemo) (name : String) (stop : Nat)
    (valid : CacheBetween floor counter fl)
    (run : Solidity.LoopFlags.flag k fl scope (locals, counter) memo =
      .ok (((name, fl'), (locals', stop)), memo')) :
    CacheBetween floor stop fl' ∧
      ∃ i, floor ≤ i ∧ i < stop ∧
        name = FreshNames.name (match k with | .brk => "brk" | .cnt => "cnt" | .ret => "ret") i := by
  rcases fl with ⟨b, c, r, inside⟩
  obtain ⟨growLo, growB, growC, growR⟩ := valid.mono (Nat.le_succ counter)
  rcases valid with ⟨lo, hb, hc, hr⟩
  have fresh (base : String) : FlagBetween floor (counter + 1) base
      (some (FreshNames.name base counter)) := ⟨counter, lo, Nat.lt_succ_self _, rfl⟩
  cases k with
  | brk =>
    cases b <;> cases run
    · exact ⟨⟨growLo, fresh "brk", growC, growR⟩, fresh "brk"⟩
    · exact ⟨⟨lo, hb, hc, hr⟩, hb⟩
  | cnt =>
    cases c <;> cases run
    · exact ⟨⟨growLo, growB, fresh "cnt", growR⟩, fresh "cnt"⟩
    · exact ⟨⟨lo, hb, hc, hr⟩, hc⟩
  | ret =>
    cases r <;> cases run
    · exact ⟨⟨growLo, growB, growC, fresh "ret"⟩, fresh "ret"⟩
    · exact ⟨⟨lo, hb, hc, hr⟩, hr⟩

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags
