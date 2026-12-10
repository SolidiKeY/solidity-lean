import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites.SpineReceipts

namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSpineExamples

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- An empty visited spine preserves every caller world at the computed floor. -/
theorem empty_spine [FreshNames] (fl : LoopFlags) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    ListSpine none sc names start [] fl (locals, n) memo [] [] fl (locals, n) memo := by
  apply reserved_list_spine none [] [] [] fl fl sc locals memo memo _ extra start
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none [] (Nat.lt_succ_self _)]
  rfl

/-- Two quiet heads visit both tails, threading arbitrary reader, flags and memo. -/
theorem quiet_spine [FreshNames] (fl : LoopFlags) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let source : List RawStmt := [.setBool "tick" true, .setBool "tock" false]
    ListSpine none sc names start source fl (locals, n) memo source [] fl (locals, n) memo := by
  apply reserved_list_spine none _ _ [] fl fl sc locals memo memo _ extra start
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
  rcases fl with ⟨b, c, r, i⟩
  cases i <;> rfl

/-- A jump suppresses a tail whose return would refuse without return slots.
The receipt records the break allocation but no visit to that refusing tail. -/
theorem jump_spine [FreshNames] (outer : LoopFlags) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let final := { entry outer with brk := some (FreshNames.name "brk" n) }
    ListSpine none sc names start [.brk, .ret none] (entry outer) (locals, n) memo
      [.setBool (FreshNames.name "brk" n) true] [.brk] final (locals, n + 1) memo := by
  apply reserved_list_spine none _ _ [.brk] (entry outer) _ sc locals memo memo _ extra start
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
  rfl

/-- A non-jump abrupt head really visits the empty tail, then skips guard allocation. -/
theorem empty_tail_spine [FreshNames] (outer : LoopFlags) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let final := { entry outer with brk := some (FreshNames.name "brk" n) }
    ListSpine none sc names start [.block [.brk]] (entry outer) (locals, n) memo
      [.block [.setBool (FreshNames.name "brk" n) true]] [.brk] final (locals, n + 1) memo := by
  apply reserved_list_spine none _ _ [.brk] (entry outer) _ sc locals memo memo _ extra start
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
  rfl

/-- Both non-jump abrupt heads visit their tails. Continue is allocated after
break, and both reached finishing guards reuse their flags in exact output order. -/
theorem guarded_spine [FreshNames] (outer : LoopFlags) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let b := FreshNames.name "brk" n
    let c := FreshNames.name "cnt" (n + 1)
    let final := { entry outer with brk := some b, cnt := some c }
    ListSpine none sc names start [.block [.brk], .block [.cont], .setBool "tick" true]
      (entry outer) (locals, n) memo
      [.block [.setBool b true], .ite (.unop .not (.name b))
        [.block [.setBool c true], .ite (.unop .not (.name c)) [.setBool "tick" true] []] []]
      [.brk, .cnt] final (locals, n + 1 + 1) memo := by
  apply reserved_list_spine none _ _ [.brk, .cnt] (entry outer) _ sc locals memo memo _ extra start
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
  rfl

/-- Noncanonical held break spellings are reused by the body and finishing guard;
no distinctness or canonical-name condition is required, even for caller aliases. -/
theorem held_guard_spine [FreshNames] (alias : String) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl : LoopFlags := { brk := some alias, inLoop := true }
    ListSpine none sc names start [.block [.brk], .setBool "tick" true] fl (locals, n) memo
      [.block [.setBool alias true], .ite (.unop .not (.name alias)) [.setBool "tick" true] []]
      [.brk] fl (locals, n) memo := by
  apply reserved_list_spine none _ _ [.brk] _ _ sc locals memo memo _ extra start
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
  rfl

/-- The guarded trace replays an actual successful run with the same complete
world; this control consumes the converse instead of assuming parent success. -/
theorem guarded_replay [FreshNames] (outer : LoopFlags) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let b := FreshNames.name "brk" n
    let c := FreshNames.name "cnt" (n + 1)
    ((((lowerList none [.block [.brk], .block [.cont], .setBool "tick" true]).run
      (entry outer)).run sc).run (locals, n)).run memo =
      .ok (((([.block [.setBool b true], .ite (.unop .not (.name b))
        [.block [.setBool c true], .ite (.unop .not (.name c)) [.setBool "tick" true] []] []],
        [.brk, .cnt]), { entry outer with brk := some b, cnt := some c }),
        (locals, n + 1 + 1)), memo) :=
  (guarded_spine outer sc locals memo extra start).run


/-- Both reached guards of the concrete nested spine have original-caller
origins, including flags allocated inside earlier atomic block heads. -/
theorem guarded_caller_origins [FreshNames] (outer : LoopFlags) (sc : ElabScope) (locals : ECtx)
    (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    ∀ xs, GuardVisit (guarded_spine outer sc locals memo extra start) xs →
      ∀ x ∈ xs, ReservedOrigin (entry outer) (ValuesV2.nextIndex names start) names x := by
  obtain ⟨receipt, origins⟩ := reserved_spine_guard_origins none _ _ _ (entry outer) _ sc
    locals memo memo _ extra start (guarded_replay outer sc locals memo extra start)
  exact origins

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSpineExamples

namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSpineExamples
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- Immediate actual refusal records its exact incoming arbitrary world. -/
theorem immediate_refusal_spine [FreshNames] (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    ListRefusal none sc names start [.ret none] (entry outer)
      (locals, ValuesV2.nextIndex names start) memo "`return` outside a function's body" := by
  apply reserved_list_refusal none _ (entry outer) sc locals memo _ extra start
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
  rfl

/-- Quiet prefix visitation works in both loop modes, with that mode's actual
refusal and arbitrary held slots; the successful prefix preserves the world. -/
theorem quiet_refusal_modes [FreshNames] (outer : LoopFlags) (inside : Bool)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let fl := { outer with inLoop := inside }
    let bad : RawStmt := if inside then .ret none else .brk
    let why := if inside then "`return` outside a function's body" else "`break` outside a loop"
    ListRefusal none sc names start [.setBool "tick" true, bad] fl
      (locals, ValuesV2.nextIndex names start) memo why := by
  apply reserved_list_refusal none _ _ sc locals memo _ extra start
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
  cases inside <;> rfl

/-- The non-jump allocating prefix exposes its exact postworld at the actual
refusing head, including the return slot selected by entry outer and unchanged memo. -/
theorem allocating_refusal_prefix [FreshNames] (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let b := FreshNames.name "brk" n
    let mid := { entry outer with brk := some b }
    ∃ _headR : SpineHead none sc names start (.block [.brk]) (.block [.setBool b true])
        [.brk] (entry outer) mid (locals, n) (locals, n + 1) memo memo,
      ((((lowerStmt none (.ret none)).run mid).run sc).run (locals, n + 1)).run memo =
        .error "`return` outside a function's body" ∧
      ListRefusal none sc names start [.block [.brk], .ret none] (entry outer)
        (locals, n) memo "`return` outside a function's body" := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let b := FreshNames.name "brk" n
  let mid := { entry outer with brk := some b }
  have headR : SpineHead none sc names start (.block [.brk]) (.block [.setBool b true])
      [.brk] (entry outer) mid (locals, n) (locals, n + 1) memo memo := by
    refine ⟨?_, rfl, rfl, Nat.le_succ _, Nat.le_refl _, Nat.le_succ _⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  have bad : ((((lowerStmt none (.ret none)).run mid).run sc).run (locals, n + 1)).run memo =
      .error "`return` outside a function's body" := by
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  exact ⟨headR, bad, .tail headR (Or.inr rfl) (.head (Nat.le_succ _) bad)⟩

/-- The suppressed tail independently refuses at the actual break postworld,
but actual parent success and replay rule out every refusal receipt. -/
theorem jump_suppresses_refusal [FreshNames] (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) (why : String) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let mid := { entry outer with brk := some (FreshNames.name "brk" n) }
    ((((lowerList none [.ret none]).run mid).run sc).run (locals, n + 1)).run memo =
      .error "`return` outside a function's body" ∧
    ¬ ListRefusal none sc names start [.brk, .ret none] (entry outer) (locals, n) memo why := by
  constructor
  · rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl
  · intro refused
    have bad := refused.run
    rw [(jump_spine outer sc locals memo extra start).run] at bad
    cases bad

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSpineExamples

namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSpineExamples
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- Both concrete finishing guards are genuinely visited; these are witnesses,
not only a conditional statement about arbitrary visit proofs. -/
theorem guarded_concrete_visits [FreshNames] (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    GuardVisit (guarded_spine outer sc locals memo extra start) [FreshNames.name "brk" n] ∧
      GuardVisit (guarded_spine outer sc locals memo extra start) [FreshNames.name "cnt" (n + 1)] := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let b := FreshNames.name "brk" n
  let c := FreshNames.name "cnt" (n + 1)
  let mid := { entry outer with brk := some b }
  let final := { entry outer with brk := some b, cnt := some c }
  have floor : ValuesV2.nextIndex names start ≤ n + 1 + 1 :=
    Nat.le_trans (Nat.le_succ n) (Nat.le_succ (n + 1))
  obtain ⟨headB, _, _⟩ := allocating_refusal_prefix outer sc locals memo extra start
  have headC : SpineHead none sc names start (.block [.cont]) (.block [.setBool c true])
      [.cnt] mid final (locals, n + 1) (locals, n + 1 + 1) memo memo := by
    refine ⟨?_, rfl, rfl, Nat.le_succ _, Nat.le_succ _, floor⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  have tick : SpineHead none sc names start (.setBool "tick" true) (.setBool "tick" true)
      [] final final (locals, n + 1 + 1) (locals, n + 1 + 1) memo memo := by
    refine ⟨?_, rfl, rfl, Nat.le_refl _, floor, floor⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  have tail : ListSpine none sc names start [.setBool "tick" true] final
      (locals, n + 1 + 1) memo [.setBool "tick" true] [] final (locals, n + 1 + 1) memo :=
    .quiet tick rfl (.nil floor)
  have guardC : SpineGuard [.cnt] final sc (locals, n + 1 + 1) memo names start
      [c] final (n + 1 + 1) := by
    refine ⟨rfl, rfl, floor, floor, Nat.le_refl _, ?_, ?_⟩
    · intro x member
      simp only [List.mem_singleton] at member
      subst x
      exact Or.inl ⟨.cnt, rfl⟩
    · exact fun k x held => Or.inl ⟨k, held⟩
  have tailC : ListSpine none sc names start [.block [.cont], .setBool "tick" true] mid
      (locals, n + 1) memo [.block [.setBool c true],
        .ite (spineGuard [c]) [.setBool "tick" true] []] [.cnt] final (locals, n + 1 + 1) memo :=
    .guardedTail headC rfl rfl tail rfl guardC
  have guardB : SpineGuard [.brk] final sc (locals, n + 1 + 1) memo names start
      [b] final (n + 1 + 1) := by
    refine ⟨rfl, rfl, floor, floor, Nat.le_refl _, ?_, ?_⟩
    · intro x member
      simp only [List.mem_singleton] at member
      subst x
      exact Or.inl ⟨.brk, rfl⟩
    · exact fun k x held => Or.inl ⟨k, held⟩
  exact ⟨GuardVisit.here (abrupt := rfl) (notJump := rfl) (nonempty := rfl) headB tailC guardB,
    GuardVisit.guardedTail (headR := headB) (abrupt := rfl) (notJump := rfl)
      (tailR := tailC) (nonempty := rfl) (guardR := guardB)
      (GuardVisit.here (abrupt := rfl) (notJump := rfl) (nonempty := rfl) headC tail guardC)⟩

/-- Actual visit witnesses consume the existing original-caller attribution
for both guard names, without a caller visit or origin premise. -/
theorem guarded_both_caller_origins [FreshNames] (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    ReservedOrigin (entry outer) n names (FreshNames.name "brk" n) ∧
      ReservedOrigin (entry outer) n names (FreshNames.name "cnt" (n + 1)) := by
  obtain ⟨seenB, seenC⟩ := guarded_concrete_visits outer sc locals memo extra start
  exact ⟨guarded_caller_origins outer sc locals memo extra start _ seenB _ (by simp),
    guarded_caller_origins outer sc locals memo extra start _ seenC _ (by simp)⟩

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSpineExamples

namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSpineExamples
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- The visited continue really allocates after the block's break allocation;
its incoming break slot is attributed to the original caller. -/
theorem continue_after_allocating_break [FreshNames] (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let b := FreshNames.name "brk" n
    let c := FreshNames.name "cnt" (n + 1)
    let mid := { entry outer with brk := some b }
    let final := { entry outer with brk := some b, cnt := some c }
    ∃ receipt : ListSpine none sc names start [.block [.brk], .cont] (entry outer) (locals, n) memo
        [.block [.setBool b true], .ite (spineGuard [b]) [.setBool c true] []]
        [.brk, .cnt] final (locals, n + 1 + 1) memo,
      ∃ visit : SpineHead none sc names start .cont (.setBool c true) [.cnt] mid final
          (locals, n + 1) (locals, n + 1 + 1) memo memo,
        HeadVisit receipt visit ∧ (n ≤ n + 1 ∧ ReservedOrigin (entry outer) n names b) ∧
          ReservedOrigin (entry outer) n names c ∧
          ((((Solidity.LoopFlags.flag .cnt).run mid).run sc).run (locals, n + 1)).run memo =
            .ok (((c, final), (locals, n + 1 + 1)), memo) := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let b := FreshNames.name "brk" n
  let c := FreshNames.name "cnt" (n + 1)
  let mid := { entry outer with brk := some b }
  let final := { entry outer with brk := some b, cnt := some c }
  have floor : ValuesV2.nextIndex names start ≤ n + 1 + 1 :=
    Nat.le_trans (Nat.le_succ n) (Nat.le_succ (n + 1))
  obtain ⟨headB, _, _⟩ := allocating_refusal_prefix outer sc locals memo extra start
  have capture := flag_fresh .cnt mid sc locals (n + 1) memo rfl
  have site := cnt_site none mid rfl sc locals (n + 1) memo
  rw [capture] at site
  have headC : SpineHead none sc names start .cont (.setBool c true) [.cnt] mid final
      (locals, n + 1) (locals, n + 1 + 1) memo memo :=
    ⟨site, rfl, rfl, Nat.le_succ _, Nat.le_succ _, floor⟩
  have tail : ListSpine none sc names start [.cont] mid (locals, n + 1) memo
      [.setBool c true] [.cnt] final (locals, n + 1 + 1) memo := .jump headC rfl rfl
  have guardB : SpineGuard [.brk] final sc (locals, n + 1 + 1) memo names start
      [b] final (n + 1 + 1) := by
    refine ⟨rfl, rfl, floor, floor, Nat.le_refl _, ?_, ?_⟩
    · intro x member
      simp only [List.mem_singleton] at member
      subst x
      exact Or.inl ⟨.brk, rfl⟩
    · exact fun k x held => Or.inl ⟨k, held⟩
  let receipt : ListSpine none sc names start [.block [.brk], .cont] (entry outer) (locals, n) memo
      [.block [.setBool b true], .ite (spineGuard [b]) [.setBool c true] []]
      [.brk, .cnt] final (locals, n + 1 + 1) memo :=
    .guardedTail headB rfl rfl tail rfl guardB
  have seen : HeadVisit receipt headC :=
    .guardedTail headB (abrupt := rfl) (notJump := rfl) (tailR := tail)
      (nonempty := rfl) (guardR := guardB) (.hereJump (abrupt := rfl) (jump := rfl) headC [])
  obtain ⟨actual, attributed⟩ := reserved_spine_head_origins none _ _ _ (entry outer) final sc
    locals memo memo (locals, n + 1 + 1) extra start receipt.run
  have ancestry := attributed headC seen
  obtain ⟨_, x, _, spelling, _, origin⟩ := seen.continue_receipt
  cases spelling
  exact ⟨receipt, headC, seen, ⟨ancestry.1, ancestry.2 .brk b rfl⟩, origin, capture⟩

/-- A continue block allocates before a visited break reuses any held spelling,
including a spelling shared with another slot; the reuse keeps its full world. -/
theorem held_break_after_continue [FreshNames] (alias : String) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let c := FreshNames.name "cnt" n
    let fl := { outer with brk := some alias, cnt := none, inLoop := true }
    let mid := { fl with cnt := some c }
    ∃ receipt : ListSpine none sc names start [.block [.cont], .brk] fl (locals, n) memo
        [.block [.setBool c true], .ite (spineGuard [c]) [.setBool alias true] []]
        [.brk, .cnt] mid (locals, n + 1) memo,
      ∃ visit : SpineHead none sc names start .brk (.setBool alias true) [.brk] mid mid
          (locals, n + 1) (locals, n + 1) memo memo,
        HeadVisit receipt visit ∧ (n ≤ n + 1 ∧ ReservedOrigin fl n names alias) ∧
          ((((Solidity.LoopFlags.flag .brk).run mid).run sc).run (locals, n + 1)).run memo =
            .ok (((alias, mid), (locals, n + 1)), memo) := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let c := FreshNames.name "cnt" n
  let fl := { outer with brk := some alias, cnt := none, inLoop := true }
  let mid := { fl with cnt := some c }
  have floor : ValuesV2.nextIndex names start ≤ n + 1 := Nat.le_succ n
  have headC : SpineHead none sc names start (.block [.cont]) (.block [.setBool c true])
      [.cnt] fl mid (locals, n) (locals, n + 1) memo memo := by
    refine ⟨?_, rfl, rfl, Nat.le_succ _, Nat.le_refl _, floor⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  have capture := flag_reuse .brk mid alias sc locals (n + 1) memo rfl
  have site := brk_site none mid rfl sc locals (n + 1) memo
  rw [capture] at site
  have headB : SpineHead none sc names start .brk (.setBool alias true) [.brk] mid mid
      (locals, n + 1) (locals, n + 1) memo memo :=
    ⟨site, rfl, rfl, Nat.le_refl _, floor, floor⟩
  have tail : ListSpine none sc names start [.brk] mid (locals, n + 1) memo
      [.setBool alias true] [.brk] mid (locals, n + 1) memo := .jump headB rfl rfl
  have guardC : SpineGuard [.cnt] mid sc (locals, n + 1) memo names start [c] mid (n + 1) := by
    refine ⟨rfl, rfl, floor, floor, Nat.le_refl _, ?_, ?_⟩
    · intro x member
      simp only [List.mem_singleton] at member
      subst x
      exact Or.inl ⟨.cnt, rfl⟩
    · exact fun k x held => Or.inl ⟨k, held⟩
  let receipt : ListSpine none sc names start [.block [.cont], .brk] fl (locals, n) memo
      [.block [.setBool c true], .ite (spineGuard [c]) [.setBool alias true] []]
      [.brk, .cnt] mid (locals, n + 1) memo :=
    .guardedTail headC rfl rfl tail rfl guardC
  have seen : HeadVisit receipt headB :=
    .guardedTail headC (abrupt := rfl) (notJump := rfl) (tailR := tail)
      (nonempty := rfl) (guardR := guardC) (.hereJump (abrupt := rfl) (jump := rfl) headB [])
  obtain ⟨actual, attributed⟩ := reserved_spine_head_origins none _ _ _ fl mid sc
    locals memo memo (locals, n + 1) extra start receipt.run
  have ancestry := attributed headB seen
  exact ⟨receipt, headB, seen, ⟨ancestry.1, ancestry.2 .brk alias rfl⟩, capture⟩

/-- The actual visited continue attributes both outgoing slots after two
allocations to the original caller, rather than only its own new spelling. -/
theorem continue_post_slots [FreshNames] (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let final := { entry outer with
      brk := some (FreshNames.name "brk" n)
      cnt := some (FreshNames.name "cnt" (n + 1)) }
    n ≤ n + 1 + 1 ∧ ∀ k x, selected k final = some x →
      ReservedOrigin (entry outer) n names x := by
  obtain ⟨receipt, visit, seen, _, _, _⟩ :=
    continue_after_allocating_break outer sc locals memo extra start
  have post := seen.outgoing_world
  exact ⟨post.2.2.1, post.2.2.2⟩

/-- A visited outer block expands into a child with both actually reached
finishing guards, after two allocations, with arbitrary reader and memo. -/
theorem block_child_guards [FreshNames] (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let b := FreshNames.name "brk" n
    let c := FreshNames.name "cnt" (n + 1)
    let final := { entry outer with brk := some b, cnt := some c }
    let body : List RawStmt := [.block [.brk], .block [.cont], .setBool "tick" true]
    ∃ lowered kinds,
      lowered = [.block [.setBool b true], .ite (.unop .not (.name b))
        [.block [.setBool c true], .ite (.unop .not (.name c)) [.setBool "tick" true] []] []] ∧
      kinds = [.brk, .cnt] ∧
      ((((lowerStmt none (.block body)).run (entry outer)).run sc).run (locals, n)).run memo =
        .ok ((((RawStmt.block lowered, kinds), final), (locals, n + 1 + 1)), memo) ∧
      ∃ child : ListSpine none sc names start body (entry outer) (locals, n) memo
          lowered kinds final (locals, n + 1 + 1) memo,
        GuardVisit child [b] ∧ GuardVisit child [c] ∧
          ∀ xs, GuardVisit child xs → ∀ x ∈ xs, ReservedOrigin (entry outer) n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let b := FreshNames.name "brk" n
  let c := FreshNames.name "cnt" (n + 1)
  let final := { entry outer with brk := some b, cnt := some c }
  let body : List RawStmt := [.block [.brk], .block [.cont], .setBool "tick" true]
  let lowered : List RawStmt := [.block [.setBool b true], .ite (.unop .not (.name b))
    [.block [.setBool c true], .ite (.unop .not (.name c)) [.setBool "tick" true] []] []]
  have grow : n ≤ n + 1 + 1 := Nat.le_trans (Nat.le_succ n) (Nat.le_succ (n + 1))
  have child := guarded_spine outer sc locals memo extra start
  have run := (block_run_success_iff none body (.block lowered) [.brk, .cnt]
    (entry outer) final sc (locals, n) (locals, n + 1 + 1) memo memo).mpr
      ⟨lowered, [.brk, .cnt], child.run, rfl, rfl⟩
  have headR : SpineHead none sc names start (.block body) (.block lowered) [.brk, .cnt]
      (entry outer) final (locals, n) (locals, n + 1 + 1) memo memo :=
    ⟨run, rfl, rfl, grow, Nat.le_refl _, grow⟩
  let tail : ListSpine none sc names start [] final (locals, n + 1 + 1) memo
      [] [] final (locals, n + 1 + 1) memo := .nil grow
  let parent : ListSpine none sc names start [.block body] (entry outer) (locals, n) memo
      [.block lowered] [.brk, .cnt] final (locals, n + 1 + 1) memo :=
    .emptyTail headR rfl rfl tail
  have seen : HeadVisit parent headR := .hereEmpty (abrupt := rfl) (notJump := rfl) headR tail
  obtain ⟨actual, kinds, shape, metadata, expanded, origins⟩ := seen.block_body_spine
  have same : actual = lowered := (RawStmt.block.inj shape).symm
  subst actual
  have kindsEq : kinds = [.brk, .cnt] := metadata.symm
  subst kinds
  exact ⟨lowered, [.brk, .cnt], rfl, rfl, run, expanded,
    (guarded_concrete_visits outer sc locals memo extra start).1,
    (guarded_concrete_visits outer sc locals memo extra start).2, origins⟩

/-- Checked wrappers expand even outside loops: empty child worlds and arbitrary
held flags, return slots, checked mode, scope and memo are all threaded exactly. -/
theorem checked_empty_child [FreshNames] (mode : OFMode) (inside : Bool)
    (rs : Option (List String)) (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl := { outer with inLoop := inside }
    ∃ lowered kinds, lowered = [] ∧ kinds = [] ∧
      ((((lowerStmt rs (.checked mode [])).run fl).run sc).run (locals, n)).run memo =
        .ok ((((RawStmt.checked mode lowered, kinds), fl), (locals, n)), memo) ∧
      ∃ child : ListSpine rs sc names start [] fl (locals, n) memo
          lowered kinds fl (locals, n) memo,
        ∀ xs, GuardVisit child xs → ∀ x ∈ xs, ReservedOrigin fl n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let fl := { outer with inLoop := inside }
  have body : ListSpine rs sc names start [] fl (locals, n) memo [] [] fl (locals, n) memo :=
    .nil (Nat.le_refl _)
  have metadata : ([] : List Abrupt) = (if fl.inLoop then [] else []) := by cases inside <;> rfl
  have run := (checked_run_success_iff mode rs [] (.checked mode []) [] fl fl sc
    (locals, n) (locals, n) memo memo).mpr ⟨[], [], body.run, rfl, metadata⟩
  have headR : SpineHead rs sc names start (.checked mode []) (.checked mode []) [] fl fl
      (locals, n) (locals, n) memo memo :=
    ⟨run, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  let parent : ListSpine rs sc names start [.checked mode []] fl (locals, n) memo
      [.checked mode []] [] fl (locals, n) memo := .quiet headR rfl body
  have seen : HeadVisit parent headR := .hereQuiet (quiet := rfl) headR body
  obtain ⟨actual, kinds, shape, metadata, expanded, origins⟩ := seen.checked_body_spine
  have same : actual = [] := (RawStmt.checked.inj shape).2.symm
  subst actual
  have kindsEq : kinds = [] := by
    have actualRun := expanded.run
    rw [LowerKernel.fixed.1] at actualRun
    change Except.ok ((((([] : List RawStmt), []), fl), (locals, n)), memo) = _ at actualRun
    cases actualRun
    rfl
  subst kinds
  exact ⟨[], [], rfl, rfl, run, expanded, origins⟩

/-- A visited unchecked body really reaches a guard reusing any held alias,
including aliases shared with other slots, without changing its complete world. -/
theorem unchecked_alias_child_guard [FreshNames] (alias : String) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl := { outer with brk := some alias, inLoop := true }
    let body : List RawStmt := [.block [.brk], .setBool "tick" true]
    ∃ lowered kinds,
      lowered = [.block [.setBool alias true], .ite (spineGuard [alias]) [.setBool "tick" true] []] ∧
      kinds = [.brk] ∧
      ((((lowerStmt none (.unchecked body)).run fl).run sc).run (locals, n)).run memo =
        .ok ((((RawStmt.unchecked lowered, kinds), fl), (locals, n)), memo) ∧
      ∃ child : ListSpine none sc names start body fl (locals, n) memo
          lowered kinds fl (locals, n) memo,
        GuardVisit child [alias] ∧
          ∀ xs, GuardVisit child xs → ∀ x ∈ xs, ReservedOrigin fl n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let fl := { outer with brk := some alias, inLoop := true }
  let body : List RawStmt := [.block [.brk], .setBool "tick" true]
  let lowered : List RawStmt :=
    [.block [.setBool alias true], .ite (spineGuard [alias]) [.setBool "tick" true] []]
  have headB : SpineHead none sc names start (.block [.brk]) (.block [.setBool alias true])
      [.brk] fl fl (locals, n) (locals, n) memo memo := by
    refine ⟨?_, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  have tick : SpineHead none sc names start (.setBool "tick" true) (.setBool "tick" true)
      [] fl fl (locals, n) (locals, n) memo memo := by
    refine ⟨?_, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  let tail : ListSpine none sc names start [.setBool "tick" true] fl (locals, n) memo
      [.setBool "tick" true] [] fl (locals, n) memo :=
    .quiet tick rfl (.nil (Nat.le_refl _))
  have guardR : SpineGuard [.brk] fl sc (locals, n) memo names start [alias] fl n := by
    refine ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_, ?_⟩
    · intro x member
      simp only [List.mem_singleton] at member
      subst x
      exact Or.inl ⟨.brk, rfl⟩
    · exact fun k x held => Or.inl ⟨k, held⟩
  let child : ListSpine none sc names start body fl (locals, n) memo
      lowered [.brk] fl (locals, n) memo := .guardedTail headB rfl rfl tail rfl guardR
  have reached : GuardVisit child [alias] :=
    .here (abrupt := rfl) (notJump := rfl) (nonempty := rfl) headB tail guardR
  have run := (unchecked_run_success_iff none body (.unchecked lowered) [.brk]
    fl fl sc (locals, n) (locals, n) memo memo).mpr ⟨lowered, [.brk], child.run, rfl, rfl⟩
  have headR : SpineHead none sc names start (.unchecked body) (.unchecked lowered) [.brk]
      fl fl (locals, n) (locals, n) memo memo :=
    ⟨run, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  let empty : ListSpine none sc names start [] fl (locals, n) memo
      [] [] fl (locals, n) memo := .nil (Nat.le_refl _)
  let parent : ListSpine none sc names start [.unchecked body] fl (locals, n) memo
      [.unchecked lowered] [.brk] fl (locals, n) memo := .emptyTail headR rfl rfl empty
  have seen : HeadVisit parent headR := .hereEmpty (abrupt := rfl) (notJump := rfl) headR empty
  obtain ⟨actual, kinds, shape, metadata, expanded, origins⟩ := seen.unchecked_body_spine
  have same : actual = lowered := (RawStmt.unchecked.inj shape).symm
  subst actual
  have kindsEq : kinds = [.brk] := metadata.symm
  subst kinds
  exact ⟨lowered, [.brk], rfl, rfl, run, expanded, reached, origins⟩

/-- A preceding allocating sibling advances the wrapper's entry counter;
its child's reached guard is still attributed to the original earlier caller. -/
theorem shifted_block_child_guard [FreshNames] (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let b := FreshNames.name "brk" n
    let c := FreshNames.name "cnt" (n + 1)
    let mid := { entry outer with brk := some b }
    let final := { entry outer with brk := some b, cnt := some c }
    n < n + 1 ∧ ∃ child : ListSpine none sc names start
        [.block [.cont], .setBool "tick" true] mid (locals, n + 1) memo
        [.block [.setBool c true], .ite (spineGuard [c]) [.setBool "tick" true] []]
        [.cnt] final (locals, n + 1 + 1) memo,
      GuardVisit child [c] ∧
        ∀ xs, GuardVisit child xs → ∀ x ∈ xs, ReservedOrigin (entry outer) n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let b := FreshNames.name "brk" n
  let c := FreshNames.name "cnt" (n + 1)
  let mid := { entry outer with brk := some b }
  let final := { entry outer with brk := some b, cnt := some c }
  let body : List RawStmt := [.block [.cont], .setBool "tick" true]
  let lowered : List RawStmt :=
    [.block [.setBool c true], .ite (spineGuard [c]) [.setBool "tick" true] []]
  have floor : ValuesV2.nextIndex names start ≤ n + 1 + 1 :=
    Nat.le_trans (Nat.le_succ n) (Nat.le_succ (n + 1))
  obtain ⟨headB, _, _⟩ := allocating_refusal_prefix outer sc locals memo extra start
  have headC : SpineHead none sc names start (.block [.cont]) (.block [.setBool c true])
      [.cnt] mid final (locals, n + 1) (locals, n + 1 + 1) memo memo := by
    refine ⟨?_, rfl, rfl, Nat.le_succ _, Nat.le_succ _, floor⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  have tick : SpineHead none sc names start (.setBool "tick" true) (.setBool "tick" true)
      [] final final (locals, n + 1 + 1) (locals, n + 1 + 1) memo memo := by
    refine ⟨?_, rfl, rfl, Nat.le_refl _, floor, floor⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  let tickTail : ListSpine none sc names start [.setBool "tick" true] final
      (locals, n + 1 + 1) memo [.setBool "tick" true] [] final (locals, n + 1 + 1) memo :=
    .quiet tick rfl (.nil floor)
  have guardC : SpineGuard [.cnt] final sc (locals, n + 1 + 1) memo names start
      [c] final (n + 1 + 1) := by
    refine ⟨rfl, rfl, floor, floor, Nat.le_refl _, ?_, ?_⟩
    · intro x member
      simp only [List.mem_singleton] at member
      subst x
      exact Or.inl ⟨.cnt, rfl⟩
    · exact fun k x held => Or.inl ⟨k, held⟩
  let child : ListSpine none sc names start body mid (locals, n + 1) memo
      lowered [.cnt] final (locals, n + 1 + 1) memo :=
    .guardedTail headC rfl rfl tickTail rfl guardC
  have reached : GuardVisit child [c] :=
    .here (abrupt := rfl) (notJump := rfl) (nonempty := rfl) headC tickTail guardC
  have run := (block_run_success_iff none body (.block lowered) [.cnt] mid final sc
    (locals, n + 1) (locals, n + 1 + 1) memo memo).mpr ⟨lowered, [.cnt], child.run, rfl, rfl⟩
  have headR : SpineHead none sc names start (.block body) (.block lowered) [.cnt]
      mid final (locals, n + 1) (locals, n + 1 + 1) memo memo :=
    ⟨run, rfl, rfl, Nat.le_succ _, Nat.le_succ _, floor⟩
  let empty : ListSpine none sc names start [] final (locals, n + 1 + 1) memo
      [] [] final (locals, n + 1 + 1) memo := .nil floor
  let wrapperTail : ListSpine none sc names start [.block body] mid (locals, n + 1) memo
      [.block lowered] [.cnt] final (locals, n + 1 + 1) memo := .emptyTail headR rfl rfl empty
  have guardB : SpineGuard [.brk] final sc (locals, n + 1 + 1) memo names start
      [b] final (n + 1 + 1) := by
    refine ⟨rfl, rfl, floor, floor, Nat.le_refl _, ?_, ?_⟩
    · intro x member
      simp only [List.mem_singleton] at member
      subst x
      exact Or.inl ⟨.brk, rfl⟩
    · exact fun k x held => Or.inl ⟨k, held⟩
  let parent : ListSpine none sc names start [.block [.brk], .block body] (entry outer)
      (locals, n) memo [.block [.setBool b true], .ite (spineGuard [b]) [.block lowered] []]
      [.brk, .cnt] final (locals, n + 1 + 1) memo :=
    .guardedTail headB rfl rfl wrapperTail rfl guardB
  have seen : HeadVisit parent headR :=
    .guardedTail headB (abrupt := rfl) (notJump := rfl) (tailR := wrapperTail)
      (nonempty := rfl) (guardR := guardB) (.hereEmpty (abrupt := rfl) (notJump := rfl) headR empty)
  obtain ⟨actual, kinds, shape, metadata, expanded, origins⟩ := seen.block_body_spine
  have same : actual = lowered := (RawStmt.block.inj shape).symm
  subst actual
  have kindsEq : kinds = [.cnt] := metadata.symm
  subst kinds
  exact ⟨Nat.lt_succ_self _, expanded, reached, origins⟩

/-- Both actual while branches and both nesting modes retain full child worlds;
the effectful rewrite explicitly reaches its synthetic break guard. -/
theorem while_body_frontier [FreshNames] (effectful inside : Bool) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let incoming := { outer with inLoop := inside }
    let cond : RawExpr := if effectful then .binop .lt (.incDec .postInc (.name "i")) (.num 1) else .bool true
    let input := RawStmt.whileLoop {} cond []
    let target := if effectful then LowerKernel.loopRewrite input else input
    let delta := if effectful then 1 else 0
    ∃ head outgoing,
      ((((lowerStmt none input).run incoming).run sc).run (locals, n)).run memo =
        .ok ((((head, []), outgoing), (locals, n + delta)), memo) ∧
      ∃ body kinds flags,
        ∃ child : ListSpine none sc names start (LowerKernel.loopBody target)
            (entry incoming) (locals, n) memo body kinds flags (locals, n + delta) memo,
          (if effectful then GuardVisit child [FreshNames.name "brk" n] else body = []) ∧
            ∀ xs, GuardVisit child xs → ∀ x ∈ xs, ReservedOrigin incoming n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let incoming := { outer with inLoop := inside }
  let cond : RawExpr := if effectful then .binop .lt (.incDec .postInc (.name "i")) (.num 1) else .bool true
  let input := RawStmt.whileLoop {} cond []
  let delta := if effectful then 1 else 0
  have parent : ∃ head outgoing,
      ((((lowerStmt none input).run incoming).run sc).run (locals, n)).run memo =
        .ok ((((head, []), outgoing), (locals, n + delta)), memo) := by
    cases inside
    all_goals
      cases effectful with
      | false =>
        exact ⟨_, _, by
          rw [loop_stmt_dispatch none input rfl, LowerKernel.fixed.2.2,
            Solidity.Correctness.Lowering.Total.Coverage.loopStep_finish _ _ none input
              (by simp [input, cond, LowerKernel.loopGuard, LowerKernel.loopParts, RawExpr.hasIncDec, RawExpr.any])]
          rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
          rfl⟩
      | true =>
        exact ⟨_, _, by
          rw [loop_stmt_dispatch none input rfl, LowerKernel.fixed.2.2,
            Solidity.Correctness.Lowering.Total.Coverage.loopStep_rewrite _ _ none input
              (by simp [input, cond, LowerKernel.loopGuard, LowerKernel.loopParts, RawExpr.hasIncDec, RawExpr.any]),
            LowerKernel.fixed.2.2, Solidity.Correctness.Lowering.Total.Coverage.loopStep_finish _ _ none _
              (by simp [input, cond, LowerKernel.loopGuard, LowerKernel.loopRewrite,
                LowerKernel.loopParts, RawExpr.hasIncDec, RawExpr.any])]
          rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
          rfl⟩
  obtain ⟨head, outgoing, run⟩ := parent
  have grow : n ≤ n + delta := by cases effectful <;> simp [delta]
  have headR : SpineHead none sc names start input head [] incoming outgoing
      (locals, n) (locals, n + delta) memo memo :=
    ⟨run, rfl, rfl, grow, Nat.le_refl _, grow⟩
  let tail : ListSpine none sc names start [] outgoing (locals, n + delta) memo
      [] [] outgoing (locals, n + delta) memo := .nil grow
  let receipt : ListSpine none sc names start [input] incoming (locals, n) memo
      [head] [] outgoing (locals, n + delta) memo := .quiet headR rfl tail
  have seen : HeadVisit receipt headR := .hereQuiet (quiet := rfl) headR tail
  have frontier := HeadVisit.loop_body_spine (shape := rfl) seen
  have guard : LowerKernel.loopGuard input = effectful := by
    cases effectful <;> simp [input, cond, LowerKernel.loopGuard, LowerKernel.loopParts, RawExpr.hasIncDec, RawExpr.any]
  simp only [guard] at frontier
  obtain ⟨_, body, kinds, flags, st, bodyMemo, _, _, _, child, origins⟩ := frontier
  have actual := child.run
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)] at actual
  cases effectful with
  | false =>
    change Except.ok ((((([] : List RawStmt), []), entry incoming), (locals, n)), memo) = _ at actual
    simp only [Except.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨⟨⟨⟨hb, hk⟩, hf⟩, hs⟩, hm⟩
    subst body kinds flags st bodyMemo
    exact ⟨head, outgoing, run, [], [], entry incoming, child, rfl, origins⟩
  | true =>
    let b := FreshNames.name "brk" n
    let final := { entry incoming with brk := some b }
    let test := RawExpr.unop .not cond
    let lowered : List RawStmt := [.ite test [.setBool b true] [], .ite (spineGuard [b]) [.block []] []]
    change Except.ok ((((lowered, [Abrupt.brk]), final), (locals, n + 1)), memo) = _ at actual
    simp only [Except.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨⟨⟨⟨hb, hk⟩, hf⟩, hs⟩, hm⟩
    subst body kinds flags st bodyMemo
    have floor : ValuesV2.nextIndex names start ≤ n + 1 := Nat.le_succ n
    have firstR : SpineHead none sc names start (.ite test [.brk] []) (.ite test [.setBool b true] [])
        [.brk] (entry incoming) final (locals, n) (locals, n + 1) memo memo := by
      refine ⟨?_, rfl, rfl, Nat.le_succ _, Nat.le_refl _, floor⟩
      rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
      rfl
    have lastR : SpineHead none sc names start (.block []) (.block []) [] final final
        (locals, n + 1) (locals, n + 1) memo memo := by
      refine ⟨?_, rfl, rfl, Nat.le_refl _, floor, floor⟩
      rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
      rfl
    let tailR : ListSpine none sc names start [.block []] final (locals, n + 1) memo
        [.block []] [] final (locals, n + 1) memo := .quiet lastR rfl (.nil floor)
    have guardR : SpineGuard [.brk] final sc (locals, n + 1) memo names start [b] final (n + 1) := by
      refine ⟨rfl, rfl, floor, floor, Nat.le_refl _, ?_, ?_⟩
      · intro x member
        simp only [List.mem_singleton] at member
        subst x
        exact Or.inl ⟨.brk, rfl⟩
      · exact fun k x held => Or.inl ⟨k, held⟩
    have reached : GuardVisit child [b] :=
      .here (abrupt := rfl) (notJump := rfl) (nonempty := rfl) firstR tailR guardR
    exact ⟨head, outgoing, run, lowered, [.brk], final, child, reached, origins⟩

/-- The actual checked refusal is reached after an actual successful
prefix; its child error and visited primitive keep the exact world and root origins. -/
theorem checked_allocating_refusal [FreshNames] (mode : OFMode) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl : LoopFlags := entry outer
    let mid : LoopFlags := { entry outer with brk := some (FreshNames.name "brk" n) }
    let bad : RawStmt := .ret none
    let why := "`return` outside a function's body"
    ((((lowerStmt none (.block [.brk])).run fl).run sc).run (locals, n)).run memo =
      .ok (((((.block [.setBool (FreshNames.name "brk" n) true]), [.brk]), mid), (locals, n + 1)), memo) ∧
    ((((lowerList none [(.block [.brk]), (.checked mode [bad])]).run fl).run sc).run (locals, n)).run memo = .error why ∧
    ((((lowerStmt none (.checked mode [bad])).run mid).run sc).run (locals, n + 1)).run memo = .error why ∧
    ∃ receipt : ListRefusal none sc names start [(.block [.brk]), (.checked mode [bad])] fl (locals, n) memo why,
      (∃ first flags state cache, RefusalVisit receipt first flags state cache ∧
        ((((lowerStmt none first).run flags).run sc).run state).run cache = .error why ∧
        state.1 = locals ∧ cache = memo ∧ n ≤ state.2 ∧
        ValuesV2.nextIndex names start ≤ state.2 ∧
        ∀ k x, selected k flags = some x → ReservedOrigin fl n names x) ∧
      RefusalVisit receipt (.checked mode [bad]) mid (locals, n + 1) memo ∧
      ∃ child : ListRefusal none sc names start [bad] mid (locals, n + 1) memo why,
        ((((lowerList none [bad]).run mid).run sc).run (locals, n + 1)).run memo = .error why ∧
        RefusalVisit child bad mid (locals, n + 1) memo ∧
        ((((lowerStmt none bad).run mid).run sc).run (locals, n + 1)).run memo = .error why ∧
        n ≤ n + 1 ∧ ∀ k x, selected k mid = some x → ReservedOrigin fl n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let fl : LoopFlags := entry outer
  let mid : LoopFlags := { entry outer with brk := some (FreshNames.name "brk" n) }
  let bad : RawStmt := .ret none
  let why := "`return` outside a function's body"
  have floor : ValuesV2.nextIndex names start ≤ n + 1 := Nat.le_succ n
  obtain ⟨prefixR, primitiveBad, _⟩ := allocating_refusal_prefix outer sc locals memo extra start
  have bodyBad : ((((lowerList none [bad]).run mid).run sc).run (locals, n + 1)).run memo = .error why := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl
  have wrapperBad := (checked_error_iff mode none [bad] mid sc (locals, n + 1) memo why).mpr bodyBad
  let tailR : ListRefusal none sc names start [(.checked mode [bad])] mid (locals, n + 1) memo why :=
    .head floor wrapperBad
  let trace : ListRefusal none sc names start [(.block [.brk]), (.checked mode [bad])] fl (locals, n) memo why :=
    .tail prefixR (Or.inr rfl) tailR
  obtain ⟨receipt, frontier⟩ := reserved_refusal_frontier none
    [.block [.brk], .checked mode [bad]] fl sc locals memo why extra start trace.run
  have seen : RefusalVisit receipt (.checked mode [bad]) mid (locals, n + 1) memo :=
    .tail prefixR (Or.inr rfl) (.here floor wrapperBad)
  obtain ⟨parentError, child, childError, follow⟩ := seen.checked_body_refusal
  have nested : RefusalVisit child bad mid (locals, n + 1) memo := .here floor primitiveBad
  have world := follow bad mid (locals, n + 1) memo nested
  exact ⟨prefixR.run, receipt.run, parentError, receipt, frontier, seen, child, childError, nested,
    world.1, world.2.2.2.1, world.2.2.2.2.2⟩

/-- The actual unchecked refusal is reached after an actual successful
prefix; its child error and visited primitive keep the exact world and root origins. -/
theorem unchecked_held_refusal [FreshNames] (alias : String) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl : LoopFlags := { outer with brk := some alias, inLoop := true }
    let mid : LoopFlags := fl
    let bad : RawStmt := .ret none
    let why := "`return` outside a function's body"
    ((((lowerStmt none (.block [.brk])).run fl).run sc).run (locals, n)).run memo =
      .ok (((((.block [.setBool alias true]), [.brk]), mid), (locals, n)), memo) ∧
    ((((lowerList none [(.block [.brk]), (.unchecked [bad])]).run fl).run sc).run (locals, n)).run memo = .error why ∧
    ((((lowerStmt none (.unchecked [bad])).run mid).run sc).run (locals, n)).run memo = .error why ∧
    ∃ receipt : ListRefusal none sc names start [(.block [.brk]), (.unchecked [bad])] fl (locals, n) memo why,
      RefusalVisit receipt (.unchecked [bad]) mid (locals, n) memo ∧
      ∃ child : ListRefusal none sc names start [bad] mid (locals, n) memo why,
        ((((lowerList none [bad]).run mid).run sc).run (locals, n)).run memo = .error why ∧
        RefusalVisit child bad mid (locals, n) memo ∧
        ((((lowerStmt none bad).run mid).run sc).run (locals, n)).run memo = .error why ∧
        n ≤ n ∧ ∀ k x, selected k mid = some x → ReservedOrigin fl n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let fl : LoopFlags := { outer with brk := some alias, inLoop := true }
  let mid : LoopFlags := fl
  let bad : RawStmt := .ret none
  let why := "`return` outside a function's body"
  have floor : ValuesV2.nextIndex names start ≤ n := Nat.le_refl n
  have prefixR : SpineHead none sc names start (.block [.brk]) (.block [.setBool alias true]) [.brk]
      fl mid (locals, n) (locals, n) memo memo := by
    refine ⟨?_, rfl, rfl, Nat.le_refl n, Nat.le_refl _, floor⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  have primitiveBad : ((((lowerStmt none bad).run mid).run sc).run (locals, n)).run memo = .error why := by
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  have bodyBad : ((((lowerList none [bad]).run mid).run sc).run (locals, n)).run memo = .error why := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl
  have wrapperBad := (unchecked_error_iff none [bad] mid sc (locals, n) memo why).mpr bodyBad
  let tailR : ListRefusal none sc names start [(.unchecked [bad])] mid (locals, n) memo why :=
    .head floor wrapperBad
  let receipt : ListRefusal none sc names start [(.block [.brk]), (.unchecked [bad])] fl (locals, n) memo why :=
    .tail prefixR (Or.inr rfl) tailR
  have seen : RefusalVisit receipt (.unchecked [bad]) mid (locals, n) memo :=
    .tail prefixR (Or.inr rfl) (.here floor wrapperBad)
  obtain ⟨parentError, child, childError, follow⟩ := seen.unchecked_body_refusal
  have nested : RefusalVisit child bad mid (locals, n) memo := .here floor primitiveBad
  have world := follow bad mid (locals, n) memo nested
  exact ⟨prefixR.run, receipt.run, parentError, receipt, seen, child, childError, nested,
    world.1, world.2.2.2.1, world.2.2.2.2.2⟩

/-- The actual block refusal is reached after an actual successful
prefix; its child error and visited primitive keep the exact world and root origins. -/
theorem block_refusal_modes [FreshNames] (inside : Bool) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl : LoopFlags := { outer with inLoop := inside }
    let mid : LoopFlags := fl
    let bad : RawStmt := if inside then .ret none else .brk
    let why := if inside then "`return` outside a function's body" else "`break` outside a loop"
    ((((lowerStmt none (.setBool "prefix" true)).run fl).run sc).run (locals, n)).run memo =
      .ok (((((.setBool "prefix" true), []), mid), (locals, n)), memo) ∧
    ((((lowerList none [(.setBool "prefix" true), (.block [bad])]).run fl).run sc).run (locals, n)).run memo = .error why ∧
    ((((lowerStmt none (.block [bad])).run mid).run sc).run (locals, n)).run memo = .error why ∧
    ∃ receipt : ListRefusal none sc names start [(.setBool "prefix" true), (.block [bad])] fl (locals, n) memo why,
      RefusalVisit receipt (.block [bad]) mid (locals, n) memo ∧
      ∃ child : ListRefusal none sc names start [bad] mid (locals, n) memo why,
        ((((lowerList none [bad]).run mid).run sc).run (locals, n)).run memo = .error why ∧
        RefusalVisit child bad mid (locals, n) memo ∧
        ((((lowerStmt none bad).run mid).run sc).run (locals, n)).run memo = .error why ∧
        n ≤ n ∧ ∀ k x, selected k mid = some x → ReservedOrigin fl n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let fl : LoopFlags := { outer with inLoop := inside }
  let mid : LoopFlags := fl
  let bad : RawStmt := if inside then .ret none else .brk
  let why := if inside then "`return` outside a function's body" else "`break` outside a loop"
  have floor : ValuesV2.nextIndex names start ≤ n := Nat.le_refl n
  have prefixR : SpineHead none sc names start (.setBool "prefix" true) (.setBool "prefix" true) []
      fl mid (locals, n) (locals, n) memo memo := by
    refine ⟨?_, rfl, rfl, Nat.le_refl n, Nat.le_refl _, floor⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    cases inside <;> rfl
  have primitiveBad : ((((lowerStmt none bad).run mid).run sc).run (locals, n)).run memo = .error why := by
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    cases inside <;> rfl
  have bodyBad : ((((lowerList none [bad]).run mid).run sc).run (locals, n)).run memo = .error why := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    cases inside <;> rfl
  have wrapperBad := (block_error_iff none [bad] mid sc (locals, n) memo why).mpr bodyBad
  let tailR : ListRefusal none sc names start [(.block [bad])] mid (locals, n) memo why :=
    .head floor wrapperBad
  let receipt : ListRefusal none sc names start [(.setBool "prefix" true), (.block [bad])] fl (locals, n) memo why :=
    .tail prefixR (Or.inr rfl) tailR
  have seen : RefusalVisit receipt (.block [bad]) mid (locals, n) memo :=
    .tail prefixR (Or.inr rfl) (.here floor wrapperBad)
  obtain ⟨parentError, child, childError, follow⟩ := seen.block_body_refusal
  have nested : RefusalVisit child bad mid (locals, n) memo := .here floor primitiveBad
  have world := follow bad mid (locals, n) memo nested
  exact ⟨prefixR.run, receipt.run, parentError, receipt, seen, child, childError, nested,
    world.1, world.2.2.2.1, world.2.2.2.2.2⟩

/-- Actual direct/rewrite loop errors in both nesting modes expose the failing
body call and site. The rewrite reaches that site after its fresh break prefix. -/
theorem while_refusal_frontier [FreshNames] (effectful inside : Bool) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl := { outer with inLoop := inside }
    let cond : RawExpr := if effectful then .binop .lt (.incDec .postInc (.name "i")) (.num 1) else .bool true
    let input := RawStmt.whileLoop {} cond [.ret none]
    let target := if effectful then LowerKernel.loopRewrite input else input
    let bad : RawStmt := if effectful then .block [.ret none] else .ret none
    let mid := if effectful then { entry fl with brk := some (FreshNames.name "brk" n) } else entry fl
    let delta := if effectful then 1 else 0
    let why := "`return` outside a function's body"
    ((((lowerList none [input]).run fl).run sc).run (locals, n)).run memo = .error why ∧
    ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo = .error why ∧
    ((((lowerLoop none target).run fl).run sc).run (locals, n)).run memo = .error why ∧
    ∃ receipt : ListRefusal none sc names start [input] fl (locals, n) memo why,
      RefusalVisit receipt input fl (locals, n) memo ∧
      ∃ child : ListRefusal none sc names start (LowerKernel.loopBody target) (entry fl) (locals, n) memo why,
        ((((lowerList none (LowerKernel.loopBody target)).run (entry fl)).run sc).run (locals, n)).run memo = .error why ∧
        RefusalVisit child bad mid (locals, n + delta) memo ∧
        ((((lowerStmt none bad).run mid).run sc).run (locals, n + delta)).run memo = .error why ∧
        n ≤ n + delta ∧ ∀ k x, selected k mid = some x → ReservedOrigin fl n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let fl := { outer with inLoop := inside }
  let cond : RawExpr := if effectful then .binop .lt (.incDec .postInc (.name "i")) (.num 1) else .bool true
  let input := RawStmt.whileLoop {} cond [.ret none]
  let target := if effectful then LowerKernel.loopRewrite input else input
  let bad : RawStmt := if effectful then .block [.ret none] else .ret none
  let mid := if effectful then { entry fl with brk := some (FreshNames.name "brk" n) } else entry fl
  let delta := if effectful then 1 else 0
  let why := "`return` outside a function's body"
  have guard : LowerKernel.loopGuard input = effectful := by
    cases effectful <;> simp [input, cond, LowerKernel.loopGuard, LowerKernel.loopParts, RawExpr.hasIncDec, RawExpr.any]
  have direct : LowerKernel.loopGuard target = false := by
    cases effectful <;> simp [target, input, cond, LowerKernel.loopGuard, LowerKernel.loopRewrite,
      LowerKernel.loopParts, RawExpr.hasIncDec, RawExpr.any]
  have bodyError : ((((lowerList none (LowerKernel.loopBody target)).run (entry fl)).run sc).run
      (locals, n)).run memo = .error why := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    cases effectful <;> rfl
  have targetError := (loop_error_iff none target fl sc (locals, n) memo why).mpr
    (by simpa only [direct, Bool.false_eq_true, ↓reduceIte] using bodyError)
  have loopError : ((((lowerLoop none input).run fl).run sc).run (locals, n)).run memo = .error why := by
    apply (loop_error_iff none input fl sc (locals, n) memo why).mpr
    cases effectful with
    | false => simpa only [guard, Bool.false_eq_true, ↓reduceIte] using bodyError
    | true => simpa only [guard, ↓reduceIte] using targetError
  have parentError : ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo = .error why := by
    rw [loop_stmt_dispatch none input rfl]
    exact loopError
  let receipt : ListRefusal none sc names start [input] fl (locals, n) memo why :=
    .head (Nat.le_refl _) parentError
  have seen : RefusalVisit receipt input fl (locals, n) memo := .here (Nat.le_refl _) parentError
  have frontier := RefusalVisit.loop_body_refusal (shape := rfl) seen
  simp only [guard] at frontier
  obtain ⟨_, actualTarget, child, childError, follow⟩ := frontier
  have failed : ((((lowerStmt none bad).run mid).run sc).run (locals, n + delta)).run memo = .error why := by
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    cases effectful <;> rfl
  have nested : RefusalVisit child bad mid (locals, n + delta) memo := by
    cases effectful with
    | false => exact .here (Nat.le_refl _) failed
    | true =>
      let b := FreshNames.name "brk" n
      let test := RawExpr.unop .not cond
      have floor : ValuesV2.nextIndex names start ≤ n + 1 := Nat.le_succ n
      have firstR : SpineHead none sc names start (.ite test [.brk] []) (.ite test [.setBool b true] [])
          [.brk] (entry fl) mid (locals, n) (locals, n + 1) memo memo := by
        refine ⟨?_, rfl, rfl, Nat.le_succ _, Nat.le_refl _, floor⟩
        rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
        rfl
      exact .tail firstR (Or.inr rfl) (.here floor failed)
  have world := follow bad mid (locals, n + delta) memo nested
  exact ⟨receipt.run, parentError, actualTarget, receipt, seen, child, childError, nested,
    world.1, world.2.2.2.1, world.2.2.2.2.2⟩

/-- The actual then refusal in either loop mode visits its bad statement at
exactly the parent input world, with arbitrary held slots and reservation setup. -/
theorem ite_then_refusal_frontier [FreshNames] (inside : Bool) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl := { outer with inLoop := inside }
    let bad : RawStmt := if inside then .ret none else .brk
    let why := if inside then "`return` outside a function's body" else "`break` outside a loop"
    let input := RawStmt.ite (.bool false) [bad] [.setBool "unvisited" true]
    ((((lowerList none [input]).run fl).run sc).run (locals, n)).run memo = .error why ∧
    ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo = .error why ∧
    ∃ receipt : ListRefusal none sc names start [input] fl (locals, n) memo why,
      RefusalVisit receipt input fl (locals, n) memo ∧
      ∃ child : ListRefusal none sc names start [bad] fl (locals, n) memo why,
        ((((lowerList none [bad]).run fl).run sc).run (locals, n)).run memo = .error why ∧
        RefusalVisit child bad fl (locals, n) memo ∧
        ((((lowerStmt none bad).run fl).run sc).run (locals, n)).run memo = .error why ∧
        ∀ k x, selected k fl = some x → ReservedOrigin fl n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let fl := { outer with inLoop := inside }
  let bad : RawStmt := if inside then .ret none else .brk
  let why := if inside then "`return` outside a function's body" else "`break` outside a loop"
  let input := RawStmt.ite (.bool false) [bad] [.setBool "unvisited" true]
  have badRun : ((((lowerStmt none bad).run fl).run sc).run (locals, n)).run memo = .error why := by
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    cases inside <;> rfl
  have thenError : ((((lowerList none [bad]).run fl).run sc).run (locals, n)).run memo = .error why :=
    (ListRefusal.head (ss := []) (names := names) (start := start) (Nat.le_refl _) badRun).run
  have parentError := (ite_error_iff none (.bool false) [bad] [.setBool "unvisited" true]
    fl sc (locals, n) memo why).mpr (Or.inl thenError)
  let receipt : ListRefusal none sc names start [input] fl (locals, n) memo why :=
    .head (Nat.le_refl _) parentError
  have seen : RefusalVisit receipt input fl (locals, n) memo := .here (Nat.le_refl _) parentError
  obtain ⟨actual, body, flags, state, cache, choice, child, childError, follow⟩ := seen.ite_branch_refusal
  rcases choice with ⟨hb, hf, hs, hm⟩ | ⟨lowered, kinds, rfl, prefixRun, _⟩
  · subst body flags state cache
    have nested : RefusalVisit child bad fl (locals, n) memo := .here (Nat.le_refl _) badRun
    have world := follow bad fl (locals, n) memo nested
    exact ⟨receipt.run, actual, receipt, seen, child, childError, nested, world.1, world.2.2.2.2.2⟩
  · rw [thenError] at prefixRun
    cases prefixRun

/-- An actual successful then-prefix allocates or reuses an arbitrary break
spelling before the else refusal, retaining its spine and exact resulting world. -/
theorem ite_else_refusal_frontier [FreshNames] (held : Bool) (alias : String) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl := { outer with brk := if held then some alias else none, inLoop := true }
    let b := if held then alias else FreshNames.name "brk" n
    let mid := { fl with brk := some b }
    let delta := if held then 0 else 1
    let t := [RawStmt.block [.brk]]
    let output := [RawStmt.block [.setBool b true]]
    let input := RawStmt.ite (.bool true) t [.ret none]
    let why := "`return` outside a function's body"
    ((((lowerList none t).run fl).run sc).run (locals, n)).run memo =
      .ok ((((output, [.brk]), mid), (locals, n + delta)), memo) ∧
    ((((lowerList none [input]).run fl).run sc).run (locals, n)).run memo = .error why ∧
    ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo = .error why ∧
    ∃ receipt : ListRefusal none sc names start [input] fl (locals, n) memo why,
      RefusalVisit receipt input fl (locals, n) memo ∧
      ListSpine none sc names start t fl (locals, n) memo output [.brk] mid (locals, n + delta) memo ∧
      ∃ child : ListRefusal none sc names start [.ret none] mid (locals, n + delta) memo why,
        ((((lowerList none [.ret none]).run mid).run sc).run (locals, n + delta)).run memo = .error why ∧
        RefusalVisit child (.ret none) mid (locals, n + delta) memo ∧
        ((((lowerStmt none (.ret none)).run mid).run sc).run (locals, n + delta)).run memo = .error why ∧
        n ≤ n + delta ∧ ∀ k x, selected k mid = some x → ReservedOrigin fl n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let fl := { outer with brk := if held then some alias else none, inLoop := true }
  let b := if held then alias else FreshNames.name "brk" n
  let mid := { fl with brk := some b }
  let delta := if held then 0 else 1
  let t := [RawStmt.block [.brk]]
  let output := [RawStmt.block [.setBool b true]]
  let input := RawStmt.ite (.bool true) t [.ret none]
  let why := "`return` outside a function's body"
  have prefixRun : ((((lowerList none t).run fl).run sc).run (locals, n)).run memo =
      .ok ((((output, [.brk]), mid), (locals, n + delta)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    cases held <;> rfl
  have badRun : ((((lowerStmt none (.ret none)).run mid).run sc).run (locals, n + delta)).run memo = .error why := by
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  have floor : ValuesV2.nextIndex names start ≤ n + delta := Nat.le_add_right n delta
  have elseError : ((((lowerList none [.ret none]).run mid).run sc).run (locals, n + delta)).run memo = .error why :=
    (ListRefusal.head (ss := []) floor badRun).run
  have parentError := (ite_error_iff none (.bool true) t [.ret none] fl sc (locals, n) memo why).mpr
    (Or.inr ⟨output, [.brk], mid, (locals, n + delta), memo, prefixRun, elseError⟩)
  let receipt : ListRefusal none sc names start [input] fl (locals, n) memo why :=
    .head (Nat.le_refl _) parentError
  have seen : RefusalVisit receipt input fl (locals, n) memo := .here (Nat.le_refl _) parentError
  obtain ⟨actual, body, flags, state, cache, choice, child, childError, follow⟩ := seen.ite_branch_refusal
  rcases choice with ⟨rfl, rfl, rfl, rfl⟩ | ⟨lowered, kinds, rfl, prefixActual, spine⟩
  · rw [prefixRun] at childError
    cases childError
  · rw [prefixRun] at prefixActual
    cases prefixActual
    have nested : RefusalVisit child (.ret none) mid (locals, n + delta) memo := .here floor badRun
    have world := follow (.ret none) mid (locals, n + delta) memo nested
    exact ⟨prefixRun, receipt.run, actual, receipt, seen, spine, child, childError, nested,
      world.1, world.2.2.2.1, world.2.2.2.2.2⟩

/-- Both actual branches reach a guard: the first allocates or reuses a break
name and the second reuses it, with exact parent/branch output and full worlds. -/
theorem ite_guarded_branch_frontier [FreshNames] (held : Bool) (alias : String) (outer : LoopFlags)
    (cond : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo)
    (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl := { outer with brk := if held then some alias else none, inLoop := true }
    let b := if held then alias else FreshNames.name "brk" n
    let mid := { fl with brk := some b }
    let delta := if held then 0 else 1
    let body : List RawStmt := [.block [.brk], .setBool "tick" true]
    let lowered : List RawStmt := [.block [.setBool b true], .ite (spineGuard [b]) [.setBool "tick" true] []]
    let input := RawStmt.ite cond body body
    let output := RawStmt.ite cond lowered lowered
    ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo =
      .ok ((((output, [.brk]), mid), (locals, n + delta)), memo) ∧
    ((((lowerList none [input]).run fl).run sc).run (locals, n)).run memo =
      .ok (((([output], [.brk]), mid), (locals, n + delta)), memo) ∧
    ((((lowerList none body).run fl).run sc).run (locals, n)).run memo =
      .ok ((((lowered, [.brk]), mid), (locals, n + delta)), memo) ∧
    ((((lowerList none body).run mid).run sc).run (locals, n + delta)).run memo =
      .ok ((((lowered, [.brk]), mid), (locals, n + delta)), memo) ∧
    ∃ left : ListSpine none sc names start body fl (locals, n) memo lowered [.brk] mid (locals, n + delta) memo,
      ∃ right : ListSpine none sc names start body mid (locals, n + delta) memo lowered [.brk] mid (locals, n + delta) memo,
        GuardVisit left [b] ∧ GuardVisit right [b] ∧ ReservedOrigin fl n names b ∧
        (∀ xs, GuardVisit left xs → ∀ x ∈ xs, ReservedOrigin fl n names x) ∧
        (∀ xs, GuardVisit right xs → ∀ x ∈ xs, ReservedOrigin fl n names x) := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let fl := { outer with brk := if held then some alias else none, inLoop := true }
  let b := if held then alias else FreshNames.name "brk" n
  let mid := { fl with brk := some b }
  let delta := if held then 0 else 1
  let body : List RawStmt := [.block [.brk], .setBool "tick" true]
  let lowered : List RawStmt := [.block [.setBool b true], .ite (spineGuard [b]) [.setBool "tick" true] []]
  let input := RawStmt.ite cond body body
  let output := RawStmt.ite cond lowered lowered
  have grow : n ≤ n + delta := Nat.le_add_right n delta
  have thenRun : ((((lowerList none body).run fl).run sc).run (locals, n)).run memo =
      .ok ((((lowered, [.brk]), mid), (locals, n + delta)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    cases held <;> rfl
  have elseRun : ((((lowerList none body).run mid).run sc).run (locals, n + delta)).run memo =
      .ok ((((lowered, [.brk]), mid), (locals, n + delta)), memo) := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl
  have parentRun := (ite_run_success_iff none cond body body output [.brk] fl mid sc
    (locals, n) (locals, n + delta) memo memo).mpr
      ⟨lowered, lowered, [.brk], [.brk], mid, (locals, n + delta), memo, thenRun, elseRun, rfl, rfl⟩
  have headR : SpineHead none sc names start input output [.brk] fl mid
      (locals, n) (locals, n + delta) memo memo :=
    ⟨parentRun, rfl, rfl, grow, Nat.le_refl _, grow⟩
  let nilTail : ListSpine none sc names start [] mid (locals, n + delta) memo [] [] mid (locals, n + delta) memo := .nil grow
  let parent : ListSpine none sc names start [input] fl (locals, n) memo [output] [.brk] mid (locals, n + delta) memo :=
    .emptyTail headR rfl rfl nilTail
  have seen : HeadVisit parent headR := .hereEmpty (abrupt := rfl) (notJump := rfl) headR nilTail
  obtain ⟨actual, t', e', a, other, flags, st, cache, ht, he, _shape, _metadata, left, right, rootsL, rootsR⟩ :=
    seen.ite_branch_spines
  rw [thenRun] at ht
  cases ht
  rw [elseRun] at he
  cases he
  have first : SpineHead none sc names start (.block [.brk]) (.block [.setBool b true]) [.brk]
      fl mid (locals, n) (locals, n + delta) memo memo := by
    refine ⟨?_, rfl, rfl, grow, Nat.le_refl _, grow⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    cases held <;> rfl
  have second : SpineHead none sc names start (.block [.brk]) (.block [.setBool b true]) [.brk]
      mid mid (locals, n + delta) (locals, n + delta) memo memo := by
    refine ⟨?_, rfl, rfl, Nat.le_refl _, grow, grow⟩
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  have tick : SpineHead none sc names start (.setBool "tick" true) (.setBool "tick" true) []
      mid mid (locals, n + delta) (locals, n + delta) memo memo :=
    ⟨by rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]; rfl,
      rfl, rfl, Nat.le_refl _, grow, grow⟩
  let tail : ListSpine none sc names start [.setBool "tick" true] mid (locals, n + delta) memo
      [.setBool "tick" true] [] mid (locals, n + delta) memo := .quiet tick rfl nilTail
  have guardR : SpineGuard [.brk] mid sc (locals, n + delta) memo names start [b] mid (n + delta) := by
    refine ⟨rfl, rfl, grow, grow, Nat.le_refl _, ?_, ?_⟩
    · intro x member
      simp only [List.mem_singleton] at member
      subst x
      exact Or.inl ⟨.brk, rfl⟩
    · exact fun k x kept => Or.inl ⟨k, kept⟩
  have visitL : GuardVisit left [b] := .here (abrupt := rfl) (notJump := rfl) (nonempty := rfl) first tail guardR
  have visitR : GuardVisit right [b] := .here (abrupt := rfl) (notJump := rfl) (nonempty := rfl) second tail guardR
  exact ⟨actual, parent.run, thenRun, elseRun, left, right, visitL, visitR,
    rootsR [b] visitR b (by simp), rootsL, rootsR⟩

/-- Empty conditional branches in either loop mode retain the actual parent
result and both branch calls with arbitrary flags, reader, locals and memo. -/
theorem ite_empty_branch_threading [FreshNames] (fl : LoopFlags) (cond : RawExpr)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let input := RawStmt.ite cond [] []
    ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo =
      .ok ((((input, []), fl), (locals, n)), memo) ∧
    ((((lowerList none [input]).run fl).run sc).run (locals, n)).run memo =
      .ok (((([input], []), fl), (locals, n)), memo) ∧
    ((((lowerList none []).run fl).run sc).run (locals, n)).run memo =
      .ok (((([], []), fl), (locals, n)), memo) ∧
    ∃ _left : ListSpine none sc names start [] fl (locals, n) memo [] [] fl (locals, n) memo,
      ∃ _right : ListSpine none sc names start [] fl (locals, n) memo [] [] fl (locals, n) memo,
        ((((lowerList none []).run fl).run sc).run (locals, n)).run memo =
          .ok (((([], []), fl), (locals, n)), memo) := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let input := RawStmt.ite cond [] []
  let emptyR : ListSpine none sc names start [] fl (locals, n) memo [] [] fl (locals, n) memo := .nil (Nat.le_refl _)
  have parentRun := (ite_run_success_iff none cond [] [] input [] fl fl sc
    (locals, n) (locals, n) memo memo).mpr
      ⟨[], [], [], [], fl, (locals, n), memo, emptyR.run, emptyR.run, rfl,
        by cases fl.inLoop <;> rfl⟩
  have headR : SpineHead none sc names start input input [] fl fl (locals, n) (locals, n) memo memo :=
    ⟨parentRun, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  let parent : ListSpine none sc names start [input] fl (locals, n) memo [input] [] fl (locals, n) memo :=
    .quiet headR rfl emptyR
  have seen : HeadVisit parent headR := .hereQuiet (quiet := rfl) headR emptyR
  obtain ⟨actual, t', e', a, b, flags, st, cache, ht, he, _shape, _metadata, left, right, _, _⟩ :=
    seen.ite_branch_spines
  rw [emptyR.run] at ht
  cases ht
  rw [emptyR.run] at he
  cases he
  exact ⟨actual, parent.run, emptyR.run, left, right, emptyR.run⟩

private theorem allocating_try_clause [FreshNames] (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (n : Nat) :
    let fl := { outer with inLoop := false }
    ∃ lowered kinds,
      ((((lowerList none [.loop {} (.bool true) [.brk]]).run fl).run sc).run (locals, n)).run memo =
        .ok ((((lowered, kinds), fl), (locals, n + 1)), memo) := by
  refine ⟨?lowered, [], ?_⟩
  rotate_left
  rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
  rfl

/-- All four actual try clause positions refuse after zero to three allocating
nested-loop prefixes, preserving arbitrary outer aliases and the exact input world. -/
theorem try_clause_refusal_frontier [FreshNames] (high low : Bool) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl := { outer with inLoop := false }
    let passed : List RawStmt := [.loop {} (.bool true) [.brk]]
    let failed : List RawStmt := [.brk]
    let ok := if high || low then passed else failed
    let err := if high then passed else failed
    let pnc := if high && low then passed else failed
    let delta := if high then (if low then 3 else 2) else (if low then 1 else 0)
    let input := RawStmt.tryCall (.name "receiver") "f" [] [] ok err none pnc failed
    let why := "`break` outside a loop"
    ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo = .error why ∧
    ((((lowerList none [input]).run fl).run sc).run (locals, n)).run memo = .error why ∧
    ∃ receipt : ListRefusal none sc names start [input] fl (locals, n) memo why,
      RefusalVisit receipt input fl (locals, n) memo ∧
      ∃ child : ClauseRefusal none sc names start why [ok, err, pnc, failed] fl (locals, n) memo,
        ClauseRefusalVisit child .brk fl (locals, n + delta) memo ∧
        ((((lowerStmt none .brk).run fl).run sc).run (locals, n + delta)).run memo = .error why ∧
        n ≤ n + delta ∧ ValuesV2.nextIndex names start ≤ n + delta ∧
        ∀ k x, selected k fl = some x → ReservedOrigin fl n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let fl := { outer with inLoop := false }
  let passed : List RawStmt := [.loop {} (.bool true) [.brk]]
  let failed : List RawStmt := [.brk]
  let ok := if high || low then passed else failed
  let err := if high then passed else failed
  let pnc := if high && low then passed else failed
  let delta := if high then (if low then 3 else 2) else (if low then 1 else 0)
  let input := RawStmt.tryCall (.name "receiver") "f" [] [] ok err none pnc failed
  let why := "`break` outside a loop"
  have grow0 : ValuesV2.nextIndex names start ≤ n := Nat.le_refl _
  have grow1 : ValuesV2.nextIndex names start ≤ n + 1 := Nat.le_succ n
  have grow2 : ValuesV2.nextIndex names start ≤ n + 1 + 1 := Nat.le_trans grow1 (Nat.le_succ _)
  have grow3 : ValuesV2.nextIndex names start ≤ n + 1 + 1 + 1 := Nat.le_trans grow2 (Nat.le_succ _)
  obtain ⟨out0, ab0, run0⟩ := allocating_try_clause outer sc locals memo n
  obtain ⟨out1, ab1, run1⟩ := allocating_try_clause outer sc locals memo (n + 1)
  obtain ⟨out2, ab2, run2⟩ := allocating_try_clause outer sc locals memo (n + 1 + 1)
  let prefix0 := list_spine_of_run none passed out0 ab0 fl fl sc (locals, n) (locals, n + 1)
    memo memo names start grow0 run0
  let prefix1 := list_spine_of_run none passed out1 ab1 fl fl sc (locals, n + 1) (locals, n + 1 + 1)
    memo memo names start grow1 run1
  let prefix2 := list_spine_of_run none passed out2 ab2 fl fl sc (locals, n + 1 + 1) (locals, n + 1 + 1 + 1)
    memo memo names start grow2 run2
  have badRun (counter : Nat) : ((((lowerStmt none .brk).run fl).run sc).run (locals, counter)).run memo = .error why := by
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  have parentError : ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo = .error why := by
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    cases high <;> cases low <;> rfl
  let receipt : ListRefusal none sc names start [input] fl (locals, n) memo why := .head grow0 parentError
  have seen : RefusalVisit receipt input fl (locals, n) memo := .here grow0 parentError
  obtain ⟨actual, frontier⟩ := seen.try_clause_refusal
  rcases frontier with ⟨impossible, _, _⟩ | ⟨_, child, _first, follow⟩
  · cases impossible
  · have nested : ClauseRefusalVisit child .brk fl (locals, n + delta) memo := by
      cases high <;> cases low
      · exact .here (.head grow0 (badRun n)) (.here grow0 (badRun n))
      · exact .next prefix0 (.here (.head grow1 (badRun (n + 1))) (.here grow1 (badRun (n + 1))))
      · exact .next prefix0 (.next prefix1
          (.here (.head grow2 (badRun (n + 1 + 1))) (.here grow2 (badRun (n + 1 + 1)))))
      · exact .next prefix0 (.next prefix1 (.next prefix2
          (.here (.head grow3 (badRun (n + 1 + 1 + 1))) (.here grow3 (badRun (n + 1 + 1 + 1))))))
    have world := follow .brk fl (locals, n + delta) memo nested
    exact ⟨actual, receipt.run, receipt, seen, child, nested, world.1,
      world.2.2.2.1, world.2.2.2.2.1, world.2.2.2.2.2⟩

/-- The immediate try error is exactly the classifier-true outcome. This checks
the actual decision without assuming an answer for the opaque partial traversal. -/
theorem try_classifier_error_iff [FreshNames] (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl := { outer with inLoop := true }
    let input := RawStmt.tryCall (.name "receiver") "f" [] [] [.brk] [] none [] []
    ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo =
      .error "`break`, `continue` or `return` inside `try` inside a loop" ↔ input.hasJump = true := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let fl := { outer with inLoop := true }
  let input := RawStmt.tryCall (.name "receiver") "f" [] [] [.brk] [] none [] []
  have outside : ((((lowerList none [.brk]).run ({} : LoopFlags)).run sc).run (locals, n)).run memo =
      .error "`break` outside a loop" := by
    rw [← Solidity.Correctness.Lowering.Total.derive_list_eq_lowerList _ none _ (Nat.lt_succ_self _)]
    rfl
  change ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo =
    .error "`break`, `continue` or `return` inside `try` inside a loop" ↔ input.hasJump = true
  rw [try_error_clauses_iff]
  constructor
  · rintro (rejected | ⟨_, bad | ⟨_, _, _, _, _, prefixRun, _⟩⟩)
    · exact rejected.2.1
    · change ((((lowerList none [.brk]).run ({} : LoopFlags)).run sc).run (locals, n)).run memo = _ at bad
      rw [outside] at bad
      simp at bad
    · change ((((lowerList none [.brk]).run ({} : LoopFlags)).run sc).run (locals, n)).run memo = _ at prefixRun
      rw [outside] at prefixRun
      cases prefixRun
  · intro jump
    exact Or.inl ⟨rfl, jump, rfl⟩

private theorem allocating_try_head [FreshNames] (outer : LoopFlags) (sc : ElabScope)
    (locals : ECtx) (memo : CallMemo) (names : List String) (start n : Nat)
    (floor : ValuesV2.nextIndex names start ≤ n) :
    let fl := { outer with inLoop := false }
    ∃ out, SpineHead none sc names start (.loop {} (.bool true) [.brk]) out []
      fl fl (locals, n) (locals, n + 1) memo memo := by
  have actual : ∃ out, ((((lowerStmt none (.loop {} (.bool true) [.brk])).run
      { outer with inLoop := false }).run sc).run (locals, n)).run memo =
        .ok ((((out, []), { outer with inLoop := false }), (locals, n + 1)), memo) := by
    refine ⟨?out, ?_⟩
    rotate_left
    rw [← Solidity.Correctness.Lowering.Total.derive_stmt_eq_lowerStmt _ none _ (Nat.lt_succ_self _)]
    rfl
  obtain ⟨out, run⟩ := actual
  exact ⟨out, run, rfl, rfl, Nat.le_succ _, floor, Nat.le_trans floor (Nat.le_succ _)⟩

/-- Every successful try clause is actually lowered in sequence. A query selects
any one of four allocating heads, retaining its exact input/output caller worlds. -/
theorem try_success_clause_frontier [FreshNames] (high low : Bool) (outer : LoopFlags)
    (sc : ElabScope) (locals : ECtx) (memo : CallMemo) (extra : List String) (start : Nat) :
    let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
    let n := ValuesV2.nextIndex names start
    let fl := { outer with inLoop := false }
    let source := RawStmt.loop {} (.bool true) [.brk]
    let body := [source]
    let input := RawStmt.tryCall (.name "receiver") "f" [] [] body body none body body
    let delta := if high then (if low then 3 else 2) else (if low then 1 else 0)
    ∃ out0 out1 out2 out3,
      let output := RawStmt.tryCall (.name "receiver") "f" [] [] [out0] [out1] none [out2] [out3]
      ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo =
        .ok ((((output, []), fl), (locals, n + 4)), memo) ∧
      ((((lowerList none [input]).run fl).run sc).run (locals, n)).run memo =
        .ok (((([output], []), fl), (locals, n + 4)), memo) ∧
      ∃ child : ClauseSpine none sc names start [body, body, body, body] fl (locals, n) memo
          [[out0], [out1], [out2], [out3]] fl (locals, n + 4) memo,
        ∃ out, ∃ visit : SpineHead none sc names start source out [] fl fl
            (locals, n + delta) (locals, n + delta + 1) memo memo,
          ClauseHeadVisit child visit ∧
          ((((lowerStmt none source).run fl).run sc).run (locals, n + delta)).run memo =
            .ok ((((out, []), fl), (locals, n + delta + 1)), memo) ∧
          n ≤ n + delta ∧ n ≤ n + delta + 1 ∧
          ValuesV2.nextIndex names start ≤ n + delta ∧
          ValuesV2.nextIndex names start ≤ n + delta + 1 ∧
          ∀ k x, selected k fl = some x → ReservedOrigin fl n names x := by
  let names := Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames extra sc locals
  let n := ValuesV2.nextIndex names start
  let fl := { outer with inLoop := false }
  let source := RawStmt.loop {} (.bool true) [.brk]
  let body := [source]
  let input := RawStmt.tryCall (.name "receiver") "f" [] [] body body none body body
  let delta := if high then (if low then 3 else 2) else (if low then 1 else 0)
  have floor0 : ValuesV2.nextIndex names start ≤ n := Nat.le_refl _
  have floor1 : ValuesV2.nextIndex names start ≤ n + 1 := Nat.le_succ _
  have floor2 : ValuesV2.nextIndex names start ≤ n + 1 + 1 := Nat.le_trans floor1 (Nat.le_succ _)
  have floor3 : ValuesV2.nextIndex names start ≤ n + 1 + 1 + 1 := Nat.le_trans floor2 (Nat.le_succ _)
  have floor4 : ValuesV2.nextIndex names start ≤ n + 4 := Nat.le_trans floor3 (Nat.le_succ _)
  obtain ⟨out0, h0⟩ := allocating_try_head outer sc locals memo names start n floor0
  obtain ⟨out1, h1⟩ := allocating_try_head outer sc locals memo names start (n + 1) floor1
  obtain ⟨out2, h2⟩ := allocating_try_head outer sc locals memo names start (n + 1 + 1) floor2
  obtain ⟨out3, h3⟩ := allocating_try_head outer sc locals memo names start (n + 1 + 1 + 1) floor3
  let c0 : ListSpine none sc names start body fl (locals, n) memo [out0] [] fl (locals, n + 1) memo := .quiet h0 rfl (.nil floor1)
  let c1 : ListSpine none sc names start body fl (locals, n + 1) memo [out1] [] fl (locals, n + 1 + 1) memo := .quiet h1 rfl (.nil floor2)
  let c2 : ListSpine none sc names start body fl (locals, n + 1 + 1) memo [out2] [] fl (locals, n + 1 + 1 + 1) memo := .quiet h2 rfl (.nil floor3)
  let c3 : ListSpine none sc names start body fl (locals, n + 1 + 1 + 1) memo [out3] [] fl (locals, n + 4) memo := .quiet h3 rfl (.nil floor4)
  let output := RawStmt.tryCall (.name "receiver") "f" [] [] [out0] [out1] none [out2] [out3]
  have parentRun : ((((lowerStmt none input).run fl).run sc).run (locals, n)).run memo =
      .ok ((((output, []), fl), (locals, n + 4)), memo) := by
    apply (try_success_action_iff none (.name "receiver") "f" [] [] body body none body body
      output [] fl fl sc (locals, n) (locals, n + 4) memo memo).mpr
    refine ⟨(by intro impossible; cases impossible), fl, ?_, rfl⟩
    simp only [show fl.inLoop = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_ok _ _ fl fl sc (locals, n) (locals, n + 1) memo memo _ c0.run]
    rw [run_bind_ok _ _ fl fl sc (locals, n + 1) (locals, n + 1 + 1) memo memo _ c1.run]
    rw [run_bind_ok _ _ fl fl sc (locals, n + 1 + 1) (locals, n + 1 + 1 + 1) memo memo _ c2.run]
    rw [run_bind_ok _ _ fl fl sc (locals, n + 1 + 1 + 1) (locals, n + 4) memo memo _ c3.run]
    rfl
  have headR : SpineHead none sc names start input output [] fl fl (locals, n) (locals, n + 4) memo memo :=
    ⟨parentRun, rfl, rfl, Nat.le_add_right n 4, floor0, floor4⟩
  let parent : ListSpine none sc names start [input] fl (locals, n) memo [output] [] fl (locals, n + 4) memo :=
    .quiet headR rfl (.nil floor4)
  have seen : HeadVisit parent headR := .hereQuiet (quiet := rfl) headR (.nil floor4)
  obtain ⟨actual, ok', err', pnc', other', flags, shape, _metadata, restored, _allowed, child, follow⟩ :=
    seen.try_clause_spines
  simp [output, RawStmt.tryCall.injEq] at shape
  rcases shape with ⟨hOk, hErr, hPnc, hOther⟩
  subst ok' err' pnc' other'
  have flagsEq : flags = fl := restored.symm
  subst flags
  let tail3 := ClauseSpine.next c3 ClauseSpine.nil
  let tail2 := ClauseSpine.next c2 tail3
  let tail1 := ClauseSpine.next c1 tail2
  have reached : ∃ out, ∃ visit : SpineHead none sc names start source out [] fl fl
      (locals, n + delta) (locals, n + delta + 1) memo memo, ClauseHeadVisit child visit := by
    cases high <;> cases low
    · exact ⟨out0, h0, .here c0 tail1 (.hereQuiet (quiet := rfl) h0 (.nil floor1))⟩
    · exact ⟨out1, h1, .next c0 (.here c1 tail2 (.hereQuiet (quiet := rfl) h1 (.nil floor2)))⟩
    · exact ⟨out2, h2, .next c0 (.next c1 (.here c2 tail3 (.hereQuiet (quiet := rfl) h2 (.nil floor3))))⟩
    · exact ⟨out3, h3, .next c0 (.next c1 (.next c2 (.here c3 .nil (.hereQuiet (quiet := rfl) h3 (.nil floor4)))))⟩
  obtain ⟨out, visit, nested⟩ := reached
  obtain ⟨_ctx, _memo, grows, reserved, slots, _ctxOut, _memoOut, growsOut, reservedOut, _slotsOut⟩ := follow nested
  exact ⟨out0, out1, out2, out3, actual, parent.run, child, out, visit, nested, visit.run,
    grows, growsOut, reserved, reservedOut, slots⟩

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSpineExamples
