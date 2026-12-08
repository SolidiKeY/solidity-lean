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
