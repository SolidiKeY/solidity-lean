import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-! Native consumers of the actual local loop-flag transition laws.
These checks retain arbitrary caller state and exercise noncanonical reuse. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSites

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites

/-- Every abrupt kind reuses any supplied spelling, without advancing the caller. -/
example [FreshNames] (k : Abrupt) (fl : LoopFlags) (alias : String)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((LoopFlags.flag k).run (install k fl alias)).run sc).run
      (locals, counter)).run memo =
      .ok (((alias, install k fl alias), (locals, counter)), memo) :=
  flag_reuse k _ alias sc locals counter memo (by cases k <;> rfl)

/-- The total equation selects the continue slot even beside two other flags. -/
example (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((LoopFlags.flag .cnt).run
      { brk := some "brk007", cnt := some "caller-alias", ret := some "ret009",
        inLoop := true }).run sc).run (locals, counter)).run memo =
      .ok ((("caller-alias",
        { brk := some "brk007", cnt := some "caller-alias", ret := some "ret009",
          inLoop := true }), (locals, counter)), memo) :=
  flag_run .cnt _ sc locals counter memo

/-- A new return flag changes neither the break/continue spellings nor caller data. -/
example (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((LoopFlags.flag .ret).run
      { brk := some "brk007", cnt := some "cnt006", inLoop := true }).run sc).run
      (locals, 7)).run memo =
      .ok ((("ret7", { brk := some "brk007", cnt := some "cnt006", ret := some "ret7", inLoop := true }), (locals, 8)), memo) :=
  flag_fresh .ret _ sc locals 7 memo rfl

/-- The real bare guard reads the selected alias, for all three abrupt kinds. -/
example [FreshNames] (k : Abrupt) (fl : LoopFlags) (alias : String)
    (sc : ElabScope) (locals : ECtx) (counter : Nat) (memo : CallMemo) :
    ((((notAny [k]).run (install k fl alias)).run sc).run
      (locals, counter)).run memo =
      .ok ((((RawExpr.unop .not (.name alias)), install k fl alias),
        (locals, counter)), memo) := by
  rw [notAny_singleton,
    flag_reuse k _ alias sc locals counter memo (by cases k <;> rfl)]
  rfl

/-- The conditioned guard allocates exactly its missing continue flag. -/
example (c : RawExpr) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((notAny [.cnt] (some c)).run
      { brk := some "keep-break", ret := some "keep-return" }).run sc).run
      (locals, 7)).run memo =
      .ok ((((RawExpr.binop .and (.unop .not (.name "cnt7")) c),
        { brk := some "keep-break", cnt := some "cnt7", ret := some "keep-return" }),
        (locals, 8)), memo) := by
  rw [notAny_singleton_condition, flag_fresh .cnt _ sc locals 7 memo rfl]
  rfl

/-- Parsed aliases reserve index seven for every abrupt base, not only one spelling. -/
example (k : Abrupt) :
    FreshNames.name (base k) 8 ∉ ["brk007", "cnt007", "ret007"] ∧
      ∀ spelling ∈ ["brk007", "cnt007", "ret007"],
        FreshNames.parse spelling ≠ some (base k, 8) :=
  (fresh_disjoint k ["brk007", "cnt007", "ret007"] 0 8 (by decide +kernel)).2

/-- First capture preserves arbitrary loop flags and every caller component. -/
example (fl : LoopFlags) (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    ((((show LowerM String from do
      pure (toString (← freshCapture "first"))).run fl).run sc).run (locals, 1)).run memo =
      .ok ((("first1", fl), (locals, 2)), memo) :=
  first_capture fl sc locals 1 memo

/-- The incoming first00 alias is protected at the reserved index. -/
example : FreshNames.parse "first00" ≠ some ("first", 1) ∧
    FreshNames.name "first" 1 ∉ ["first00"] := by
  obtain ⟨_, spelling, parsed⟩ := first_disjoint ["first00"] 0 1 (by decide +kernel)
  exact ⟨parsed "first00" (by simp), spelling⟩

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopFlagSites
