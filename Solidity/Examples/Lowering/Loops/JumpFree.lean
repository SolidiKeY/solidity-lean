import Solidity.Correctness.Lowering.Loops.JumpFree

/-! Instances of `lowerLoops_jumpFree`: a nest, a `do … while` with another
inside, and a `while` with an effectful condition, which `jumpFree` excludes
because the lowering gives it a `break` and hence a `brk` flag. Each holds at
every spelling of fresh names, return-slot list and incoming state. -/
namespace Solidity.Examples.Lowering.Loops.JumpFree

open Solidity.Correctness.Lowering.Loops.JumpFree
open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites (loop_exit_break)

variable [FreshNames] (rs : Option (List String)) (scope : ElabScope) (Γ : ECtx) (n : Nat)
  (memo : CallMemo)

/-- `x = x + y;` -/
def add (x y : String) : RawStmt := .assign (.name x) (.binop .add (.name x) (.name y))

def less (x y : String) : RawExpr := .binop .lt (.name x) (.name y)

/-- `for (uint i = 0; i < k; i++) { while (s < i) { s = s + i; } if (s < k) { s = s + k; } }` -/
def nest : List RawStmt :=
  [.forLoop {} [.decl (.named "uint") "i" (some (.num 0))] (some (less "i" "k"))
    [.incDec .postInc (.name "i")]
    [.whileLoop {} (less "s" "i") [add "s" "i"], .ite (less "s" "k") [add "s" "k"] []]]

omit [FreshNames] in
private theorem nest_free : jumpFreeList false nest = true := by
  simp [nest, less, add, jumpFreeList, jumpFree, LowerKernel.loopGuard, LowerKernel.loopParts,
    RawExpr.hasIncDec, RawExpr.any]

/-- The nest becomes the initializer and one loop with the update appended; no
state is read or changed. -/
theorem nest_lowered : lowerLoops rs nest = pure
    [.block [.decl (.named "uint") "i" (some (.num 0)),
      .loop {} (less "i" "k")
        [.loop {} (less "s" "i") [add "s" "i"], .ite (less "s" "k") [add "s" "k"] [],
          .incDec .postInc (.name "i")]]] :=
  lowerLoops_jumpFree_pure rs nest nest_free rfl

/-- `do { do { s = s + i; } while (s < i); } while (s < k);` -/
def twice : List RawStmt :=
  [.doWhile {} [.doWhile {} [add "s" "i"] (less "s" "i")] (less "s" "k")]

/-- Two `first` flags, the inner loop's allocated first, and nothing else. -/
theorem twice_lowered : lowerLoops rs twice scope (Γ, n) memo =
    .ok (([.block [.declBool (FreshNames.name "first" (n + 1)) true,
      .loop {} (.binop .or (.name (FreshNames.name "first" (n + 1))) (less "s" "k"))
        [.setBool (FreshNames.name "first" (n + 1)) false,
          .block [.declBool (FreshNames.name "first" n) true,
            .loop {} (.binop .or (.name (FreshNames.name "first" n)) (less "s" "i"))
              [.setBool (FreshNames.name "first" n) false, add "s" "i"]]]]],
      (Γ, n + 2)), memo) :=
  lowerLoops_jumpFree rs twice rfl scope Γ n memo

/-- `do { s = s + i; } while (s < i);` with a stated invariant, which gains
`first || !first`. -/
example (inv : RawExpr) :
    lowerLoops rs [.doWhile { inv := [inv] } [add "s" "i"] (less "s" "i")] scope (Γ, n) memo =
    .ok (([.block [.declBool (FreshNames.name "first" n) true,
      .loop { inv := [inv, .binop .or (.name (FreshNames.name "first" n))
          (.unop .not (.name (FreshNames.name "first" n)))] }
        (.binop .or (.name (FreshNames.name "first" n)) (less "s" "i"))
        [.setBool (FreshNames.name "first" n) false, add "s" "i"]]],
      (Γ, n + 1)), memo) :=
  lowerLoops_jumpFree rs _ rfl scope Γ n memo

/-! ### An effectful condition -/

/-- `i++ < k` -/
def bump : RawExpr := .binop .lt (.incDec .postInc (.name "i")) (.name "k")

/-- `while (i++ < k) { s = s + i; }`: no jump is written. -/
def effectful : List RawStmt := [.whileLoop {} bump [add "s" "i"]]

omit [FreshNames] in
private theorem bump_effect : bump.hasIncDec = true := by
  simp [bump, RawExpr.hasIncDec, RawExpr.any]

omit [FreshNames] in
/-- `jumpFree` excludes it, though it has no `do … while` either. -/
theorem effectful_excluded : jumpFreeList false effectful = false ∧ doWhilesList effectful = 0 := by
  simp [effectful, add, jumpFreeList, jumpFree, doWhilesList, doWhiles, LowerKernel.loopGuard,
    LowerKernel.loopParts, bump_effect]

/-- The condition moves into the body as `if (!(i++ < k)) break;`, so a `brk`
flag is allocated, guards the rest of the body and enters the condition. -/
theorem effectful_lowered : lowerLoops rs effectful scope (Γ, n) memo =
    .ok (([.block [.declBool (FreshNames.name "brk" n) false,
      .loop {} (.binop .and (.unop .not (.name (FreshNames.name "brk" n))) (.bool true))
        [.ite (.unop .not bump) [.setBool (FreshNames.name "brk" n) true] [],
          .ite (.unop .not (.name (FreshNames.name "brk" n))) [.block [add "s" "i"]] []]]],
      (Γ, n + 1)), memo) := by
  have lowered : lowerStmt rs (.whileLoop {} bump [add "s" "i"]) =
      LowerKernel.loopFinish {} (.bool true) [] [] false
        ((derive 36).list rs [.ite (.unop .not bump) [.brk] [], .block [add "s" "i"]]) := by
    rw [← derive_stmt_eq_lowerStmt 39 rs _ (by
      simp [LowerKernel.stmtMeasure, LowerKernel.stmtWeight, LowerKernel.listWeight, add,
        bump_effect])]
    exact Coverage.stmt_while_effect 36 rs bump _ bump_effect
  refine lowerLoops_of_runs (k := 1) (runs_cons (j := 1) (k := 0) ?_ (runs_nil rs {} _)) scope Γ memo
  intro scope Γ memo
  rw [lowered]
  exact loop_exit_break {} (.bool true) [] _ {} scope Γ n memo _ (FreshNames.name "brk" n) none
    true _ _ rfl

/-- So neither the output nor the counter of `lowerLoops_jumpFree` is right for
it: the exclusion is needed. -/
theorem effectful_not_direct (out : List RawStmt) (k : Nat)
    (run : lowerLoops rs effectful scope (Γ, n) memo = .ok ((out, (Γ, k)), memo)) :
    out ≠ directList n effectful ∧ k ≠ n + doWhilesList effectful := by
  rw [effectful_lowered] at run
  cases run
  rw [effectful_excluded.2]
  exact ⟨fun same => (by cases same), Nat.succ_ne_self n⟩

/-- info: 'Solidity.Examples.Lowering.Loops.JumpFree.nest_lowered' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nest_lowered

/-- info: 'Solidity.Examples.Lowering.Loops.JumpFree.twice_lowered' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twice_lowered

/-- info: 'Solidity.Examples.Lowering.Loops.JumpFree.effectful_lowered' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms effectful_lowered

/-- info: 'Solidity.Examples.Lowering.Loops.JumpFree.effectful_not_direct' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms effectful_not_direct

end Solidity.Examples.Lowering.Loops.JumpFree
