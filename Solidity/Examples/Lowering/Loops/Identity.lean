import Solidity.Correctness.Lowering.Loops.Identity
import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags

/-! # Loop lowering on a loop-free program and on a loop

`nested` has a `return` inside every block of a `try` under an `if` and
`unchecked`; `lowerLoops` returns it unchanged. `looping` is a `do … while`,
which `lowerLoops` rewrites, taking a fresh name. -/

namespace Solidity.Examples.Lowering.Loops.Identity

open Solidity.Correctness.Lowering.Loops.Identity
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags (doWhile_empty_run)

variable [FreshNames]

/-- `if (c) { unchecked { try t.f() returns (uint v) { return v; } catch Error { return; }
catch Panic { { return 1; } } catch { checked { return 2; } } } } else { x = 3; } return x;` -/
def nested : List RawStmt :=
  [.ite (.name "c")
    [.unchecked [.tryCall (.name "t") "f" [] [(.named "uint", "v")]
      [.ret (some (.name "v"))] [.ret none] none [.block [.ret (some (.num 1))]]
      [.checked .checking [.ret (some (.num 2))]]]]
    [.assign (.name "x") (.num 3)],
   .ret (some (.name "x"))]

omit [FreshNames] in
theorem nested_loopFree : loopFree nested = true := rfl

/-- The nested program is unchanged, at every argument, scope and state. -/
example (rs : Option (List String)) (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    lowerLoops rs nested scope st memo = .ok ((nested, st), memo) :=
  lowerLoops_loopFree_run rs nested nested_loopFree scope st memo

/-- `do { } while (c);` -/
def looping : List RawStmt := [.doWhile {} [] (.name "c")]

example : loopFree looping = false := rfl

/-- The loop is accepted with a different list and a larger fresh counter. -/
example (rs : Option (List String)) (scope : ElabScope) (locals : ECtx) (counter : Nat)
    (memo : CallMemo) :
    ∃ out, lowerLoops rs looping scope (locals, counter) memo =
        .ok ((out, (locals, counter + 1)), memo) ∧ out ≠ looping :=
  ⟨_, doWhile_empty_run rs (.name "c") scope locals counter memo, by simp [looping]⟩

/-- A top-level `break` after the loop-free program is refused. -/
example (rs : Option (List String)) (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    lowerLoops rs (nested ++ [.brk]) scope st memo = .error "`break` outside a loop" :=
  (lowerLoops_jump_refused rs nested [] nested_loopFree scope st memo).1

end Solidity.Examples.Lowering.Loops.Identity
