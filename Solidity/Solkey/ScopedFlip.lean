import Solidity.Frontend.Problems
import Solidity.Calculus.Close
import Solidity.Calculus.Surface


open Solidity
open scoped Scoped

solc_import "../../tests/solc/ScopedFlip.ast.json" hash 0x7c6221bb7e6edb3f as Solkey.ScopedFlip

/-- info: 1 obligation declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.ScopedFlip decl

example : Solkey.ScopedFlip.additionStorageWrite.problem =
    Solkey.ScopedFlip.problems.getD 0 (Fml.tt (C := Solkey.ScopedFlip)) := rfl

/--
info: \programVariables {
    int x;
    int y;
}

\problem {
    (self < 1461501637330902918203684832716283019655932542976) -> (wt(storage)) -> \[{ additionStorageWrite(x, y)@ScopedFlip; }\](true)
}
-/
#guard_msgs in
#solkey_problem Solkey.ScopedFlip.additionStorageWrite

/--
info: theorem Solkey.ScopedFlip.additionStorageWrite.proved : ⊢ Solkey.ScopedFlip.additionStorageWrite.problem := by
  sol_prove (steps := 128)

additionStorageWrite: derived
-/
#guard_msgs in
#solkey_derive? Solkey.ScopedFlip only additionStorageWrite

theorem Solkey.ScopedFlip.additionStorageWrite.proved : ⊢ Solkey.ScopedFlip.additionStorageWrite.problem := by
  sol_prove (steps := 128)

/--
info: 1 functions: 1 derived, 0 pending, 0 other

pending:
-/
#guard_msgs in
#solkey_obligations Solkey.ScopedFlip
