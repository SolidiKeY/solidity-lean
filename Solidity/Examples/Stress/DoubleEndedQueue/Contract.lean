import Solidity.Frontend.Testing

/-!
# DoubleEndedQueue: the contract

`DoubleEndedQueue.sol` as the solc 0.8.34 JSON import reads it.  The import
takes the file as solc type-checked it, so what it accepts is accepted
unchanged; the clauses are the file's own NatSpec lines.
-/

solc_import "DoubleEndedQueue.ast.json" hash 0x747e5d44bb7dfafc
  as Solidity.Examples.Stress.DoubleEndedQueue.DoubleEndedQueue testing

-- Every function and the constructor elaborate.
#guard Solidity.Examples.Stress.DoubleEndedQueue.DoubleEndedQueue.report.all (·.status == .elaborated)

namespace Solidity.Examples.Stress.DoubleEndedQueue
/-- The contract that `dl!{ … }` and `spec!{ … }` read in every file of this example. -/
scoped instance : InContract := ⟨DoubleEndedQueue⟩
end Solidity.Examples.Stress.DoubleEndedQueue
