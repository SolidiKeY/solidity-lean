import Solidity.Tools.Goal
import Solidity.Calculus.Sum.Syntax
import Solidity.Examples.Benchmark.Tokens.SolmateERC20
import Solidity.Examples.Benchmark.Tokens.ERC20

namespace Solidity.Goals

open Solidity.Goal Solidity.MappingSum
open Solidity.Examples.Benchmark.Tokens.SolmateERC20
open Solidity.Examples.Benchmark.Tokens.ERC20

/-- Sum all observable slots of a uint-keyed uint mapping in mathematical
integers. Key domain: the external index ranges over unbounded naturals, but
the model's intrinsic mapping keys (uint, and address, which the model types
as uint; real addresses lie below 2^160) are exactly the words below 2^256.
Sum every word key, reading a missing entry as the default, extend by zero
beyond that bound and use KeY-style bounded summation. No finite support is
assumed, so arbitrary typed stores are covered. This counts each
key once, even with repeated writes or a nonzero default, without recording
touched addresses. The upper bound is symbolic throughout the proof.

One save replaces one summand. From initial storage, sum(balanceOf) equals
totalSupply and every successful accounting call preserves that equality
for arbitrary arguments and callers. `Keeps` quantifies over committed
(`.ok`) runs only; a reverted run leaves the storage to the caller's rollback.
The programs are the calls the spec compiler builds from the benchmark
specifications (`sumCall`, evaluated at elaboration), without assuming their
postconditions or even their requires clauses. -/
@[goal Solidity.Examples.Goals.SumInvariants.mapping_sum_invariants "si1-sum-invariants"]
def mappingSumInvariants : Prop :=
  (∀ {C : Contract} (m : MapSlot C) (s t : Storage C) (k v : Word),
    s.save (m.cell k) (.prim v) = some t →
    m.sum t = m.sum s - readWord s (m.cell k) + v.val) ∧
  (let I := conserved (C := SolmateERC20) rfl rfl
   I (Storage.init SolmateERC20) ∧
   Keeps I sumCall[SolmateERC20]{ transfer } ∧
   Keeps I sumCall[SolmateERC20]{ transferFrom } ∧
   Keeps I sumCall[SolmateERC20]{ _mint } ∧
   Keeps I sumCall[SolmateERC20]{ _burn }) ∧
  (let I := conserved (C := ERC20) rfl rfl
   I (Storage.init ERC20) ∧
   Keeps I sumCall[ERC20]{ transfer } ∧
   Keeps I sumCall[ERC20]{ transferFrom } ∧
   Keeps I sumCall[ERC20]{ _mint } ∧
   Keeps I sumCall[ERC20]{ _burn } ∧
   Keeps I sumCall[ERC20]{ mint } ∧
   Keeps I sumCall[ERC20]{ burn })

end Solidity.Goals
