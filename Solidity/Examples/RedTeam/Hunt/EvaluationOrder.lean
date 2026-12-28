import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Close

/-!
# Evaluation-order hunt: the index of an array local that rebinds that local

**Claim.** `docs/solc-alignment.md` ("Evaluation order"): "Preserve early reads before later
effects"; the index arm of `hoistWith` says "the base first, then the index".

**Finding.** In `m[(m = n)[0]]` the elaborated program reads the base `m` after the index has rebound
it, so it indexes `n`. solc indexes the old `m`. The elaborator accepts the program (`memory_read`),
and `sol_prove` derives the wrong result (`derivable`): the calculus follows the elaborated program,
so the fault is in the elaboration. The source-order schedule has it too, in
`m[1] + m[(m = n)[0]]` (`memory_read_viaIR`). Under the legacy schedule the same happens to a write
through a memory local (`memory_write`), to a read and a write through a local `uint[] storage`
pointer (`storage_read`, `storage_write`), to the receiver of `p.push((p = q)[0])`
(`push_receiver`), and to the right-hand side of `z[(m = n)[0]] = m` (`memory_rhs`).

**Culprit.** `captureExpr` (`Solidity/Syntax/Elab/Values.lean`) returns the name of a reference
local without capturing it: "effects cannot rebind them", says `forceArg` there. An assignment
expression does. The index arm (`Solidity/Syntax/Elab/Arms.lean`, `hoistWith`) uses `forceArg`
instead only when the base is a storage mapping alias and the index assigns to one;
`mapping_control` shows that case is right. A push receiver (`captureBefore`) and an assignment's
right-hand side (`hoistAssignPartsWith`, `Solidity/Syntax/Elab/Stmt.lean`) use `captureExpr` too.

**Already recorded.** `docs/feature-work/declarations-metadata.md` traces the shortcut to W8.1
(`30611d7c`), "with a no-rebinding assumption", and says that the capture of a rebound base "is
restricted to mapping aliases, not a general reference-capture refactor". It does not say that array
references then give a wrong result. `docs/solc-alignment.md` says only that ordering "also has
documented limits", and neither it nor `docs/semantic-gaps.md` lists this case.

**Outside source.** solc 0.8.38+commit.1835d247 (optimizer off, EVM version osaka), run on
`@ethereumjs/evm`. `memory_read_viaIR`: via-IR 6. Legacy and via-IR agree on the others:
`memory_read` 3; `memory_write` old `m[1]` 8, `n[1]` 4; `storage_read` 20; `storage_write` `xs[1]` 5,
`ys[1]` 8; `push_receiver` lengths 3 and 2; `memory_rhs` 3; `mapping_control` 6.

**Suggested fix.** Capture a reference local with `forceArg` at each of these places whenever a later
operand assigns to a reference local, or refuse the program.

The hunt stopped at this finding: no other evaluation-order question is checked here.
-/

namespace Solidity.Examples.RedTeam.Hunt.EvaluationOrder

open Solidity Semantics
open scoped Scoped

def Legacy : Contract := contract!{
  uint[] xs; uint[] ys;
  mapping(uint => uint) a; mapping(uint => uint) b;
}

def IR : Contract := { Legacy with evalOrder := .viaIR }

/-- solc: `r == 3`, the element of the array `m` named before the assignment. -/
theorem memory_read : (Prog.run (State.init Legacy) (sol[Legacy]{
    uint[] memory m = new uint[](2); uint[] memory n = new uint[](2);
    m[1] = 3; n[0] = 1; n[1] = 4;
    uint r = m[(m = n)[0]]; assert(r == 4);
  })).isOk = true := by decide +kernel

/-- The same program fails the assertion that holds in solc's code. -/
theorem memory_read_refutes_solc : (Prog.run (State.init Legacy) (sol[Legacy]{
    uint[] memory m = new uint[](2); uint[] memory n = new uint[](2);
    m[1] = 3; n[0] = 1; n[1] = 4;
    uint r = m[(m = n)[0]]; assert(r == 3);
  })).halt? = some .panic := by decide +kernel

/-- The source-order schedule has the defect too. solc via-IR: `r == 6`, that is `3 + 3`. -/
theorem memory_read_viaIR : (Prog.run (State.init IR) (sol[IR]{
    uint[] memory m = new uint[](2); uint[] memory n = new uint[](2);
    m[1] = 3; n[0] = 1; n[1] = 4;
    uint r = m[1] + m[(m = n)[0]]; assert(r == 7);
  })).isOk = true := by decide +kernel

/-- The calculus derives the elaborated program's value, which is not solc's. -/
theorem derivable : ⊢ dl[Legacy]{ ⟨ uint[] memory m = new uint[](2); uint[] memory n = new uint[](2);
    m[1] = 3; n[0] = 1; n[1] = 4; uint r = m[(m = n)[0]]; ⟩ r == 4 } := by
  sol_prove

/-- solc: the old array (`o`) is written, `n[1]` stays `4`. -/
theorem memory_write : (Prog.run (State.init Legacy) (sol[Legacy]{
    uint[] memory m = new uint[](2); uint[] memory n = new uint[](2);
    m[1] = 3; n[0] = 1; n[1] = 4; uint[] memory o = m;
    m[(m = n)[0]] = 8; assert(n[1] == 8); assert(o[1] == 3);
  })).isOk = true := by decide +kernel

/-- solc: `r == 20`, read from `xs`. -/
theorem storage_read : (Prog.run (State.init Legacy) (sol[Legacy]{
    xs.push(10); xs.push(20); ys.push(1); ys.push(8);
    uint[] storage p = xs; uint[] storage q = ys;
    uint r = p[(p = q)[0]]; assert(r == 8);
  })).isOk = true := by decide +kernel

/-- solc: `xs[1] == 5` and `ys[1] == 8`. The elaborated program writes the other state variable. -/
theorem storage_write : (Prog.run (State.init Legacy) (sol[Legacy]{
    xs.push(10); xs.push(20); ys.push(1); ys.push(8);
    uint[] storage p = xs; uint[] storage q = ys;
    p[(p = q)[0]] = 5; assert(xs[1] == 20); assert(ys[1] == 5);
  })).isOk = true := by decide +kernel

/-- solc: `z[1]` is the old array, so `z[1][1] == 3`. -/
theorem memory_rhs : (Prog.run (State.init Legacy) (sol[Legacy]{
    uint[] memory m = new uint[](2); uint[] memory n = new uint[](2);
    uint[][] memory z = new uint[][](2);
    m[1] = 3; n[0] = 1; n[1] = 4; z[(m = n)[0]] = m; assert(z[1][1] == 4);
  })).isOk = true := by decide +kernel

/-- solc: the push goes to `xs`. -/
theorem push_receiver : (Prog.run (State.init Legacy) (sol[Legacy]{
    xs.push(10); xs.push(20); ys.push(1); ys.push(8);
    uint[] storage p = xs; uint[] storage q = ys;
    p.push((p = q)[0]); assert(xs.length == 2); assert(ys.length == 3);
  })).isOk = true := by decide +kernel

/-- Agreement with solc: a mapping alias is captured before the index rebinds it. -/
theorem mapping_control : (Prog.run (State.init Legacy) (sol[Legacy]{
    a[0] = 5; a[1] = 6; b[0] = 1; b[1] = 7;
    mapping(uint => uint) storage p = a; mapping(uint => uint) storage q = b;
    uint r = p[(p = q)[0]]; assert(r == 6);
  })).isOk = true := by decide +kernel

/-- info: 'Solidity.Examples.RedTeam.Hunt.EvaluationOrder.memory_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memory_read
/-- info: 'Solidity.Examples.RedTeam.Hunt.EvaluationOrder.memory_read_refutes_solc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memory_read_refutes_solc
/-- info: 'Solidity.Examples.RedTeam.Hunt.EvaluationOrder.memory_read_viaIR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memory_read_viaIR
/-- info: 'Solidity.Examples.RedTeam.Hunt.EvaluationOrder.derivable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms derivable
/-- info: 'Solidity.Examples.RedTeam.Hunt.EvaluationOrder.memory_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memory_write
/-- info: 'Solidity.Examples.RedTeam.Hunt.EvaluationOrder.storage_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms storage_read
/-- info: 'Solidity.Examples.RedTeam.Hunt.EvaluationOrder.storage_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms storage_write
/-- info: 'Solidity.Examples.RedTeam.Hunt.EvaluationOrder.memory_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memory_rhs
/-- info: 'Solidity.Examples.RedTeam.Hunt.EvaluationOrder.push_receiver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms push_receiver
/-- info: 'Solidity.Examples.RedTeam.Hunt.EvaluationOrder.mapping_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mapping_control

end Solidity.Examples.RedTeam.Hunt.EvaluationOrder
