import Solidity.Backend.CompilerTotalWide

namespace Solidity.Goals

/-- Direct consumption complements the reflective roadmap pin. -/
example : compilerTotalWide := Solidity.Backend.compiler_total_wide

/-- The original intrinsic fragment remains inside the wider union. -/
example {C : Solidity.Contract} {Γ Δ : Solidity.Ctx} {P : Solidity.Prog C Γ Δ}
    (h : Solidity.Backend.AbiWorld.PublicCompilerTotal.ProgOk [] P) (b : Nat) :
    AcceptedCoverage.Domain b P :=
  ⟨.core, (Solidity.Backend.CompilerTotalWide.progOk_preserved h b).1⟩

/-- info: proved Solidity.Goals.compilerTotalWide ← Solidity.Backend.compiler_total_wide plan ac-accepted-coverage -/
#guard_msgs in
#roadmap_goal compilerTotalWide

/-- Supported constructor shapes across the recognizers, not all operands of
each constructor. The t0 baseline was 14; the full union raises it to 25. -/
def acceptedWideConstructors : List Lean.Name :=
  [``Solidity.Stmt.assign, ``Solidity.Stmt.rebind, ``Solidity.Stmt.assignLocal,
   ``Solidity.Stmt.declLocal, ``Solidity.Stmt.declStorage, ``Solidity.Stmt.opAssign,
   ``Solidity.Stmt.incDec, ``Solidity.Stmt.assignIncDec, ``Solidity.Stmt.push,
   ``Solidity.Stmt.pop, ``Solidity.Stmt.transfer, ``Solidity.Stmt.delete,
   ``Solidity.Stmt.ite, ``Solidity.Stmt.block, ``Solidity.Stmt.require,
   ``Solidity.Stmt.assert, ``Solidity.Stmt.revert, ``Solidity.Stmt.call,
   ``Solidity.Stmt.loop, ``Solidity.Stmt.rebindMem, ``Solidity.Stmt.declMem,
   ``Solidity.Stmt.assignMem, ``Solidity.Stmt.assignNew, ``Solidity.Stmt.deleteMem,
   ``Solidity.Stmt.assignFromMem]

#guard acceptedWideConstructors.length = 25
#guard acceptedWideConstructors.eraseDups.length = acceptedWideConstructors.length

run_cmd do
  let .inductInfo info ← Lean.getConstInfo ``Solidity.Stmt
    | throwError "Stmt must remain inductive"
  unless info.ctors.length == 36 do
    throwError "Stmt constructor denominator changed: review the coverage ratchet"
  for name in acceptedWideConstructors do
    unless info.ctors.contains name do
      throwError "coverage entry is not a Stmt constructor: {name}"

end Solidity.Goals
