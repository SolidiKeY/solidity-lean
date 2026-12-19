import Solidity.WordLevel.Word
import Solidity.Evm.Machine

/-!
# Word-level pilot: Pass B, words to the EVM

**Why not the Yul statement compiler.**  `Yul/Compilation/Artifact.lean`
certifies `Stmt [] [] c n` against `Yul.Closed.evalStmt`, whose state is the
locals alone (`Values n`); `StmtWordP` admits only tier-A pure builtins
(`checkWordBuiltin`: no `sload`, `sstore`, `mload`) and no externals, and both
`Artifact` directions keep the machine but its stack.  It cannot carry
`Phys`.  `Yul/StatefulRun.lean` runs `sload`/`sstore` but has no compiler or
`Artifact`; reusing Yul needs both, a change of `Yul/` outside this scope.

So Pass B translates directly: locals to memory cells (`MLOAD`/`MSTORE`), a
full-word scalar at slot `w` to `SLOAD`/`SSTORE` of root slot `.root w`.
The machine's slots are structured (`Evm.Slot`); `physOf` reads root slot
`w` as `Phys` slot `w` (no transient storage, no byte memory).
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink

/-- The machine's storage as the view's machine. -/
def physOf (e : Evm.Machine) : Phys where
  storage w := ⟨(e.store.cells (.root w.val)).val, (e.store.cells (.root w.val)).isLt⟩
  transient _ := 0
  memory _ := 0

/-- Pass B's domain: full-word storage scalars at offset `0` of a slot below
`2 ^ 256`, literals below `2 ^ 256`. -/
def WExpr.Words : WExpr → Prop
  | .lit n => n < 2 ^ 256
  | .var _ => True
  | .load w l => w = 32 ∧ l.region = .storage ∧ l.offset = 0 ∧ l.word < 2 ^ 256

/-- `WExpr.Words` of every expression and location of a statement. -/
def WStmt.Words : WStmt → Prop
  | .skip => True
  | .seq a b => a.Words ∧ b.Words
  | .set _ e => e.Words
  | .store w l e => w = 32 ∧ l.region = .storage ∧ l.offset = 0 ∧ l.word < 2 ^ 256 ∧ e.Words

/-- An expression's code: its word on top of the stack. -/
def WExpr.toEvm : WExpr → List Evm.Instr
  | .lit n => [.push (.val ⟨n % Evm.W, Nat.mod_lt _ Evm.W_pos⟩)]
  | .var x => [.mload x]
  | .load _ l => [.push (.slot (.root l.word)), .sload]

/-- A statement's code. -/
def WStmt.toEvm : WStmt → List Evm.Instr
  | .skip => []
  | .seq a b => a.toEvm ++ b.toEvm
  | .set x e => e.toEvm ++ [.mstore x]
  | .store _ l e => e.toEvm ++ [.push (.slot (.root l.word)), .sstore]

end Solidity.WordLevel
