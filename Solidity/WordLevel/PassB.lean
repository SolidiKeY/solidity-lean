import Solidity.WordLevel.Word
import Solidity.Evm.Machine

/-!
# Word-level pilot: Pass B, words to the EVM

**Why not the Yul statement compiler.**  `Yul/Compilation/Artifact.lean`
certifies `Stmt [] [] c n` against `Yul.Closed.evalStmt`, whose state is
the locals alone (`Values n`): its profile `StmtWordP` admits the tier-A
pure builtins only (`checkWordBuiltin`: no `sload`, `sstore`, `mload`), no
externals (`X = []`), and both directions of `Artifact` fix the machine
except its stack (`{m with stack := …}`).  Its semantics cannot carry
`Phys`: a storage write is not a statement it can run, and a certificate
that keeps `m` is false for one.  `Yul/StatefulRun.lean` does run
`sload`/`sstore`, on its own word-keyed machine, but it has no compiler to
EVM code and no `Artifact`.  Reusing the Yul path needs a storage-carrying
evaluator and an `Artifact` whose frames change `store`; that is a change
of `Yul/`, outside this pilot's scope.

So Pass B is a direct translation to `Evm/Machine.lean`'s instructions:
locals in memory cells by their name (`MLOAD`/`MSTORE`), a full-word
storage scalar at slot `w` as `SLOAD`/`SSTORE` of the machine's root slot
`w`.  The machine's storage is keyed by structured slots (`Evm.Slot`), not
by words: on the pilot only root slots `w < 2 ^ 256` are reached, and the
machine is read as `Phys` by `physOf` (slot `w` is `.root w`; the machine
has no transient storage and no byte memory).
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
