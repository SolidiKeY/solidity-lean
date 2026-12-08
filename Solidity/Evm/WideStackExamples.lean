import Solidity.Evm.WideStack
import Solidity.Evm.Examples

/-!
# Legal stack emission at work

The witness of `Examples/RedTeam/Evm/Dup17.lean`, `rows.push(one);` with
`uint[16] one; uint[16][] rows;`, compiled with `pushCodeLegal`
(`Evm/WideStack.lean`): every `DUP`/`SWAP` is an opcode, the push runs as the
old push on every machine (`pushWide_run`), and for a program that first sets
`one[3]` the kernel computes the same storage on a fresh machine
(`pushWide_runs`).  A narrow control, `uint[3]`, keeps today's tail as a term
and prints the same code.  The contract is the witness's, restated: this
module is in the core library and the witness is not.  Instruction lists are
compared as printed (`Instr` has no decidable equality); the tails are compared
as terms.  The checks run in the kernel (`decide +kernel`).
-/

namespace Solidity.Evm.WideStackExamples

open Solidity Solidity.Evm Solidity.Evm.Examples

/-- A program's code with `pushCodeLegal` at each top-level `push`. -/
def legalProg (b : Nat) {C : Contract} {Γ Γ' : Ctx} : Solidity.Prog C Γ Γ' → List Instr
  | .nil => []
  | .cons (.push q v _) P => pushCodeLegal b v q ++ legalProg b P
  | .cons s P => compileStmt b s ++ legalProg b P

/-- The top-level `DUP`/`SWAP`s beyond the EVM's sixteen, printed. -/
def beyond16 (c : List Instr) : List String :=
  (c.filter fun | .dup n | .swap n => decide (16 < n) | _ => false).map toString

/-- A state variable pushed onto another, in any contract and at any width:
`pushCodeLegal` runs as `pushCode` on every machine (each path is one `PUSH`). -/
theorem rootPush_run {C : Contract} {Γ : Ctx} {R : RefTy} (b : Nat) (one rows : Name)
    (h₁ : C.rootType one = some (.ref R)) (h₂ : C.rootType rows = some (.array (.ref R)))
    (hm : (Ty.ref R).mapFree = true) (m : Machine) :
    run (pushCodeLegal (Γ := Γ) b (some (.copy (.loc (.root one h₁)) hm))
        (.loc (.root rows h₂))) m =
      run (pushCode (Γ := Γ) b (some (.copy (.loc (.root one h₁)) hm)) (.loc (.root rows h₂))) m :=
  pushCodeLegal_run b _ hm _ m fun m' k h => by
    simp only [compileSPath, compileLoc] at h
    cases h
    rfl

/-! ## Sixteen leaves: the witness -/

/-- Sixteen words to copy into a new array element. -/
def Wide : Contract := contract!{ uint[16] one; uint[16][] rows; }

section Wide
local instance : InContract := ⟨Wide⟩

/-- `one[3] = 7; rows.push(one);`: a word to see copied, then the wide push. -/
def pushWide := (sol{ one[3] = 7; rows.push(one); } : Prog Wide [] _)

/-- Today's code holds `DUP17`, which the legality check refuses. -/
theorem pushWide_old : beyond16 (compileProg 0 pushWide) = ["DUP17"] ∧
    legalCode (compileProg 0 pushWide) = false := by decide +kernel

/-- **Legal opcodes only**: the replacement has no index beyond sixteen. -/
theorem pushWide_legal : legalCode (legalProg 0 pushWide) = true ∧
    beyond16 (legalProg 0 pushWide) = [] := by decide +kernel

/-- The wide tail is the schedule, not the old tail: sixteen leaves. -/
theorem pushWide_tail : legalPushTail (leaves (.ref (.fixed (.prim .uint) 16))) 16 =
    schedPushTail (leaves (.ref (.fixed (.prim .uint) 16))) 16 :=
  legalPushTail_wide (by decide +kernel) 16

/-- The general theorem at the witness's type: an index of its tail is an
opcode's. -/
theorem pushWide_index (n : Nat)
    (h : Instr.dup n ∈ legalPushTail (leaves (.ref (.fixed (.prim .uint) 16))) 16 ∨
      Instr.swap n ∈ legalPushTail (leaves (.ref (.fixed (.prim .uint) 16))) 16) :
    1 ≤ n ∧ n ≤ 16 :=
  legalPushTail_index _ _ n h

/-- **The same storage result**, computed: `rows.length` is `1`, the new
element's fourth word is the `7` of `one[3]`, in the legal code as in the old. -/
theorem pushWide_runs :
    Examples.storeAt (run (legalProg 0 pushWide) fresh) (rootSlot Wide "rows") = some 1 ∧
    Examples.storeAt (run (legalProg 0 pushWide) fresh) (.data (rootSlot Wide "rows") 3) = some 7 ∧
    Examples.storeAt (run (compileProg 0 pushWide) fresh) (rootSlot Wide "rows") = some 1 ∧
    Examples.storeAt (run (compileProg 0 pushWide) fresh) (.data (rootSlot Wide "rows") 3) = some 7 := by
  decide +kernel

theorem one_type : Wide.rootType "one" = some (.ref (.fixed (.prim .uint) 16)) := by
  decide +kernel
theorem rows_type : Wide.rootType "rows" = some (.array (.ref (.fixed (.prim .uint) 16))) := by
  decide +kernel

/-- **The same run on every machine** for the witness's push: stack, storage,
memory, revert and fault. -/
theorem pushWide_run (m : Machine) :
    run (pushCodeLegal (C := Wide) (Γ := []) 0
        (some (.copy (.loc (.root "one" one_type)) rfl)) (.loc (.root "rows" rows_type))) m =
      run (pushCode (C := Wide) (Γ := []) 0
        (some (.copy (.loc (.root "one" one_type)) rfl)) (.loc (.root "rows" rows_type))) m :=
  rootPush_run 0 "one" "rows" one_type rows_type rfl m

end Wide

/-! ## Three leaves: the narrow control -/

/-- Three words: `DUP4`, an opcode. -/
def Narrow : Contract := contract!{ uint[3] one; uint[3][] rows; }

section Narrow
local instance : InContract := ⟨Narrow⟩

def pushNarrow := (sol{ one[2] = 7; rows.push(one); } : Prog Narrow [] _)

/-- **The new sequence is the old one**: the same code as printed, already
legal (`pushNarrow_tail` is the equality of the tails as terms). -/
theorem pushNarrow_same :
    (legalProg 0 pushNarrow).map toString = (compileProg 0 pushNarrow).map toString ∧
    legalCode (compileProg 0 pushNarrow) = true := by decide +kernel

/-- The narrow tail is today's tail, as a term. -/
theorem pushNarrow_tail : legalPushTail (leaves (.ref (.fixed (.prim .uint) 3))) 3 =
    oldPushTail (leaves (.ref (.fixed (.prim .uint) 3))) 3 :=
  legalPushTail_narrow (by decide) 3

theorem pushNarrow_runs :
    Examples.storeAt (run (legalProg 0 pushNarrow) fresh) (rootSlot Narrow "rows") = some 1 ∧
    Examples.storeAt (run (legalProg 0 pushNarrow) fresh) (.data (rootSlot Narrow "rows") 2) = some 7 := by
  decide +kernel

end Narrow

end Solidity.Evm.WideStackExamples
