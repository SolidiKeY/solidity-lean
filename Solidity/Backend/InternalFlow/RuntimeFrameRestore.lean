import Solidity.Backend.InternalFlow.RuntimeFrameFootprint
import Solidity.Evm.MemoryCapture

/-! Runtime word restoration into the ORIGINAL caller cell, using only the
existing instruction semantics. Local restoration does not restore heap
contents, create a failed State or provide an unbounded call dispatcher. -/
namespace Solidity.Backend.InternalFlow.RuntimeFrame.Restore
open Evm Evm.Memory
variable {C : Contract}

def code (destination pointerCell : Nat) : List Instr :=
 Stack.popCode pointerCell ++ [.mstore destination]

def restored (m : Machine) (destination pointerCell : Nat) (address : Fin W) : Machine :=
 {m with mem := upd (upd m.mem pointerCell (.val (wmod (address.val - 1)))) destination (m.mem (address.val - 1))}

/-- Consume the popped word into its genuine caller destination. The entire
previous evaluation stack survives; only pointer and destination memory cells
change. Separation is about the actual pointer and payload, not a type cast. -/
theorem run (m : Machine) (destination pointerCell : Nat) (address : Fin W)
 (pointer : m.mem pointerCell = .val address) (positive : 0 < address.val)
 (separate : pointerCell ≠ address.val - 1) :
 Evm.run (code destination pointerCell) m = .ok (restored m destination pointerCell address) 0 := by
 rw [code,Evm.run_append_ok (Stack.pop_run m pointerCell address pointer positive separate)]
 rfl

theorem stack (m : Machine) (destination pointerCell : Nat) (address : Fin W) :
 (restored m destination pointerCell address).stack = m.stack := rfl

theorem destination (m : Machine) (destination pointerCell : Nat) (address : Fin W) :
 (restored m destination pointerCell address).mem destination = m.mem (address.val - 1) :=
 upd_same _ _ _

theorem outside (m : Machine) (destination pointerCell : Nat) (address : Fin W)
 (x : Nat) (notPointer : x ≠ pointerCell) (notDestination : x ≠ destination) :
 (restored m destination pointerCell address).mem x = m.mem x := by
 simp only [restored,upd,if_neg notDestination,if_neg notPointer]

/-- A temporary clobber followed by writing the ACTUAL recovered top word.
This models physical local-cell reuse; it is not a new source assignment. -/
def consumeCode (destination : Nat) (temporary : Word) : List Instr :=
 [.push temporary,.mstore destination,.mstore destination]

theorem consume_run (m : Machine) (destination : Nat) (temporary value : Word)
 (tail : List Word) (top : m.stack = value :: tail) (same : m.mem destination = value) :
 Evm.run (consumeCode destination temporary) m = .ok {m with stack := tail} 0 := by
 have memory : upd (upd m.mem destination temporary) destination value = m.mem := by
  funext x
  by_cases equal : x = destination
  · subst x
    simp only [upd,↓reduceIte,same]
  · simp only [upd,if_neg equal]
 simp only [consumeCode,Evm.run,exec_cons_zero,Instr.step,Machine.next,
   Out.ok_bind,exec_nil,top]
 rw [memory]


theorem uint_unique {v : PrimTy.uint.Denote} {a b : Word}
 (left : ReprV .uint v a) (right : ReprV .uint v b) : a = b := by
 obtain ⟨x,hax,hx⟩ := left
 obtain ⟨y,hby,hy⟩ := right
 rw [hax,hby]
 congr 1
 apply Fin.ext
 exact Int.ofNat_inj.mp (hx.symm.trans hy)

def contextCells (b : Nat) (Γ : Ctx) : List Nat :=
 (List.range Γ.length).map (fun n => b + n)

theorem cell_member (b : Nat) {Γ : Ctx} {t : LTy} (index : Idx Γ t) :
 cellOf b index ∈ contextCells b Γ := by
 have lower := le_lvl b index
 have upper := lvl_lt b index
 apply List.mem_map.mpr
 refine ⟨lvl b index - b,List.mem_range.mpr (by omega),?_⟩
 change b + (lvl b index - b) = lvl b index
 omega

/-- Only emit existing save/restore slices; no state evaluator is defined. -/
def saveCells (pointerCell : Nat) : List Nat → List Instr
 | [] => []
 | source :: rest => saveCode source pointerCell ++ saveCells pointerCell rest

def restoreCells (pointerCell : Nat) : List Nat → List Instr
 | [] => []
 | source :: rest => restoreCells pointerCell rest ++ code source pointerCell

end Solidity.Backend.InternalFlow.RuntimeFrame.Restore
