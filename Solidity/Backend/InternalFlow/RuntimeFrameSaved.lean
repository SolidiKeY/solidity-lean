import Solidity.Backend.InternalFlow.RuntimeFrameStack
import Solidity.Evm.MemoryScope
import Solidity.Evm.MemoryLocals

/-! A runtime frame word saved outside all caller locals and below all heap
objects preserves the FULL existing typed memory representation. Scalar and
reference captures read actual represented caller cells. No callee footprint
or recursive-call simulation is assumed or claimed here. -/
namespace Solidity.Backend.InternalFlow.RuntimeFrame
open Evm Evm.Memory
variable {C : Contract} {Γ : Ctx} {L b frame : Nat} {F : Frag Γ}
  {σ : State C Γ} {base : Nat → Fin W} {m : Machine}

theorem reserved_write (repr : StateRepr L b frame F σ base m)
    (address : Nat) (above : b + Γ.length ≤ address) (below : address < frame) (value : Word) :
    StateRepr L b frame F σ base (writeMachine m address value) := by
  have unchanged {t : LTy} (i : Idx Γ t) :
      (writeMachine m address value).memAt (lvl b i) = m.memAt (lvl b i) :=
    upd_other m.mem value (by change lvl b i ≠ address; have bound := lvl_lt b i; omega)
  constructor
  · refine ⟨repr.core.store,?_,?_,repr.core.net,repr.core.netSelf,repr.core.bound,
      ?_,repr.core.env,repr.core.funds,repr.core.oracle⟩
    · intro p i
      rw [unchanged i]
      exact repr.core.vals i
    · intro R i flag
      obtain ⟨r,slot,hr,hm,path⟩ := repr.core.aliases i flag
      exact ⟨r,slot,hr,(unchanged i).trans hm,path⟩
    · intro R i flag
      obtain ⟨r,slot,hr,hm,path,live⟩ := repr.core.fragile i flag
      exact ⟨r,slot,hr,(unchanged i).trans hm,path,live⟩
  · exact repr.heap.localWrite address below value
  · intro R i
    obtain ⟨r,hr,hm⟩ := repr.pointers i
    exact ⟨r,hr,(unchanged i).trans hm⟩
  · exact repr.locals
  · exact repr.structs.localWrite address below value
  · exact repr.separated
  · exact RefFieldsRepr.localWrite repr.refs repr.structs address below value

theorem pushed_repr (repr : StateRepr L b frame F σ base m)
    (pointerCell : Nat) (address : Fin W) (value : Word)
    (pointerAbove : b + Γ.length ≤ pointerCell) (pointerBelow : pointerCell < frame)
    (payloadAbove : b + Γ.length ≤ address.val) (payloadBelow : address.val < frame) :
    StateRepr L b frame F σ base (Stack.pushed m pointerCell address value) :=
  reserved_write (reserved_write repr address.val payloadAbove payloadBelow value)
    pointerCell pointerAbove pointerBelow (.val (wmod (1 + address.val)))

/-- Frame saves below the heap consume ZERO allocation cells. The allocator
cell itself is excluded by the genuine positive-base and slot bounds. -/
theorem pushed_allocator (pointerCell : Nat) (address : Fin W) (value : Word)
    (pointerAbove : b + Γ.length ≤ pointerCell) (pointerBelow : pointerCell < frame)
    (payloadAbove : b + Γ.length ≤ address.val) (payloadBelow : address.val < frame) :
    GrowsAllocator b frame 0 σ base m σ base (Stack.pushed m pointerCell address value) := by
  intro cursor positive alloc space
  simpa only [Nat.add_zero] using
    (alloc.localWrite address.val (by omega) payloadBelow value).localWrite
      pointerCell (by omega) pointerBelow (.val (wmod (1 + address.val)))

def saveCode (source pointerCell : Nat) : List Instr := [.mload source] ++ Stack.pushCode pointerCell

theorem save_word_run (m : Machine) (source pointerCell : Nat) (address : Fin W)
    (pointer : m.mem pointerCell = .val address) (separate : pointerCell ≠ address.val) :
    Evm.run (saveCode source pointerCell) m = .ok (Stack.pushed m pointerCell address (m.mem source)) 0 := by
  have load : Evm.run [.mload source] m = .ok (m.push (m.mem source)) 0 := rfl
  rw [saveCode,Evm.run_append_ok load]
  exact Stack.push_run m pointerCell address _ pointer separate

end Solidity.Backend.InternalFlow.RuntimeFrame
