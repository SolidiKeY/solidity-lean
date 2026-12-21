import Solidity.Yul.Views.AggregateWriteback
import Solidity.Yul.Views.RetainedAllocation

/-! Ordinary canonical bool/u256/owned-reference array components over actual
Source.Val/Data. Parameter-only Nat recursion, no decoder/fuel/length cap.
Children remain real separate heap objects; aliases are not inline copies.
None is unsupported preparation, not a Yul refusal/no-op/dirty-word policy. -/
namespace Solidity.Yul.Views





def memberArrayData (D : Source.Layout) (τ : Source.STy) (k : Option Nat) (n : Nat)
    (hl : ∀ m, k = some m → m = n) (values : Fin n → Source.Val D τ) : Source.Data D (.array .memory τ k) :=
  .array n hl (fun i => .val (values i))

def arrayPayloadOffset (k : Option Nat) : Nat := if k.isNone then 32 else 0

def arrayLengthChoice (k : Option Nat) (m : ByteView) (base : Nat) : Nat := k.getD (mload m base).val



def memberArrayView (k : Option Nat) (n : Nat) (bound : n < 2 ^ 256)
    (words : Fin n → Roadmap.Word) (m : ByteView) (base : Nat) : ByteView :=
  if k.isNone then dynamicUintView n bound words m base else wordListView (List.ofFn words) m base












theorem memberArrayHeapPut_run {E : Source.Env} {Γ : Source.RCtx} (s : Source.EMState E Γ) (root : Nat) (τ : Source.STy)
    (k : Option Nat) (n : Nat) (hl : ∀ x, k = some x → x = n) (values : Fin n → Source.Val E.layout τ)
    (typed : s.2.heap.ty root = some (.array .memory τ k)) :
    (Source.heapPut root ⟨_, memberArrayData E.layout τ k n hl values⟩ : Source.EM E Γ Unit).run s =
      (.ok (), withSourceHeap s (s.2.heap.write root (memberArrayData E.layout τ k n hl values) typed)) := by
  rcases s with ⟨locals, state⟩
  unfold Source.heapPut
  rw [Source.Hoare.run_bind]
  change (if ht : state.heap.ty root = some (.array .memory τ k) then
    Source.EM.setSt { state with heap := state.heap.write root (memberArrayData E.layout τ k n hl values) ht } else
    Source.EM.halt (.stuck "memory write type")).run ⟨locals, state⟩ = _
  rw [dif_pos typed]
  rfl








end Solidity.Yul.Views
