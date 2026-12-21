import Solidity.Yul.Views.MemoryTransport

/-! Constructive joint canonical ordinary-memory preparation. Both actual
objects are decoded from one physical snapshot; real heapPut operations then
run in the selected order. A failed decoder is None, never a source no-op.
Source errors retain their complete Except/state and stop the actual bind. -/
namespace Solidity.Yul.Views

theorem heapPutConcrete_run {E : Source.Env} {Γ : Source.RCtx} (s : Source.EMState E Γ)
    (root : Nat) {τ : Source.STy} (d : Source.Data E.layout τ) (typed : s.2.heap.ty root = some τ) :
    (Source.heapPut root ⟨τ, d⟩ : Source.EM E Γ Unit).run s =
      (.ok (), withSourceHeap s (s.2.heap.write root d typed)) := by
  rcases s with ⟨locals, state⟩
  unfold Source.heapPut
  rw [Source.Hoare.run_bind]
  change (if ht : state.heap.ty root = some τ then
    Source.EM.setSt {state with heap := state.heap.write root d ht} else
    Source.EM.halt (.stuck "memory write type")).run ⟨locals, state⟩ = _
  rw [dif_pos typed]
  rfl

theorem heapPutConcrete_error {E : Source.Env} {Γ : Source.RCtx} (s : Source.EMState E Γ)
    (root : Nat) {τ : Source.STy} (d : Source.Data E.layout τ) (wrong : s.2.heap.ty root ≠ some τ) :
    (Source.heapPut root ⟨τ, d⟩ : Source.EM E Γ Unit).run s = (.error (.stuck "memory write type"), s) := by
  rcases s with ⟨locals, state⟩
  unfold Source.heapPut
  rw [Source.Hoare.run_bind]
  change (if ht : state.heap.ty root = some τ then
    Source.EM.setSt {state with heap := state.heap.write root d ht} else
    Source.EM.halt (.stuck "memory write type")).run ⟨locals, state⟩ = _
  rw [dif_neg wrong]
  rfl

theorem heapPutConcrete_types {E : Source.Env} {Γ : Source.RCtx} (s : Source.EMState E Γ)
    (root : Nat) {τ : Source.STy} (d : Source.Data E.layout τ) :
    ((Source.heapPut root ⟨τ, d⟩ : Source.EM E Γ Unit).run s).2.2.heap.ty = s.2.heap.ty := by
  by_cases typed : s.2.heap.ty root = some τ
  · rw [heapPutConcrete_run s root d typed]
    exact funext (fun a => Source.Heap.write_ty s.2.heap root a d typed)
  · rw [heapPutConcrete_error s root d typed]

theorem heapPutConcrete_MemOK {E : Source.Env} {Γ : Source.RCtx} (H : Source.HeapTy)
    (s : Source.EMState E Γ) (root : Nat) {τ : Source.STy} (d : Source.Data E.layout τ)
    (valid : Source.DataOK E s.2.heap.ty d) (top : Source.Data.Top d) (inner : Source.Data.Inner d)
    (ok : Source.MemOK E H s) : Source.MemOK E H ((Source.heapPut root ⟨τ, d⟩ : Source.EM E Γ Unit).run s).2 := by
  have one := Source.heapPut_ok (E := E) (Γ := Γ) (H := H) root ⟨τ, d⟩ s ⟨ok.1, valid⟩
  have two := Source.heapPut_top (E := E) (Γ := Γ) root ⟨τ, d⟩ s ⟨ok.2.1, top⟩
  have three := Source.heapPut_inner (E := E) (Γ := Γ) root ⟨τ, d⟩ s ⟨ok.2.2, inner⟩
  cases run : (Source.heapPut root ⟨τ, d⟩ : Source.EM E Γ Unit).run s with
  | mk result out => cases result with
    | ok value => exact ⟨by simpa only [run] using one, by simpa only [run] using two, by simpa only [run] using three⟩
    | error e =>
      have em : Source.EMOK E H out ∧ (Source.NotStuck e ∨ out.2.heap.ty root ≠ some τ) := by simpa only [run] using one
      exact ⟨em.1, by simpa only [run] using two, by simpa only [run] using three⟩









end Solidity.Yul.Views
