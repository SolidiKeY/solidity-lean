import Solidity.Yul.Views.InventoryObject

/-! Decoded updates over an ACTUAL finite typed owned inventory. These are
indexed Source.Data objects and existing ownership witnesses, not a syntax/IR
or a second semantic state. Every proof below is derived from concrete decoders
and real Source.heapPut/Heap.write; no inverse/safety/output law inputs. -/
namespace Solidity.Yul.Views

structure OwnedInventoryUpdate {E : Source.Env} {origin h : Source.Heap E.layout}
    (allocated : Placement origin) (p : Placement h) where
  entry : MixedHeapEntry p
  object : InventoryObject p entry.ty
  fits : object.shape.size ≤ (allocated.shape entry.id).size



def runInventoryUpdates {E : Source.Env} {Γ : Source.RCtx} {origin h : Source.Heap E.layout}
    {allocated : Placement origin} {p : Placement h} : List (OwnedInventoryUpdate allocated p) → Source.EM E Γ Unit
  | [] => pure ()
  | u::rest => do
    Source.heapPut u.entry.id ⟨u.entry.ty,u.object.data⟩
    runInventoryUpdates rest


theorem runInventoryUpdates_MemOK {E : Source.Env} {Γ : Source.RCtx} {origin h : Source.Heap E.layout}
    {allocated : Placement origin} {p : Placement h} (us : List (OwnedInventoryUpdate allocated p))
    (H : Source.HeapTy) (s : Source.EMState E Γ)
    (values : ∀ u ∈ us, Source.DataOK E s.2.heap.ty u.object.data) (ok : Source.MemOK E H s) :
    Source.MemOK E H ((runInventoryUpdates us).run s).2 := by
  induction us generalizing s with
  | nil => exact ok
  | cons u rest ih =>
    have first := heapPutConcrete_MemOK H s u.entry.id u.object.data (values u List.mem_cons_self)
      u.object.top u.object.image.inner ok
    have types := heapPutConcrete_types s u.entry.id u.object.data
    rw [runInventoryUpdates,Source.Hoare.run_bind]
    cases run : (Source.heapPut u.entry.id ⟨u.entry.ty,u.object.data⟩ : Source.EM E Γ Unit).run s with
    | mk result out =>
      have good : Source.MemOK E H out := by simpa only [run] using first
      cases result with
      | error e => exact good
      | ok value =>
        have same : out.2.heap.ty = s.2.heap.ty := by simpa only [run] using types
        exact ih out (fun v member => by rw [same]; exact values v (List.mem_cons_of_mem _ member)) good


end Solidity.Yul.Views
