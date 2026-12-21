import Solidity.Evm.MemoryDefaultCompile
import Solidity.Evm.MemoryStructCopySource
import Solidity.Backend.MemoryOps.Snapshot
import Solidity.Source.Hoare

/-! Signature-only obligations for G33/G35 memory defaults and copies. These records are
specifications, not inhabited certificates or coverage claims. The existing
intrinsic heap, storage-copy fold and word allocator remain the only models. -/
namespace Solidity.Backend.MemoryCopies
open Solidity.Evm Solidity.Evm.Memory

structure StorageHeapCertificate {R : RefTy} (value : SVal (.ref R))
    (hm : (Ty.ref R).mapFree = true) : Prop where
  keeps : ∀ {H : HTy} (hp : Heap H),
    Heap.Keeps (value.copyStToM hp hm).ext hp (value.copyStToM hp hm).heap
  fresh : ∀ {H : HTy} (hp : Heap H), H.length ≤ (value.copyStToM hp hm).val.id
  contents : ∀ {H : HTy} (hp : Heap H),
    MVal.copyMToSt (value.copyStToM hp hm).heap (value.copyStToM hp hm).val = value.strip

/-- Capacity-conditional G35.01 helper contract. The input value is already
resolved. This is not a total compiler certificate: storage loads, checked size
failures and Source refinement remain additional obligations. In particular an
uninhabited capacity antecedent cannot establish total compilation. -/
structure StorageWordCertificate {R : RefTy} (value : SVal (.ref R))
    (hm : (Ty.ref R).mapFree = true) (cost : Nat) where
  code : List Instr
  heap : StorageHeapCertificate value hm
  positive : 0 < cost
  correct : ∀ {H : HTy} (hp : Heap H) (base : Nat → Fin W) (frame : Nat)
    (cursor : Fin W) (m : Machine), Objects.AllocatorRepr hp base frame cursor m →
    ∀ hs : cursor.val + cost < W,
    let g := value.copyStToM hp hm
    ∃ base' m', run code m = .ok (m'.push (.val (base' g.val.id))) 0 ∧
      Objects.AllocatorRepr g.heap base' frame ⟨cursor.val + cost, hs⟩ m' ∧
      BaseExtends H base base' ∧ m' = {m with mem := m'.mem} ∧
      (∀ addr, 0 < addr → addr < cursor.val → m'.mem addr = m.mem addr)


end Solidity.Backend.MemoryCopies
