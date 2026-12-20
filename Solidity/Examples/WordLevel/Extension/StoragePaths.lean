import Solidity.WordLevel.Extension.StoragePaths
import Solidity.Yul.Layout.View

namespace Solidity.Examples.WordLevel.Extension.StoragePaths
open Solidity.WordLevel.Extension Solidity.Goals.Shrink Solidity.Storage.Representation
private def zero : PrimTy.uint.Denote := ⟨0, by decide⟩
private def one : PrimTy.uint.Denote := ⟨1, by decide⟩
private def seven : PrimTy.uint.Denote := ⟨7, by decide⟩
private def nine : PrimTy.uint.Denote := ⟨9, by decide⟩
private def fixed : LeafPath (.ref (.fixed Ty.uint 1)) (.sarr .word 1) .uint := .fixed zero (.leaf .uint)
private def outside : LeafPath (.ref (.fixed Ty.uint 1)) (.sarr .word 1) .uint := .fixed one (.leaf .uint)
private def live : LeafPath (.ref (.array Ty.uint)) (.darr .word) .uint := .dynamic zero (.leaf .uint)
private def shadow : LeafPath (.ref (.array Ty.uint)) (.darr .word) .uint := .dynamic one (.leaf .uint)
private def nested : LeafPath (.ref (.mapping .bool (.ref (.array Ty.uint)))) (.map (.darr .word)) .uint := .mapping true live
private def P : Params := ⟨fun _ => 4, false, .viaIR⟩
private def m : Phys := ⟨fun a => if a.val = 0 then toWord 1 else toWord 7, fun _ => toWord 0, fun _ => 0⟩

/-- `uint[1] a; a[0]` is inline; `a[1] = 9` fails before a write. -/
example : fixed.locate (.root 5) = .root 5 ∧ outside.liveWrite Yul.Layout.view.geometry P (.root 0) m nine = none := ⟨rfl, rfl⟩

/-- `m[true][0]` has a mapping hash followed by a dynamic-data hash. -/
example : nested.locate (.root 5) = .data (.hash 1 (.root 5) 0) 0 := rfl

private def array : SVal (.ref (.array Ty.uint)) := .array (.cons (.prim seven) .nil) (.cons (.prim nine) .nil) (by decide)

/-- At live length one, the raw shadow slot exists but cannot be written through live access. -/
example : array.find shadow.path = some (.prim nine) ∧ array.findLive shadow.path = none ∧
    shadow.liveWrite Yul.Layout.view.geometry P (.root 0) m nine = none := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [array, shadow, LeafPath.path, SVal.find_at, SVec.toList_cons, SVec.toList_nil,
      SList.toList_cons, SList.toList_nil, List.cons_append, List.nil_append]; rfl
  · apply array_live_missing; decide

/-- A live array write preserves the length header in a separated physical run. -/
example {w : Store} {xs : List Storage.Loc} {L R : Nat} {pres : List Storage.Pre}
    (rep : ValueRep array (.darr .word) (.root 0) w) (transport : LeafPath.PhysicalTransport P xs w m)
    (run : FiniteRun (2 ^ 256) L R P.hash pres xs) (covered : ∀ x ∈ live.observations (.root 0), x ∈ xs) :
    ∃ target m', array.save live.path (.prim nine) = some target ∧
      live.liveWrite Yul.Layout.view.geometry P (.root 0) m nine = some m' ∧ m'.storage (toWord 0) = m.storage (toWord 0) := by
  have found : array.findLive live.path = some (.prim seven) := by
    rw [SVal.findLive_eq_findLiveM]
    simp only [array, live, LeafPath.path, SVal.findLiveM, SVec.toList_cons, SVec.toList_nil]; rfl
  obtain ⟨target, m', saved, wrote, _, _, frame, _, _⟩ :=
    live.live_write_correct Yul.Layout.view_geometric P rep transport run covered found nine
  exact ⟨target, m', saved, wrote, frame _ (by decide)⟩

/-- `mapping(bool => uint)` reads its intrinsic default for an absent key. -/
example : (SVal.map (K := .bool) SMap.nil (.prim seven)).find (.key true .nil) = some (.prim seven) ∧
    (LeafPath.mapping (K := .bool) true (.leaf .uint)).liveRead Yul.Layout.view.geometry P (.root 0) m = some (.leaf 7) := by
  constructor
  · simp only [SVal.find_key, SMap.toList_nil, Semantics.lookupBy, SVal.find_nil]
  · simp only [LeafPath.liveRead, LeafPath.liveLoc, Option.bind_some]
    rw [Yul.Layout.view_geometric.key P .storage _ _ trivial]
    exact WordLevel.read32 Yul.Layout.view_geometric P (toWord 4) m
end Solidity.Examples.WordLevel.Extension.StoragePaths
