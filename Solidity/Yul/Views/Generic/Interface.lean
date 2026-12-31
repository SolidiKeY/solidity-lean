import Solidity.Yul.Views.Generic.Traversal

/-!
# Live storage inventories, once

`OwnershipInterface` is the explicit record a storage family supplies: its registered
fixed paths, its dynamic headers and the elements a header exposes at a length. The raw
snapshot, its writeback and the traversal of the actual typed source, with their laws,
are stated once over the record. All views below are `finiteView`, one read per path.
-/
namespace Solidity.Yul.Views.Generic

/-- What varies between storage families at one account. The only source fact a family
proves is `readLen`: a viewed header determines the actual `Source.readLen` result. -/
structure OwnershipInterface (E : Source.Env) (a : Roadmap.Address) where
  roots : List (ScalarPath E.layout (E.lay a))
  roots_bank : ∀ c ∈ roots, E.transientRoot c.path = false
  Entry : Type
  entries : List Entry
  path : Entry → Source.SPath
  header : Entry → ScalarPath E.layout (E.lay a)
  header_root : ∀ e, header e ∈ roots
  header_word : ∀ e, E.lay a (header e).path = .int .u256
  elements : Entry → Roadmap.Evm.Fixed → Roadmap.Word → List (ScalarPath E.layout (E.lay a))
  elements_bank : ∀ e fixed n, ∀ c ∈ elements e fixed n, E.transientRoot c.path = false
  readLen : ∀ {Γ} (F : Source.Fr) (s : Source.EMState E Γ) (m : SlotView) (e : Entry), F.this = a →
    scalarPathView (header e).path (header e).codec (header e).slot (s.2.ex.world.accounts a).storage m →
    (Source.readLen F (path e)).run s = (.ok (m (header e).slot).val,s)

namespace OwnershipInterface
variable {E : Source.Env} {a : Roadmap.Address} {Γ : Source.RCtx} (I : OwnershipInterface E a)
  (fixed : Roadmap.Evm.Fixed)

/-- Registered paths once, then every live element of every header of the raw map. -/
def snapshot (m : SlotView) : List (ScalarPath E.layout (E.lay a)) :=
  I.roots ++ I.entries.flatMap (fun e => I.elements e fixed (m (I.header e).slot))

theorem root_member (m : SlotView) (c) (member : c ∈ I.roots) : c ∈ I.snapshot fixed m :=
  List.mem_append_left _ member

theorem live_member (m : SlotView) (e : I.Entry) (here : e ∈ I.entries) (c)
    (member : c ∈ I.elements e fixed (m (I.header e).slot)) : c ∈ I.snapshot fixed m :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,here,member⟩)

theorem bank (m : SlotView) (c) (member : c ∈ I.snapshot fixed m) : E.transientRoot c.path = false := by
  rcases List.mem_append.mp member with root | live
  · exact I.roots_bank c root
  · obtain ⟨e,_,inside⟩ := List.mem_flatMap.mp live
    exact I.elements_bank e fixed _ c inside

/-- The separation check examines computed physical fields; `none` is unsupported
preparation, not execution. -/
def writeback (m : SlotView) (s : Source.Storage E.layout (E.lay a)) :=
  if packedSeparationCheck (I.snapshot fixed m) then packedStoreWriteback (I.snapshot fixed m) m s else none

theorem writeback_reencode (m : SlotView) (s out : Source.Storage E.layout (E.lay a)) (residual : SlotView)
    (step : I.writeback fixed m s = some (out,residual)) : finiteEncode (I.snapshot fixed m) out residual = some m := by
  unfold writeback at step
  split at step
  · rename_i checked
    exact packedStoreWriteback_reencode _ _ _ _ _ ((packedSeparationCheck_iff _).mp checked) step
  · cases step

theorem writeback_unselected (m : SlotView) (s out : Source.Storage E.layout (E.lay a)) (residual : SlotView)
    (step : I.writeback fixed m s = some (out,residual)) (q : Source.SPath)
    (unselected : ∀ c ∈ I.snapshot fixed m, q ≠ c.path) : out.cell q = s.cell q := by
  unfold writeback at step
  split at step
  · exact packedStoreWriteback_other _ _ _ _ _ step q unselected
  · cases step

theorem writeback_unchanged (m : SlotView) (s : Source.Storage E.layout (E.lay a))
    (checked : packedSeparationCheck (I.snapshot fixed m) = true) (view : finiteView (I.snapshot fixed m) s m) :
    I.writeback fixed m s = some (s,packedMask (I.snapshot fixed m) m) := by
  unfold writeback
  rw [if_pos checked]
  exact packedStoreWriteback_unchanged _ _ _ _ view rfl

/-- Live elements by the ACTUAL `Source.readLen` at each header. -/
def sourceElements? (F : Source.Fr) (s : Source.EMState E Γ) :
    List I.Entry → Option (List (ScalarPath E.layout (E.lay a)))
  | [] => some []
  | e::rest => do
    let n ← (Source.readLen F (I.path e)).run s |>.1.toOption
    let here ← if bound : n < 2^256 then some (I.elements e fixed ⟨n,bound⟩) else none
    let tail ← sourceElements? F s rest
    some (here++tail)

def sourceInventory? (F : Source.Fr) (s : Source.EMState E Γ) :=
  (I.sourceElements? fixed F s I.entries).map (I.roots ++ ·)

theorem sourceInventory_roots (F : Source.Fr) (s : Source.EMState E Γ) (old)
    (ready : I.sourceInventory? fixed F s = some old) (c) (member : c ∈ I.roots) : c ∈ old := by
  obtain ⟨tail,_,same⟩ := Option.map_eq_some_iff.mp ready
  rw [← same]
  exact List.mem_append_left _ member

/-- Viewed headers alone determine the source traversal. -/
theorem sourceInventory_headers (F : Source.Fr) (s : Source.EMState E Γ) (m : SlotView) (here : F.this = a)
    (view : ∀ e, scalarPathView (I.header e).path (I.header e).codec (I.header e).slot
      (s.2.ex.world.accounts a).storage m) :
    I.sourceInventory? fixed F s = some (I.snapshot fixed m) := by
  have elements : ∀ es, I.sourceElements? fixed F s es =
      some (es.flatMap (fun e => I.elements e fixed (m (I.header e).slot))) := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [sourceElements?,I.readLen F s m e here (view e),ih]
      dsimp only [Except.toOption,Bind.bind,Option.bind]
      rw [dif_pos (m (I.header e).slot).isLt]
      rfl
  unfold sourceInventory?
  rw [elements]
  rfl

theorem sourceInventory_view (F : Source.Fr) (s : Source.EMState E Γ) (m : SlotView)
    (view : finiteView I.roots (s.2.ex.world.accounts a).storage m) (here : F.this = a := by rfl) :
    I.sourceInventory? fixed F s = some (I.snapshot fixed m) :=
  I.sourceInventory_headers fixed F s m here (fun e => view _ (I.header_root e))

/-- A declared inventory is a traversal that never fails on a raw map. -/
abbrev traversal : Traversal E a where
  source? := I.sourceInventory? fixed
  snapshot? := fun m => some (I.snapshot fixed m)
  source_of_snapshot := by
    intro Γ F s m cs here same view
    cases same
    exact I.sourceInventory_view fixed F s m (fun c member => view c (I.root_member fixed m c member)) here
  snapshot_of_source := by
    intro Γ F s m cs here ready view
    exact (I.sourceInventory_view fixed F s m
      (fun c member => view c (I.sourceInventory_roots fixed F s cs ready c member)) here).symm.trans ready

end OwnershipInterface
end Solidity.Yul.Views.Generic
