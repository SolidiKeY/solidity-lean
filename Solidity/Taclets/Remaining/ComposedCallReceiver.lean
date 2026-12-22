import Solidity.Taclets.Remaining.ComposedCallReceiver.FirstRow
import Solidity.Taclets.Remaining.ComposedCallReceiver.Rows
import Solidity.Taclets.Remaining.ComposedCallReceiver.Basket

/-!
# `storageArrayMethodReferencesComposedCallReceiver` derived by `⊢`

`sol_prove` closes this body's leaves through every push and delete at once and runs out
of memory (`Solidity/Taclets/StorageArrays/Report.lean`).  Here the walk only collects its
leaves (`Tails`), they are cut before `delete matrix` at `3 <= matrix.length` (`Entry`),
and each is closed from that fact alone (`FirstRow`, `Rows`, `Basket`).
-/

open Solidity Solidity.Taclets.Remaining.ComposedCallReceiver
open scoped Scoped

theorem Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComposedCallReceiver.proved :
    ⊢ Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComposedCallReceiver.problem := by
  refine of_leafFmls 256 leafFmls_problem ?_ (by decide +kernel)
  simp only [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl, List.map_cons, List.map_nil,
    List.forall_mem_cons]
  exact ⟨valid_of_cut entry_threeRows tail0_valid, valid_of_cut entry_threeRows tail1_valid,
    valid_of_cut entry_threeRows tail2_valid, valid_of_cut entry_threeRows tail3_valid,
    valid_of_cut entry_threeRows tail4_valid, valid_of_cut entry_threeRows tail5_valid,
    valid_of_cut entry_threeRows tail6_valid, valid_of_cut entry_threeRows tail7_valid,
    valid_of_cut entry_threeRows tail8_valid, nofun⟩

/--
info: 'Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComposedCallReceiver.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComposedCallReceiver.proved
