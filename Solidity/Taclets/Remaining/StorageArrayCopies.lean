import Solidity.Taclets.Remaining.StorageArrayPushes

/-! The functions of `taclets/StorageArrays.sol` that copy a storage array over a longer or a
shorter one and read the target back, derived by `⊢`.

Each read after the copy goes through every write before it, which puts the leaves past the
bounds of the closer (`LFml.boundsOk`), as for the pushes of `StorageArrayPushes`: the walk is
`sol_prove`'s (`of_walkBy`) and its leaves are closed without those bounds (`checkFree`). -/

open Solidity
open scoped Scoped
open Solidity.Taclets.Remaining Solidity.Taclets.Remaining.StorageArrayPushes

local instance StorageArrayCopies.inContract : InContract := ⟨Solkey.Taclets.StorageArrays⟩

/-- The longest of these programs: its walk takes more than 256 steps. -/
theorem Solkey.Taclets.StorageArrays.mappingArrayCopyLongerIntoShorter.proved :
    ⊢ Solkey.Taclets.StorageArrays.mappingArrayCopyLongerIntoShorter.problem :=
  of_walkBy checkFree_valid 320 (by decide +kernel)

theorem Solkey.Taclets.StorageArrays.mappingArrayCopyShorterIntoLonger.proved :
    ⊢ Solkey.Taclets.StorageArrays.mappingArrayCopyShorterIntoLonger.problem :=
  of_walkBy checkFree_valid 256 (by decide +kernel)

theorem Solkey.Taclets.StorageArrays.fixedRowsCopyShorterIntoLonger.proved :
    ⊢ Solkey.Taclets.StorageArrays.fixedRowsCopyShorterIntoLonger.problem :=
  of_walkBy checkFree_valid 256 (by decide +kernel)

theorem Solkey.Taclets.StorageArrays.structArrayCopyShorterIntoLonger.proved :
    ⊢ Solkey.Taclets.StorageArrays.structArrayCopyShorterIntoLonger.problem :=
  of_walkBy checkFree_valid 256 (by decide +kernel)

theorem Solkey.Taclets.StorageArrays.basketArrayElementCopyShorterIntoLonger.proved :
    ⊢ Solkey.Taclets.StorageArrays.basketArrayElementCopyShorterIntoLonger.problem :=
  of_walkBy checkFree_valid 256 (by decide +kernel)

/--
info: 'Solkey.Taclets.StorageArrays.mappingArrayCopyLongerIntoShorter.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.StorageArrays.mappingArrayCopyLongerIntoShorter.proved

/--
info: 'Solkey.Taclets.StorageArrays.mappingArrayCopyShorterIntoLonger.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.StorageArrays.mappingArrayCopyShorterIntoLonger.proved

/--
info: 'Solkey.Taclets.StorageArrays.fixedRowsCopyShorterIntoLonger.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.StorageArrays.fixedRowsCopyShorterIntoLonger.proved

/--
info: 'Solkey.Taclets.StorageArrays.structArrayCopyShorterIntoLonger.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.StorageArrays.structArrayCopyShorterIntoLonger.proved

/--
info: 'Solkey.Taclets.StorageArrays.basketArrayElementCopyShorterIntoLonger.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.StorageArrays.basketArrayElementCopyShorterIntoLonger.proved
