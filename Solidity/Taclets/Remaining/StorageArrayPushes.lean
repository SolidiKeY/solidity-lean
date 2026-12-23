import Solidity.Solkey.Taclets.StorageArrays
import Solidity.Taclets.Remaining.StorageBitwise

/-! The functions of `taclets/StorageArrays.sol` that push empty slots after a delete or pop
of a nested array and read them back, derived by `⊢`.

An empty push recycles the slot past the live end as it is, so the reads are zero only where
the delete cleared that slot: where the array was long enough before it.  The pushes that make
it so are in the leaf's update history, past the bounds of the closer (`LFml.boundsOk`), which
limit its work and are no premise of its soundness.  The walk is `sol_prove`'s (`of_walkBy`);
its leaves are closed without those bounds. -/

open Solidity Decide
open scoped Scoped

namespace Solidity.Taclets.Remaining.StorageArrayPushes

variable {C : Contract}

/-- `LFml.decideMem` on a leaf, without `LFml.boundsOk`. -/
def checkFree (ψ : Fml C []) : Bool :=
  (ψ.toLS true SymS.init).any (·.decideMem)

/-- What `checkFree` closes is valid. -/
theorem checkFree_valid {ψ : Fml C []} (h : checkFree ψ = true) : Fml.Valid ψ := by
  obtain ⟨l, hl, h⟩ := Option.any_eq_true .. |>.1 h
  exact Fml.Valid.of_toLS hl (LFml.decideMem_valid h)

/-- `checkFree` on both parts of a leaf cut at `mid` (`cutAt`). -/
def checkFreeCut (n : Nat) (mid ψ : Fml C []) : Bool :=
  (cutAt mid n ψ).any fun r => checkFree r.1 && checkFree (.imp mid r.2)

/-- What `checkFreeCut` closes is valid. -/
theorem checkFreeCut_valid (n : Nat) (mid : Fml C []) {ψ : Fml C []}
    (h : checkFreeCut n mid ψ = true) : Fml.Valid ψ := by
  simp only [checkFreeCut, Option.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨r, hr, ha, hb⟩ := h
  exact fun σ => cutAt_sound hr (checkFree_valid hb) σ (checkFree_valid ha σ)

local instance : InContract := ⟨Solkey.Taclets.StorageArrays⟩

/-- `basketsByKey[1].items` gets `5` and `6`, so `delete basketsByKey[1]` clears the two slots
the empty pushes recycle: both read `0`, and `basketsByKey[2]` keeps its `9`. -/
theorem _root_.Solkey.Taclets.StorageArrays.mappingStructArrayFieldDeleteThenPushReadsZero.proved :
    ⊢ Solkey.Taclets.StorageArrays.mappingStructArrayFieldDeleteThenPushReadsZero.problem :=
  of_walkBy checkFree_valid 256 (by decide +kernel)

/-- The `pop` clears the slot the next `push()` recycles, and `delete tokensByKey[1]`, of an
array two long, the slot of the last one: each pushed `Token` reads `value == 0`. -/
theorem _root_.Solkey.Taclets.StorageArrays.mappingStructArrayPopDeletePushReadsZero.proved :
    ⊢ Solkey.Taclets.StorageArrays.mappingStructArrayPopDeletePushReadsZero.problem :=
  of_walkBy checkFree_valid 256 (by decide +kernel)

/-- Three pushes make `signedValues` at least three long, all that is kept of them (the cut,
behind the three updates in front of the `delete`); so the `delete`
clears the slots `push() -= 4`, `--push()` and `push()--` recycle, and they count from `0`. -/
theorem _root_.Solkey.Taclets.StorageArrays.storagePushCompoundSigned.proved :
    ⊢ Solkey.Taclets.StorageArrays.storagePushCompoundSigned.problem :=
  of_walkBy (checkFreeCut_valid 2 dl!{ 3 <= signedValues.length }) 256 (by decide +kernel)

end Solidity.Taclets.Remaining.StorageArrayPushes

/--
info: 'Solkey.Taclets.StorageArrays.mappingStructArrayFieldDeleteThenPushReadsZero.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.StorageArrays.mappingStructArrayFieldDeleteThenPushReadsZero.proved

/--
info: 'Solkey.Taclets.StorageArrays.mappingStructArrayPopDeletePushReadsZero.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.StorageArrays.mappingStructArrayPopDeletePushReadsZero.proved

/--
info: 'Solkey.Taclets.StorageArrays.storagePushCompoundSigned.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.StorageArrays.storagePushCompoundSigned.proved
