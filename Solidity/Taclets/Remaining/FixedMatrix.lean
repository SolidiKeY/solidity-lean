import Solidity.Solkey.Taclets.NestedArrays
import Solidity.Taclets.Remaining.FixedMatrix.Step

/-! # `taclets/NestedArrays.sol`: the copies of a fixed matrix

The four functions of `NestedArrays/Report.lean` that copy a `uint[2][2]` between storage and
memory.  `sol_prove` walks each; its leaves read elements after a deep copy, and are stepped
through their updates by the shared lemmas on matrices (`FixedMatrix/Memory.lean`,
`FixedMatrix/Storage.lean`): a script names the writes, reads and copies of its function. -/

open Solidity FixedMatrix
open scoped Scoped

theorem Solkey.Taclets.NestedArrays.fixedMatrixStorageToMemoryIsDeep.proved :
    ⊢ Solkey.Taclets.NestedArrays.fixedMatrixStorageToMemoryIsDeep.problem := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_merge
  all_goals
    matrix_start
    obtain ⟨_, _, hs, S⟩ := delete_matrix st₀
      (SRef.ofRoot "ff" rfl : SRef Solkey.Taclets.NestedArrays (.ref (MatTy .uint 2 2))) rfl
    matrix_go [hs]
    matrix_save S u0 u0 (word 11)
    matrix_save S u1 u1 (word 22)
    obtain ⟨w, hw, hc⟩ := S.whole (by decide) (by decide)
    matrix_go [hw]
    obtain ⟨_, M, _⟩ := copySt_matrix _ w rfl hc
    matrix_keep M
    matrix_push M
    matrix_save S u0 u0 (word 99)
    matrix_keep M
    matrix_read M u0 u0 (word 11) []
    matrix_check
  all_goals
    matrix_go []
    matrix_keep M
    matrix_write M u1 u1 (word 77)
    matrix_push M
    matrix_find S u1 u1 (word 22)
    matrix_keep M
    matrix_check
  all_goals
    matrix_go []
    exact trivial

theorem Solkey.Taclets.NestedArrays.fixedMatrixMemoryToStorageIsDeep.proved :
    ⊢ Solkey.Taclets.NestedArrays.fixedMatrixMemoryToStorageIsDeep.problem := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_merge
  all_goals
    matrix_start
    matrix_new M
    matrix_write M u0 u0 (word 11)
    matrix_write M u1 u1 (word 22)
    obtain ⟨_, _, hs, S⟩ := delete_matrix st₀
      (SRef.ofRoot "ffTarget" rfl : SRef Solkey.Taclets.NestedArrays (.ref (MatTy .uint 2 2))) rfl
    matrix_go [hs]
    matrix_keep M
    matrix_push M
    matrix_save S u0 u0 (word 71)
    matrix_keep M
    matrix_push M
    matrix_save S u1 u1 (word 82)
    matrix_keep M
    matrix_copy S M
    matrix_write M u0 u0 (word 99)
    matrix_push M
    matrix_find S u0 u0 (word 11)
    matrix_keep M
    matrix_check
  all_goals
    matrix_go []
    matrix_keep M
    matrix_push M
    matrix_save S u1 u1 (word 77)
    matrix_keep M
    matrix_read M u1 u1 (word 22) [r01, r10]
    matrix_check
  all_goals
    matrix_go []
    exact trivial

theorem Solkey.Taclets.NestedArrays.fixedMatrixSharedMemoryRowsCopyApart.proved :
    ⊢ Solkey.Taclets.NestedArrays.fixedMatrixSharedMemoryRowsCopyApart.problem := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_merge
  all_goals
    matrix_start
    matrix_new M
    matrix_write M u0 u0 (word 11)
    matrix_write M u1 u0 (word 21)
    -- `m[1] = m[0]`: one row object from here on
    have h1 := M.rows u0 (by decide)
    obtain ⟨_, hs, M⟩ := M.writeRow (i := u1) (l := u0) (by decide) (by decide)
    matrix_go [h1, hs]
    matrix_keep M
    matrix_write M u0 u0 (word 41)
    matrix_read M u1 u0 (word 41) []
    matrix_check
  all_goals
    obtain ⟨_, _, hs, S⟩ := delete_matrix st₀
      (SRef.ofRoot "ffTarget" rfl : SRef Solkey.Taclets.NestedArrays (.ref (MatTy .uint 2 2))) rfl
    matrix_go [hs]
    matrix_keep M
    matrix_push M
    matrix_save S u1 u0 (word 81)
    matrix_keep M
    matrix_copy S M
    matrix_push M
    matrix_save S u0 u0 (word 99)
    matrix_keep M
    matrix_push M
    matrix_find S u1 u0 (word 41)
    matrix_keep M
    matrix_check
  all_goals
    matrix_go []
    matrix_keep M
    matrix_read M u0 u0 (word 41) []
    matrix_check
  all_goals
    matrix_go []
    exact trivial

theorem Solkey.Taclets.NestedArrays.fixedMemoryMatrixIntoDynamicRows.proved :
    ⊢ Solkey.Taclets.NestedArrays.fixedMemoryMatrixIntoDynamicRows.problem := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_merge
  all_goals
    matrix_start
    matrix_new M
    matrix_write M u0 u0 (word 11)
    matrix_write M u1 u1 (word 22)
    obtain ⟨_, _, h1, h2⟩ := delete_array st₀
      (SRef.ofRoot "df" rfl : SRef Solkey.Taclets.NestedArrays (.ref (.array (.ref (Row .uint 2))))) rfl
    obtain ⟨_, _, _, _, h3, h4, -, S⟩ := push_matrix h2
    matrix_go [h1, h3, h4]
    matrix_keep M
    matrix_push M
    matrix_save S u0 u0 (word 71)
    matrix_keep M
    obtain ⟨_, hw⟩ := S.root_some (by decide) (by decide)
    obtain ⟨_, hc, h⟩ := M.copyMem (by decide)
    obtain ⟨_, _, hs, S, hl⟩ := write_fixedCopy hw (.dynamicChecked _ _ rfl) h
    matrix_go [hc, hs]
    matrix_keep M
    matrix_write M u0 u0 (word 99)
    replace hl : _ = some (word 2) := hl
    matrix_go [hl]
    matrix_check
  all_goals
    matrix_go []
    have h1 := S.at1 (i := u0) (by decide)
    matrix_go [h1]
    matrix_check
  all_goals
    matrix_go []
    matrix_find S u0 u0 (word 11)
    matrix_check
  all_goals
    matrix_go []
    matrix_find S u1 u1 (word 22)
    matrix_check
  all_goals
    matrix_go []
    exact trivial

/--
info: 'Solkey.Taclets.NestedArrays.fixedMatrixStorageToMemoryIsDeep.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solkey.Taclets.NestedArrays.fixedMatrixStorageToMemoryIsDeep.proved
/--
info: 'Solkey.Taclets.NestedArrays.fixedMatrixMemoryToStorageIsDeep.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solkey.Taclets.NestedArrays.fixedMatrixMemoryToStorageIsDeep.proved
/--
info: 'Solkey.Taclets.NestedArrays.fixedMatrixSharedMemoryRowsCopyApart.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solkey.Taclets.NestedArrays.fixedMatrixSharedMemoryRowsCopyApart.proved
/--
info: 'Solkey.Taclets.NestedArrays.fixedMemoryMatrixIntoDynamicRows.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solkey.Taclets.NestedArrays.fixedMemoryMatrixIntoDynamicRows.proved
