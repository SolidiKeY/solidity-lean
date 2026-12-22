import Solidity.Solkey.Taclets.NestedArrays
import Solidity.Calculus.Closers
import Solidity.Taclets.Remaining.DynamicCube.Step

/-! `dynamicCubeStorageToMemoryIsDeep`: `m = dfd` copies every level of a storage cube, so a
write on either side does not reach the other. The pushes into `dfd` may land on slots an
earlier life of the array left dirty: the proof uses only that a pushed cell is not empty. -/

open Solidity Solidity.DynamicCube
open scoped Scoped

private theorem hD : Solkey.Taclets.NestedArrays.rootType "dfd" = some Cube := rfl

/-- `sol_auto_theorem` walks by `sol_derive`, which stops at the nested place `m[i][j]` where
`sol_prove`'s walk goes on; here the walk is `sol_prove`'s. -/
local macro_rules | `(tactic| sol_derive) => `(tactic| sol_prove)

sol_auto_theorem Solkey.Taclets.NestedArrays.dynamicCubeStorageToMemoryIsDeep.proved :
    ⊢ Solkey.Taclets.NestedArrays.dynamicCubeStorageToMemoryIsDeep.problem := by
    refine valid_of_run fun st M ℓ => ?_
    dc_walk
    obtain ⟨st1, d1, -, l1⟩ := delete_root hD (st := st)
    dc_delete d1
    refine run_pushSlot (by dc_ev) (find_root hD) fun st2 h2 => ?_
    have l2 := (push_root hD h2).2.1
    rw [l1] at l2
    refine run_pushSlot (by dc_ev) (find_root hD) fun st3 h3 => ?_
    have l3 := (push_root hD h3).2.1
    rw [l2] at l3
    have p := at_row hD (st := st3) (i := n0) (by rw [l3]; decide)
    have q := at_cell hD (st := st3) (i := n0) (j := n0) (by rw [l3]; decide) (by decide)
    obtain ⟨_, f⟩ := find_cell hD (st := st3) (i := n0) (j := n0) (by rw [l3]; decide) (by decide)
    dc_walk
    refine run_pushSlot (by dc_ev) f fun st4 h4 => ?_
    obtain ⟨-, l4, c4, -, -⟩ := push_cell hD h4
    rw [l3] at l4
    clear p q f
    have p := at_row hD (st := st4) (i := n0) (by rw [l4]; decide)
    have q := at_cell hD (st := st4) (i := n0) (j := n0) (by rw [l4]; decide) (by decide)
    have x := at_word hD (st := st4) (i := n0) (j := n0) (k := n0) (by rw [c4]; exact Nat.succ_pos _)
    dc_walk
    obtain ⟨st5, s5, -, l5, c5, w5, -⟩ := write_word hD (st := st4) (i := n0) (j := n0) (k := n0)
      (by rw [c4]; exact Nat.succ_pos _) (PrimTy.ofLit .uint 11 (by decide))
    dc_save s5
    rw [l4] at l5
    clear p q x
    have p := at_row hD (st := st5) (i := n1) (by rw [l5]; decide)
    have q := at_cell hD (st := st5) (i := n1) (j := n1) (by rw [l5]; decide) (by decide)
    obtain ⟨_, f⟩ := find_cell hD (st := st5) (i := n1) (j := n1) (by rw [l5]; decide) (by decide)
    dc_walk
    refine run_pushSlot (by dc_ev) f fun st6 h6 => ?_
    obtain ⟨-, l6, c6, e6, w6⟩ := push_cell hD h6
    rw [l5] at l6
    clear p q f
    have p := at_row hD (st := st6) (i := n1) (by rw [l6]; decide)
    have q := at_cell hD (st := st6) (i := n1) (j := n1) (by rw [l6]; decide) (by decide)
    obtain ⟨_, f⟩ := find_cell hD (st := st6) (i := n1) (j := n1) (by rw [l6]; decide) (by decide)
    dc_walk
    refine run_pushSlot (by dc_ev) f fun st7 h7 => ?_
    obtain ⟨-, l7, c7, e7, w7⟩ := push_cell hD h7
    rw [l6] at l7
    clear p q f
    have ne : ¬ (n1 = n0 ∧ n1 = n0) := fun h => absurd h.1 (by decide)
    have k5 : 0 < cellLen (st5.get hD) n0 n0 := by rw [c5, c4]; exact Nat.succ_pos _
    have k6 : 0 < cellLen (st6.get hD) n0 n0 := by rw [e6 _ _ ne]; exact k5
    have k7 : 0 < cellLen (st7.get hD) n0 n0 := by rw [e7 _ _ ne]; exact k6
    have j7 : 1 < cellLen (st7.get hD) n1 n1 := by rw [c7, c6]; omega
    have v7 := (w7 n0 n0 n0 k6).trans ((w6 n0 n0 n0 k5).trans w5)
    have p := at_row hD (st := st7) (i := n1) (by rw [l7]; decide)
    have q := at_cell hD (st := st7) (i := n1) (j := n1) (by rw [l7]; decide) (by decide)
    have x := at_word hD (st := st7) (i := n1) (j := n1) (k := n1) j7
    dc_walk
    obtain ⟨st8, s8, -, l8, c8, w8, f8⟩ := write_word hD (st := st7) (i := n1) (j := n1) (k := n1)
      j7 (PrimTy.ofLit .uint 122 (by decide))
    dc_save s8
    rw [l7] at l8
    rw [← c8] at k7 j7
    have v8 := (f8 n0 n0 n0 fun h => absurd h.1 (by decide)).trans v7
    clear p q x
    have g := find_root hD (st := st8)
    dc_walk
    refine run_copy_cube (by dc_ev) (by dc_ev) fun M1 m hm => ?_
    clear g
    obtain ⟨r0, m0⟩ := hm.row n0 (by rw [l8]; decide)
    obtain ⟨r1, m1⟩ := hm.row n1 (by rw [l8]; decide)
    obtain ⟨c0, _, r00, -, -⟩ := hm.cell _ _ m0 n0 (by decide)
    obtain ⟨c1, _, r11, -, -⟩ := hm.cell _ _ m1 n1 (by decide)
    have y0 := (hm.word _ _ _ _ m0 r00 n0 k7).trans (congrArg some v8)
    have y1 := hm.word _ _ _ _ m1 r11 n1 j7
    have p := at_row hD (st := st8) (i := n0) (by rw [l8]; decide)
    have q := at_cell hD (st := st8) (i := n0) (j := n0) (by rw [l8]; decide) (by decide)
    have x := at_word hD (st := st8) (i := n0) (j := n0) (k := n0) k7
    dc_walk
    obtain ⟨st9, s9, -, l9, c9, -, f9⟩ := write_word hD (st := st8) (i := n0) (j := n0) (k := n0)
      k7 (PrimTy.ofLit .uint 99 (by decide))
    dc_save s9
    rw [l8] at l9
    clear p q x
    dc_walk
    all_goals
      obtain ⟨M2, w2, -⟩ := Mem.wr_word (PrimTy.ofLit .uint 77 (by decide)) y1
      dc_write w2
      rw [← c9] at j7
      have v9 := (f9 n1 n1 n1 fun h => absurd h.1 (by decide)).trans w8
      have p := at_row hD (st := st9) (i := n1) (by rw [l9]; decide)
      have q := at_cell hD (st := st9) (i := n1) (j := n1) (by rw [l9]; decide) (by decide)
      have x := at_word hD (st := st9) (i := n1) (j := n1) (k := n1) j7
      have f := read_word hD (st := st9) (i := n1) (j := n1) (k := n1) j7 v9
      dc_walk
