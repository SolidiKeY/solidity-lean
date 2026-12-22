import Solidity.Solkey.Taclets.NestedArrays
import Solidity.Calculus.Closers
import Solidity.Taclets.Remaining.DynamicCube.Step

/-! `dynamicCubePushCopiesNestedElement`: `dfd.push(dfdTarget[0])` copies a row with its cells, so
a later write to `dfdTarget[0]` does not reach `dfd[1]`. -/

open Solidity Solidity.DynamicCube
open scoped Scoped

private theorem hD : Solkey.Taclets.NestedArrays.rootType "dfd" = some Cube := rfl
private theorem hT : Solkey.Taclets.NestedArrays.rootType "dfdTarget" = some Cube := rfl

/-- `sol_auto_theorem` walks by `sol_derive`, which stops at the nested place `m[i][j]` where
`sol_prove`'s walk goes on; here the walk is `sol_prove`'s. -/
local macro_rules | `(tactic| sol_derive) => `(tactic| sol_prove)

sol_auto_theorem Solkey.Taclets.NestedArrays.dynamicCubePushCopiesNestedElement.proved :
    ⊢ Solkey.Taclets.NestedArrays.dynamicCubePushCopiesNestedElement.problem := by
    refine valid_of_run fun st M ℓ => ?_
    dc_walk
    obtain ⟨st1, d1, -, l1⟩ := delete_root hD (st := st)
    dc_delete d1
    refine run_pushSlot (by dc_ev) (find_root hD) fun st2 h2 => ?_
    have l2 := (push_root hD h2).2.1
    rw [l1] at l2
    obtain ⟨st3, d3, o3, t3⟩ := delete_root hT (st := st2)
    dc_delete d3
    have DT : "dfd" ≠ "dfdTarget" := by decide
    have TD : "dfdTarget" ≠ "dfd" := by decide
    have l3 := (o3.keep hD DT).1.trans l2
    refine run_pushSlot (by dc_ev) (find_root hT) fun st4 h4 => ?_
    obtain ⟨o4, t4, -⟩ := push_root hT h4
    rw [t3] at t4
    have l4 := (o4.keep hD DT).1.trans l3
    have p := at_row hT (st := st4) (i := n0) (by rw [t4]; decide)
    have q := at_cell hT (st := st4) (i := n0) (j := n0) (by rw [t4]; decide) (by decide)
    obtain ⟨_, f⟩ := find_cell hT (st := st4) (i := n0) (j := n0) (by rw [t4]; decide) (by decide)
    dc_walk
    refine run_pushSlot (by dc_ev) f fun st5 h5 => ?_
    obtain ⟨o5, t5, c5, -, -⟩ := push_cell hT h5
    rw [t4] at t5
    have l5 := (o5.keep hD DT).1.trans l4
    clear p q f
    have k5 : 0 < cellLen (st5.get hT) n0 n0 := by rw [c5]; exact Nat.succ_pos _
    have p := at_row hT (st := st5) (i := n0) (by rw [t5]; decide)
    have q := at_cell hT (st := st5) (i := n0) (j := n0) (by rw [t5]; decide) (by decide)
    have x := at_word hT (st := st5) (i := n0) (j := n0) (k := n0) k5
    dc_walk
    obtain ⟨st6, s6, o6, t6, c6, w6, -⟩ := write_word hT (st := st5) (i := n0) (j := n0) (k := n0)
      k5 (PrimTy.ofLit .uint 11 (by decide))
    dc_save s6
    rw [t5] at t6
    have l6 := (o6.keep hD DT).1.trans l5
    have k6 : 0 < cellLen (st6.get hT) n0 n0 := by rw [c6]; exact k5
    clear p q x
    have p := at_row hT (st := st6) (i := n0) (by rw [t6]; decide)
    have q := at_cell hT (st := st6) (i := n0) (j := n1) (by rw [t6]; decide) (by decide)
    obtain ⟨_, f⟩ := find_cell hT (st := st6) (i := n0) (j := n1) (by rw [t6]; decide) (by decide)
    dc_walk
    refine run_pushSlot (by dc_ev) f fun st7 h7 => ?_
    obtain ⟨o7, t7, c7, e7, w7⟩ := push_cell hT h7
    rw [t6] at t7
    have l7 := (o7.keep hD DT).1.trans l6
    clear p q f
    have k7 : 0 < cellLen (st7.get hT) n0 n0 := by
      rw [e7 _ _ fun h => absurd h.2 (by decide)]; exact k6
    have j7 : 0 < cellLen (st7.get hT) n0 n1 := by rw [c7]; exact Nat.succ_pos _
    have v7 := (w7 n0 n0 n0 k6).trans w6
    have p := at_row hT (st := st7) (i := n0) (by rw [t7]; decide)
    have q := at_cell hT (st := st7) (i := n0) (j := n1) (by rw [t7]; decide) (by decide)
    have x := at_word hT (st := st7) (i := n0) (j := n1) (k := n0) j7
    dc_walk
    obtain ⟨st8, s8, o8, t8, c8, w8, f8⟩ := write_word hT (st := st7) (i := n0) (j := n1) (k := n0)
      j7 (PrimTy.ofLit .uint 12 (by decide))
    dc_save s8
    rw [t7] at t8
    have l8 := (o8.keep hD DT).1.trans l7
    rw [← c8] at k7 j7
    have v8 := (f8 n0 n0 n0 fun h => absurd h.2.1 (by decide)).trans v7
    clear p q x
    have p := at_row hT (st := st8) (i := n0) (by rw [t8]; decide)
    obtain ⟨y, fy, cy, wy⟩ := find_row hT (st := st8) (i := n0) (by rw [t8]; decide)
    dc_walk
    refine run_push (by dc_ev) (by dc_ev) (find_root hD) fun st9 h9 => ?_
    obtain ⟨o9, l9, c9, w9⟩ := push_row hD h9
    rw [l8] at l9 c9 w9
    have t9 := (o9.keep hT TD).1.trans t8
    have k9 := (o9.keep hT TD).2.1 n0 n0
    have a0 : 0 < cellLen (st9.get hD) n1 n0 := by rw [show n1 = uintOfNat 1 from by decide, c9 _ (by decide), cy]; exact k7
    have a1 : 0 < cellLen (st9.get hD) n1 n1 := by
      have := c9 n1 (by decide); rw [cy] at this
      exact Nat.lt_of_lt_of_le j7 (Nat.le_of_eq this.symm)
    have b0 := (w9 n0 n0 (by decide) (by rw [cy]; exact k7)).trans ((wy _ _).trans v8)
    have b1 := (w9 n1 n0 (by decide) (by rw [cy]; exact j7)).trans ((wy _ _).trans w8)
    clear p
    have p := at_row hT (st := st9) (i := n0) (by rw [t9]; decide)
    have q := at_cell hT (st := st9) (i := n0) (j := n0) (by rw [t9]; decide) (by decide)
    have x := at_word hT (st := st9) (i := n0) (j := n0) (k := n0) (by rw [k9]; exact k7)
    dc_walk
    obtain ⟨st10, s10, o10, -⟩ := write_word hT (st := st9) (i := n0) (j := n0) (k := n0)
      (by rw [k9]; exact k7) (PrimTy.ofLit .uint 99 (by decide))
    dc_save s10
    obtain ⟨l10, c10, w10⟩ := o10.keep hD DT
    rw [l9] at l10
    rw [← c10] at a0 a1
    replace b0 := (w10 _ _ _).trans b0
    replace b1 := (w10 _ _ _).trans b1
    clear p q x
    have n := read_len hD (n := PrimTy.ofLit .uint 2 (by decide)) l10
    have p := at_row hD (st := st10) (i := n1) (by rw [l10]; decide)
    have q := at_cell hD (st := st10) (i := n1) (j := n0) (by rw [l10]; decide) (by decide)
    have q' := at_cell hD (st := st10) (i := n1) (j := n1) (by rw [l10]; decide) (by decide)
    have x := at_word hD (st := st10) (i := n1) (j := n0) (k := n0) a0
    have x' := at_word hD (st := st10) (i := n1) (j := n1) (k := n0) a1
    have f := read_word hD (st := st10) (i := n1) (j := n0) (k := n0) a0 b0
    have f' := read_word hD (st := st10) (i := n1) (j := n1) (k := n0) a1 b1
    dc_walk
