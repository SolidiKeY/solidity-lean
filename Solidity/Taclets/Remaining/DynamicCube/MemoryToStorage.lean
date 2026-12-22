import Solidity.Solkey.Taclets.NestedArrays
import Solidity.Calculus.Closers
import Solidity.Taclets.Remaining.DynamicCube.Walk

/-! `dynamicCubeMemoryToStorageIsDeep`: `dfdTarget = m` copies every level of a memory cube over
what `dfdTarget` held, its length too. -/

open Solidity Solidity.DynamicCube
open scoped Scoped

private theorem hT : Solkey.Taclets.NestedArrays.rootType "dfdTarget" = some Cube := rfl

/-- `sol_auto_theorem` walks by `sol_derive`, which stops at the nested place `m[i][j]` where
`sol_prove`'s walk goes on; here the walk is `sol_prove`'s. -/
local macro_rules | `(tactic| sol_derive) => `(tactic| sol_prove)

sol_auto_theorem Solkey.Taclets.NestedArrays.dynamicCubeMemoryToStorageIsDeep.proved :
    ⊢ Solkey.Taclets.NestedArrays.dynamicCubeMemoryToStorageIsDeep.problem := by
    refine valid_of_run fun st M ℓ => ?_
    dc_walk
    refine run_new_cube (by dc_ev) (by dc_ev) fun M1 m hm hrow hne => ?_
    obtain ⟨r0, m0, hc0⟩ := hrow n0 (by decide)
    obtain ⟨r1, m1, hc1⟩ := hrow n1 (by decide)
    obtain ⟨c0, r00, -⟩ := hc0 n0 (by decide)
    obtain ⟨c1, r11, -⟩ := hc1 n1 (by decide)
    have ne := hne _ _ _ _ (by decide) m0 m1
    clear hrow hc0 hc1 hne
    dc_walk
    refine run_new_cell (by dc_ev) (by dc_ev) fun M2 c hc hcl hcw hkI hk hkl => ?_
    replace m0 := hk m0
    replace m1 := hk m1
    replace r00 := hk r00
    replace r11 := hk r11
    replace hm := hkl hm
    have w0 := hcw n0 (by decide)
    clear hk hkl hcw hkI
    dc_walk
    obtain ⟨M3, w3, r00', kr, kw, kc, kl, ki⟩ := Mem.wr_cell r00 hc
    dc_write w3
    replace m0 := (kr _ _).trans m0
    replace m1 := (kr _ _).trans m1
    replace r11 := (kc _ _ fun h => ne h.1).trans r11
    replace w0 := (kw _ _).trans w0
    replace hcl := (kl _ _).trans hcl
    replace hm := (kl _ _).trans hm
    replace hc := (ki _ _).2 hc
    clear r00 kr kw kc kl ki w3
    dc_walk
    obtain ⟨M4, w4, w0', kr, kc, kw, kl, ki⟩ := Mem.wr_word (PrimTy.ofLit .uint 11 (by decide)) w0
    dc_write w4
    replace m0 := (kr _ _).trans m0
    replace m1 := (kr _ _).trans m1
    replace r00' := (kc _ _).trans r00'
    replace r11 := (kc _ _).trans r11
    replace hcl := (kl _ _).trans hcl
    replace hm := (kl _ _).trans hm
    replace hc := (ki _ _).2 hc
    clear w0 kr kw kc kl ki w4
    dc_walk
    refine run_new_cell (by dc_ev) (by dc_ev) fun M5 d hd hdl hdw hkI hk hkl => ?_
    have ncd := (hkI hc).2
    replace m0 := hk m0
    replace m1 := hk m1
    replace r00' := hk r00'
    replace r11 := hk r11
    replace w0' := hk w0'
    replace hm := hkl hm
    replace hcl := hkl hcl
    have w1 := hdw n1 (by decide)
    clear hk hkl hdw hkI
    dc_walk
    obtain ⟨M6, w6, r11', kr, kw, kc, kl, ki⟩ := Mem.wr_cell r11 hd
    dc_write w6
    replace m0 := (kr _ _).trans m0
    replace m1 := (kr _ _).trans m1
    replace r00' := (kc _ _ fun h => ne h.1.symm).trans r00'
    replace w0' := (kw _ _).trans w0'
    replace w1 := (kw _ _).trans w1
    replace hcl := (kl _ _).trans hcl
    replace hdl := (kl _ _).trans hdl
    replace hm := (kl _ _).trans hm
    clear r11 kr kw kc kl ki w6
    dc_walk
    obtain ⟨M7, w7, w1', kr, kc, kw, kl, ki⟩ := Mem.wr_word (PrimTy.ofLit .uint 122 (by decide)) w1
    dc_write w7
    replace m0 := (kr _ _).trans m0
    replace m1 := (kr _ _).trans m1
    replace r00' := (kc _ _).trans r00'
    replace r11' := (kc _ _).trans r11'
    replace w0' := (kw _ _ fun h => ncd h.1.symm).trans w0'
    replace hcl := (kl _ _).trans hcl
    replace hdl := (kl _ _).trans hdl
    replace hm := (kl _ _).trans hm
    clear w1 kr kw kc kl ki w7
    dc_walk
    obtain ⟨st1, d1, -, l1⟩ := delete_root hT (st := st)
    dc_delete d1
    refine run_pushSlot (by dc_ev) (find_root hT) fun st2 h2 => ?_
    have l2 := (push_root hT h2).2.1
    rw [l1] at l2
    have p := at_row hT (st := st2) (i := n0) (by rw [l2]; decide)
    have q := at_cell hT (st := st2) (i := n0) (j := n0) (by rw [l2]; decide) (by decide)
    obtain ⟨_, f⟩ := find_cell hT (st := st2) (i := n0) (j := n0) (by rw [l2]; decide) (by decide)
    dc_walk
    refine run_push (by dc_ev) (by dc_ev) f fun st3 _ => ?_
    clear p q f
    obtain ⟨v, hv, lv, hcv⟩ := Mem.val_cube hm
    obtain ⟨st4, s4, -, l4, cl4, wd4⟩ := write_root hT (st := st3) v
    dc_walk
    dc_save s4
    have A := hcv n0 r0 n0 c m0 r00'
    have B := hcv n1 r1 n1 d m1 r11'
    have L : len (st4.get hT) = 2 := l4.trans lv
    have cA : cellLen (st4.get hT) n0 n0 = 1 := (cl4 _ _ (by rw [lv]; decide)).trans (A.1 _ hcl)
    have cB : cellLen (st4.get hT) n1 n1 = 2 := (cl4 _ _ (by rw [lv]; decide)).trans (B.1 _ hdl)
    have wA := (wd4 n0 n0 n0 (by rw [lv]; decide) (by rw [A.1 _ hcl]; decide)).trans (A.2 _ _ w0')
    dc_walk
    obtain ⟨M8, w8, -, kr, kc, kw, -⟩ := Mem.wr_word (PrimTy.ofLit .uint 99 (by decide)) w0'
    dc_write w8
    replace m1 := (kr _ _).trans m1
    replace r11' := (kc _ _).trans r11'
    replace w1' := (kw _ _ fun h => ncd h.1).trans w1'
    clear m0 r00' w0' kr kw kc w8
    have n := read_len hT (n := PrimTy.ofLit .uint 2 (by decide)) L
    have p := at_row hT (st := st4) (i := n0) (by rw [L]; decide)
    have q := at_cell hT (st := st4) (i := n0) (j := n0) (by rw [L]; decide) (by decide)
    have x := at_word hT (st := st4) (i := n0) (j := n0) (k := n0) (by rw [cA]; decide)
    have f := read_word hT (st := st4) (i := n0) (j := n0) (k := n0) (by rw [cA]; decide) wA
    have p' := at_row hT (st := st4) (i := n1) (by rw [L]; decide)
    have q' := at_cell hT (st := st4) (i := n1) (j := n1) (by rw [L]; decide) (by decide)
    have x' := at_word hT (st := st4) (i := n1) (j := n1) (k := n1) (by rw [cB]; decide)
    dc_walk
    all_goals
      obtain ⟨st5, s5, -⟩ := write_word hT (st := st4) (i := n1) (j := n1) (k := n1)
        (by rw [cB]; decide) (PrimTy.ofLit .uint 77 (by decide))
      dc_save s5
      dc_walk
