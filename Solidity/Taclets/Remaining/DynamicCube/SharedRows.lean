import Solidity.Solkey.Taclets.NestedArrays
import Solidity.Calculus.Closers
import Solidity.Taclets.Remaining.DynamicCube.Step

/-! `dynamicCubeSharedMemoryRowsCopyApart`: `m[1] = m[0]` makes two rows of a memory cube one
object, and `dfdTarget = m` copies it into storage twice, apart. -/

open Solidity Solidity.DynamicCube
open scoped Scoped

private theorem hT : Solkey.Taclets.NestedArrays.rootType "dfdTarget" = some Cube := rfl

/-- `sol_auto_theorem` walks by `sol_derive`, which stops at the nested place `m[i][j]` where
`sol_prove`'s walk goes on; here the walk is `sol_prove`'s. -/
local macro_rules | `(tactic| sol_derive) => `(tactic| sol_prove)

sol_auto_theorem Solkey.Taclets.NestedArrays.dynamicCubeSharedMemoryRowsCopyApart.proved :
    ⊢ Solkey.Taclets.NestedArrays.dynamicCubeSharedMemoryRowsCopyApart.problem := by
    refine valid_of_run fun st M ℓ => ?_
    dc_walk
    refine run_new_cube (by dc_ev) (by dc_ev) fun M1 m hm hrow hne => ?_
    obtain ⟨r0, m0, hc0⟩ := hrow n0 (by decide)
    obtain ⟨r1, m1, -⟩ := hrow n1 (by decide)
    obtain ⟨c0, r00, -⟩ := hc0 n0 (by decide)
    clear hrow hc0
    dc_walk
    refine run_new_cell (by dc_ev) (by dc_ev) fun M2 c hc hcl hcw hkI hk hkl => ?_
    replace m0 := hk m0
    replace m1 := hk m1
    replace r00 := hk r00
    replace hm := hkl hm
    have w0 := hcw n0 (by decide)
    clear hk hkl hcw hkI hne
    dc_walk
    obtain ⟨M3, w3, r00', kr, kw, kc, kl, ki⟩ := Mem.wr_cell r00 hc
    dc_write w3
    replace m0 := (kr _ _).trans m0
    replace m1 := (kr _ _).trans m1
    replace w0 := (kw _ _).trans w0
    replace hcl := (kl _ _).trans hcl
    replace hm := (kl _ _).trans hm
    clear r00 kr kw kc kl ki w3 hc
    dc_walk
    obtain ⟨M4, w4, w0', kr, kc, kw, kl, ki⟩ := Mem.wr_word (PrimTy.ofLit .uint 11 (by decide)) w0
    dc_write w4
    replace m0 := (kr _ _).trans m0
    replace m1 := (kr _ _).trans m1
    replace r00' := (kc _ _).trans r00'
    replace hcl := (kl _ _).trans hcl
    replace hm := (kl _ _).trans hm
    clear w0 kr kw kc kl ki w4
    dc_walk
    obtain ⟨M5, w5, m1', kc, kw, kr, kl, ki⟩ := Mem.wr_row m1 (Mem.is_of_rd_ref m0)
    dc_write w5
    replace m0 := (kr _ _ fun h => absurd h.2 (by decide)).trans m0
    replace r00' := (kc _ _).trans r00'
    replace w0' := (kw _ _).trans w0'
    replace hcl := (kl _ _).trans hcl
    replace hm := (kl _ _).trans hm
    clear m1 kr kw kc kl ki w5
    dc_walk
    obtain ⟨M6, w6, w0, kr, kc, kw, kl, ki⟩ := Mem.wr_word (PrimTy.ofLit .uint 41 (by decide)) w0'
    dc_write w6
    replace m0 := (kr _ _).trans m0
    replace m1' := (kr _ _).trans m1'
    replace r00' := (kc _ _).trans r00'
    replace hcl := (kl _ _).trans hcl
    replace hm := (kl _ _).trans hm
    clear w0' kr kw kc kl ki w6
    dc_walk
    all_goals
      obtain ⟨st1, d1, -, -⟩ := delete_root hT (st := st)
      dc_delete d1
      obtain ⟨v, hv, lv, hcv⟩ := Mem.val_cube hm
      obtain ⟨st2, s2, -, l2, cl2, wd2⟩ := write_root hT (st := st1) v
      dc_save s2
      have A := hcv n0 r0 n0 c m0 r00'
      have B := hcv n1 r0 n0 c m1' r00'
      have L : len (st2.get hT) = 2 := l2.trans lv
      have cA : cellLen (st2.get hT) n0 n0 = 1 := (cl2 _ _ (by rw [lv]; decide)).trans (A.1 _ hcl)
      have cB : cellLen (st2.get hT) n1 n0 = 1 := (cl2 _ _ (by rw [lv]; decide)).trans (B.1 _ hcl)
      have wB := (wd2 n1 n0 n0 (by rw [lv]; decide) (by rw [B.1 _ hcl]; decide)).trans (B.2 _ _ w0)
      have p0 := at_row hT (st := st2) (i := n0) (by rw [L]; decide)
      have q0 := at_cell hT (st := st2) (i := n0) (j := n0) (by rw [L]; decide) (by decide)
      have x0 := at_word hT (st := st2) (i := n0) (j := n0) (k := n0) (by rw [cA]; decide)
      dc_walk
      obtain ⟨st3, s3, -, l3, cl3, -, wf3⟩ := write_word hT (st := st2) (i := n0) (j := n0) (k := n0)
        (by rw [cA]; decide) (PrimTy.ofLit .uint 99 (by decide))
      dc_save s3
      have p1 := at_row hT (st := st3) (i := n1) (by rw [l3, L]; decide)
      have q1 := at_cell hT (st := st3) (i := n1) (j := n0) (by rw [l3, L]; decide) (by decide)
      have x1 := at_word hT (st := st3) (i := n1) (j := n0) (k := n0) (by rw [cl3, cB]; decide)
      have f1 := read_word hT (st := st3) (i := n1) (j := n0) (k := n0) (by rw [cl3, cB]; decide)
        ((wf3 _ _ _ fun h => absurd h.1 (by decide)).trans wB)
      dc_walk
