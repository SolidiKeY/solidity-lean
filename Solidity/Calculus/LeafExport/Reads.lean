import Solidity.Calculus.Closers

/-!
# A leaf's storage reads as functions on integers

`sol_export` (module `Solidity.Calculus.LeafExport.Tactic`) turns a leaf into a goal over
`Int`, `Bool` and functions between them.  A read of a `uint` slot, at a
root or at one `uint` key of a mapping, is the value of one function of the
key: `LeafExport.rdU st r`, `LeafExport.m1 st r h a`.  A key out of range
reads the slot at the default key; every key a leaf reads carries its
range, so the read lemmas below apply to it.  A read the lemmas do not
match (a non-`uint` key or value, a struct member, an array slot) is left
as it is.

Each lemma here is an equation between reads of one typed storage: nothing
in this file changes what a leaf says.  What `sol_export` adds to a leaf is
a read named; what it drops is the state, by `generalize` and `clear`,
which only strengthen a goal.
-/
namespace Solidity.LeafExport

variable {C : Contract}

/-- `n` as a `uint` key, the default key when out of range. -/
def ukey (n : Int) : PrimTy.uint.Denote :=
  if h : PrimTy.uint.inRange n = true then ⟨n, h⟩ else PrimTy.dflt .uint

theorem ukey_of {n : Int} (h : PrimTy.uint.inRange n = true) : ukey n = ⟨n, h⟩ := by
  simp only [ukey, h, dite_true]

/-- The `uint` at a reference, `0` when absent. -/
def rdU (st : Storage C) (r : SRef C (.prim .uint)) : Int :=
  ((st.find r).getD (SVal.prim (PrimTy.dflt .uint))).view.val

/-- `m[a]` of a root `mapping(uint => uint)`. -/
def m1 (st : Storage C) (r : Name)
    (h : C.rootType r = some (.ref (.mapping .uint (.prim .uint)))) (a : Int) : Int :=
  rdU st ((SRef.ofRoot r h).append (Path.key (ukey a) Path.nil))

/-! ## Reads named -/

theorem read_rdU (st : Storage C) (r : SRef C (.prim .uint)) :
    ((st.find r).getD (SVal.prim (PrimTy.dflt .uint))).view.val = rdU st r := rfl

theorem rdU_m1 (st : Storage C) (r : Name)
    (h : C.rootType r = some (.ref (.mapping .uint (.prim .uint)))) (a : Int)
    (ha : PrimTy.uint.inRange a = true) :
    rdU st ((SRef.ofRoot r h).append (Path.key ⟨a, ha⟩ Path.nil)) = m1 st r h a := by
  simp only [m1, ukey_of ha]

theorem ukey_val (x : PrimTy.uint.Denote) : ukey x.val = x := by
  rw [ukey_of x.2]; rfl

theorem rdU_m1v (st : Storage C) (r : Name)
    (h : C.rootType r = some (.ref (.mapping .uint (.prim .uint)))) (x : PrimTy.uint.Denote) :
    rdU st ((SRef.ofRoot r h).append (Path.key x Path.nil)) = m1 st r h x.val := by
  simp only [m1, ukey_val]

/-- A write's landed value, read. -/
theorem rdU_of_find {st : Storage C} {r : SRef C (.prim .uint)} {x : PrimTy.uint.Denote}
    (h : st.find r = some (SVal.prim x)) : rdU st r = x.val := by
  simp only [rdU, h, Option.getD_some, SVal.view_prim]

/-! ## Conversions read as integers -/

theorem uint_inRange_iff (a : Int) : PrimTy.uint.inRange a = true ↔
    0 ≤ a ∧ a < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
  simp only [PrimTy.inRange, decide_eq_true_eq]; exact Iff.rfl

/-- `CloseS.uintOf n` read as an integer: `n` in range, `0` outside. -/
theorem uintOf_val_ite (n : Int) : (CloseS.uintOf n).val =
    if 0 ≤ n ∧ n < 115792089237316195423570985008687907853269984665640564039457584007913129639936
    then n else 0 := by
  unfold CloseS.uintOf
  by_cases h : PrimTy.uint.inRange n = true
  · rw [dif_pos h, if_pos ((uint_inRange_iff n).1 h)]
  · rw [dif_neg h, if_neg (fun h' => h ((uint_inRange_iff n).2 h'))]

end Solidity.LeafExport
