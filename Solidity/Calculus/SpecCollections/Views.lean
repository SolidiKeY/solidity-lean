import Solidity.Calculus.SpecCollections.Definedness
import Solidity.Theory.Typed.Leaves
import Solidity.Theory.Typed.Mem

/-!
# Arrays as sequences

KeY's `array2seq` with its rules `lenOfArray2seq` and `getOfArray2seq`, for a
storage array at a path and a memory array at an identity, and what each write of
the program logic does to the view: an element written is `s[i := v]`, a push is
`s ++ [v]`, a pop is the prefix without the last element, and a write elsewhere
leaves it.
-/

namespace Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {R : RefTy} {p : PrimTy}

/-! ## The scalar terms of the views -/

/-- `find(st, r[i])`, the index checked. -/
abbrev storGet (a : ArrTy R (.prim p)) (st : Tm C Γ .st) (r : Tm C Γ (.path (.ref R)))
    (i : Tm C Γ (.val .uint)) : Tm C Γ (.val p) := .app2 .find st (.app3 (.atIn (.arr a)) st r i)
/-- `save(st, r[i], v)`, the index checked. -/
abbrev storPut (a : ArrTy R (.prim p)) (st : Tm C Γ .st) (r : Tm C Γ (.path (.ref R)))
    (i : Tm C Γ (.val .uint)) (v : Tm C Γ (.val p)) : Tm C Γ .st :=
  .app3 .save st (.app3 (.atIn (.arr a)) st r i) (.app1 .sval v)
/-- `read(m, o[i])`. -/
abbrev memGet (a : ArrTy R (.prim p)) (m : Tm C Γ .mem) (o : Tm C Γ (.ident R))
    (i : Tm C Γ (.val .uint)) : Tm C Γ (.val p) := .app2 .read m (.app2 (.mat a) o i)
/-- `write(m, o[i], v)`. -/
abbrev memPut (a : ArrTy R (.prim p)) (m : Tm C Γ .mem) (o : Tm C Γ (.ident R))
    (i : Tm C Γ (.val .uint)) (v : Tm C Γ (.val p)) : Tm C Γ .mem :=
  .app3 .write m (.app2 (.mat a) o i) (.app1 .mval v)

/-! ## Values -/

/-- An array value's live words. -/
def words (a : ArrTy R (.prim p)) (v : SVal (.ref R)) : List p.Denote :=
  (arrElems a v).map fun (x : SVal (.prim p)) => (SVal.view x : p.Denote)

theorem storSeqV_eq {a : ArrTy R (.prim p)} {st : Storage C} {r : SRef C (.ref R)}
    {l : List p.Denote} :
    storSeqV a st r = some l ↔ ∃ v, st.find r = some v ∧ words a v = l :=
  Option.map_eq_some_iff

theorem prim_view (x : SVal (.prim p)) : x = .prim (SVal.view x : p.Denote) := by
  cases x; rfl

/-- An element in range, read. -/
theorem find_elem (a : ArrTy R (.prim p)) (st : Storage C) (r : SRef C (.ref R))
    (i : PrimTy.uint.Denote) (v : SVal (.ref R)) (hv : st.find r = some v) (x : p.Denote) :
    (∃ q, st.atT (.arr a) r i = some q ∧ st.find q = some (.prim x)) ↔
      (words a v)[i.1.toNat]? = some x := by
  cases a with
  | dyn =>
    cases v with
    | array e sh hn =>
      rename_i n
      have hl : e.toList.length = n := SVec.length_toList e
      have hw : words (.dyn (E := .prim p)) (.array e sh hn) =
        e.toList.map fun (x : SVal (.prim p)) => (SVal.view x : p.Denote) := rfl
      have hat : st.atT (.arr .dyn) r i =
          if i.1.toNat < n then some (r.append (.at i .nil)) else none := by
        simp only [Storage.atT, Storage.checkIndex, hv, Option.bind_eq_bind, Option.bind_some]
        show (if i.1.toNat < n then some () else none).bind _ = _
        split
        · rw [Option.bind_some, SRef.index, Path.index_dyn]
        · rfl
      rw [hat, hw, List.getElem?_map]
      by_cases hi : i.1.toNat < n
      · rw [if_pos hi]
        have hf : st.find (r.append (.at i .nil)) = e.toList[i.1.toNat]? := by
          rw [Storage.find_appendM, hv, Option.bind_some, SVal.findM_at_nil,
            List.getElem?_append_left (by omega)]
        constructor
        · rintro ⟨q, hq, h⟩
          cases hq
          rw [hf] at h
          rw [h]; rfl
        · intro h
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
          exact ⟨_, rfl, hf.trans (hy.trans (congrArg some (prim_view y)))⟩
      · rw [if_neg hi, List.getElem?_eq_none (by omega)]
        exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun h => (nomatch h)⟩
  | fixed =>
    cases v with
    | fixed e =>
      rename_i n
      have hl : e.toList.length = n := SVec.length_toList e
      have hw : words (.fixed (E := .prim p)) (.fixed e) =
        e.toList.map fun (x : SVal (.prim p)) => (SVal.view x : p.Denote) := rfl
      have hat : st.atT (.arr .fixed) r i =
          if i.1.toNat < n then some (r.append (.atF i .nil)) else none := by
        simp only [Storage.atT, Storage.checkIndex, hv, Option.bind_eq_bind, Option.bind_some]
        show (if i.1.toNat < n then some () else none).bind _ = _
        split
        · rw [Option.bind_some, SRef.index, Path.index_fixed]
        · rfl
      rw [hat, hw, List.getElem?_map]
      by_cases hi : i.1.toNat < n
      · rw [if_pos hi]
        have hf : st.find (r.append (.atF i .nil)) = e.toList[i.1.toNat]? := by
          rw [Storage.find_appendM, hv, Option.bind_some, SVal.findM_atF']
          cases e.toList[i.1.toNat]? with
          | none => rfl
          | some y => exact SVal.findM_nil' y
        constructor
        · rintro ⟨q, hq, h⟩
          cases hq
          rw [hf] at h
          rw [h]; rfl
        · intro h
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
          exact ⟨_, rfl, hf.trans (hy.trans (congrArg some (prim_view y)))⟩
      · rw [if_neg hi, List.getElem?_eq_none (by omega)]
        exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun h => (nomatch h)⟩

end Solidity.SpecCollections
