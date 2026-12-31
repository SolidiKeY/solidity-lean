import Solidity.Examples.Benchmark.Bytes.ByteAt
import Solidity.Examples.TotalSpecs.OZNonces

/-!
# Total specification of an indexed storage byte

`byteAt(i)` of `Examples/Benchmark/Bytes/ByteAt.lean`, `return data[i];` on a storage `bytes`.
Out of bounds the model reverts without data, where solc reverts with `Panic(0x32)`
(`docs/semantic-gaps.md`, "Panic data"): `RevertSpec` says that the call reverts, not with what.
That a call returns is said at the diamond, exhaustion aside.

* `byteAt_total`: `requires i < data.length`, the byte returned, a revert otherwise.
* `byteAt_storage`: a run that returns leaves the storage as it was.
* `byteAt_zero_returns`, `byteAt_bound`: its use at the diamond and at the box.
* `byteAt_twice`, `byteAt_twice_returns`: two calls with one index return one byte.
* `byteAt_true_not_total`: the control, by the empty `data`.
-/

namespace Solidity.Examples.TotalSpecs.ByteAt

open scoped Scoped
open Solidity.Examples.Benchmark.Bytes.ByteAt
open OZNonces (holds_modal_cons_of holds_modal_mono)
local instance : InContract := ⟨ByteAt⟩

/-- The call, for its arguments, its return and its body (`call_part%`). -/
def byteAtCall : Fml ByteAt [] := dl!{ [ bytes1 r = byteAt(i); ] true }

/-! ## A read at a symbolic index -/

/-- An index below a storage array's length, as the Theory reads it, passes the bounds check,
and a value is stored there. -/
theorem read_of_lt {C : Contract} {E : Ty} {st : Storage C} {r : SRef C (.ref (.array E))}
    {i : PrimTy.uint.Denote} {y : SVal (.ref (.array E))} (hy : st.find r = some y)
    (h : ((lenW (st.obs.len (.ref r))).bind fun n => some (decide (i.1 < n.1))) = some true) :
    st.checkIndex r (.arr .dyn) i = some () ∧ ∃ v, st.find (r.append (.at i .nil)) = some v := by
  cases y with
  | @array _ n e sh hn =>
    have hs : st.obs.len (.ref r) = n := by
      rw [Storage.obs_len_ref, SVal.obs_len, ← SVal.find_eq_findM]
      exact congrArg SVal.lenOf hy
    rw [hs, lenW, dif_pos hn] at h
    have h : i.1 < (n : Int) := of_decide_eq_true (Option.some.inj h)
    have h0 := (CloseS.uintRange i).1
    have hi : i.1.toNat < n := by omega
    constructor
    · simp only [Storage.checkIndex, hy, Option.bind_eq_bind, Option.bind_some]
      exact if_pos hi
    · have hl : i.1.toNat < (e.toList ++ sh.toList).length := by
        rw [List.length_append, SVec.length_toList]; exact Nat.lt_add_right _ hi
      refine ⟨(e.toList ++ sh.toList)[i.1.toNat], ?_⟩
      rw [Storage.find_append, hy, Option.bind_some, SVal.find_eq_findM, SVal.findM.eq_def]
      simp only [List.getElem?_eq_getElem hl, SVal.findM_nil']

/-- A snapshot of the storage, as the Theory reads it. -/
theorem denote_pvS {C : Contract} {Γ : Ctx} (σ : State C Γ) (i : Idx Γ .old) :
    (Tm.pvS i : Tm C Γ .st).denote σ = Storage.obs (σ.locV _ i) := rfl

/-- A leaf of `sol_symex` read at one state: every storage read of its hypotheses and its goal
at the storage and the locals of that state. -/
local macro "read_leaf" : tactic => `(tactic| (
  intro _
  simp only [close_rw_s, CloseS.landedAll_def]
  intros
  simp only [CloseS.denote_find, CloseS.denote_len, denote_pvS, CloseS.denote_at,
    CloseS.denote_root, CloseS.denote_pvV, CloseS.denote_storage, CloseS.Landed.storage_eq,
    CloseS.Landed.locV_eq, State.locV_push, CloseS.glob_storage, CloseS.push_storage] at *))

/-! ## The specification -/

/-- `i < data.length` -/
abbrev byteAtReq : Fml ByteAt [.val .uint] := cdlIn![uint se1]{ se1 < data.length }

/-- The index was in bounds, and the result is the byte stored there. -/
abbrev byteAtEns : Fml ByteAt [.val .uint, .oldNet, .old, .val .uint] :=
  cdlIn![uint se1, old, oldNet, uint res]{
    se1 < find(old, data.length) ∧ res = find(old, data[se1]) }

/-- Every word of `data` is kept, and its length. -/
abbrev byteAtFrame : Fml ByteAt [.val .uint, .oldNet, .old, .val .uint] :=
  cdlIn![uint se1, old, oldNet, uint res]{
    find(storage, data.length) = find(old, data.length) ∧
      (∀ uint k; find(storage, data[k]) = find(old, data[k])) }

/-- `requires i < data.length; ensures \result == \old(data[i]); assignable \nothing;`, a
revert otherwise, for a call in any context `Γ` and to any result local.  The first conjunct of
`ensures` repeats `requires` for the box, which owes none (`useTotalBoxC`); the frame is every
word of the one state variable `data`, and its length (`byteAt_storage`: the storage itself). -/
theorem byteAt_total {Γ : Ctx} {x : Var} {t : Option (Idx Γ (.val .uint))} :
    TotalSpec (CallRet.val .uint x t) (call_part% 2 byteAtCall) byteAtReq byteAtEns
      byteAtFrame := by
  have h := TotalSpec.ofValid' (args := call_part% 0 byteAtCall)
    (ret := call_part% 1 byteAtCall) (body := call_part% 2 byteAtCall) (req := byteAtReq)
    (ens := byteAtEns) (frame := byteAtFrame) ?_ ?_
  · exact ⟨h.normal, h.revert⟩
  · sol_symex
    read_leaf
    rename_i σ n h0 h1 h _ _
    obtain ⟨hc, v, hv⟩ := read_of_lt (st := σ.storage) (r := .ofRoot "data" rfl)
      (i := ⟨n, CloseS.inRange_uint_of h0 h1⟩) rfl h
    refine ⟨(), hc, v, hv, fun _ _ => ⟨h, ?_, rfl, fun _ _ _ => rfl⟩⟩
    show some (SVal.view v) = some (σ.storage.obs.word (.ref ((SRef.ofRoot "data" rfl).append
      (Path.index (.arr .dyn) ⟨n, CloseS.inRange_uint_of h0 h1⟩))))
    rw [Path.index_dyn, Storage.obs_word_ref_some hv]
  · sol_symex; sol_decide

/-- A run of the body that returns leaves the whole storage and the ledger as they were. -/
theorem byteAt_storage {σ : State ByteAt _} {o}
    (h : Prog.run σ (call_part% 2 byteAtCall) = .ok o) :
    o.st.storage = σ.storage ∧ o.st.net = σ.net :=
  (Prog.run_frame (μ := .view) _ rfl 0 h).1.keeps nofun

/-! ## The use rules -/

/-- `data.length > 0 → ⟨ r = byteAt(0); ⟩ r == data[0]`: the first byte of a nonempty `data` is
returned (exhaustion aside), by `byteAt_total` at the diamond. -/
theorem byteAt_zero_returns :
    ⊨ᶠ dl!{ ∀ uint r; (data.length > 0 → ⟨ r = byteAt(0); ⟩ r == data[0]) } := by
  total_contract .view byteAt_total
  all_goals (sol_symex; sol_decide)

/-- `[ r = byteAt(i); ] i < data.length`: a `byteAt(i)` that returns had `i` in bounds, by
`byteAt_total` at the box, which owes no `requires`. -/
theorem byteAt_bound : ⊨ᶠ dl!{ ∀ uint i; ∀ uint r; [ r = byteAt(i); ] i < data.length } := by
  total_contract .view byteAt_total
  all_goals (sol_symex; sol_decide)

/-! ## Two calls -/

/-- What the first of two calls leaves, at the box. -/
theorem first_box :
    ⊨ᶠ dl!{ ∀ uint i; ∀ uint r; ∀ uint s; [ r = byteAt(i); ] r == data[i] } := by
  total_contract .view byteAt_total
  · sol_symex; sol_decide
  · sol_symex; read_leaf; assumption

/-- …and what the second one does with it. -/
theorem second_box :
    ⊨ᶠ dl!{ ∀ uint i; ∀ uint r; ∀ uint s; (r == data[i] → [ s = byteAt(i); ] r == s) } := by
  total_contract .view byteAt_total
  · sol_symex; sol_decide
  · sol_symex; read_leaf
    rename_i hr _ hs _ _
    exact congrArg Subtype.val (Option.some.inj (hr.trans hs.symm))

/-- What the first of two calls leaves, at the diamond. -/
theorem first_diamond : ⊨ᶠ dl!{ ∀ uint i; ∀ uint r; ∀ uint s;
    (i < data.length → ⟨ r = byteAt(i); ⟩ (i < data.length ∧ r == data[i])) } := by
  total_contract .view byteAt_total
  · sol_symex; sol_decide
  · sol_symex; read_leaf; constructor <;> assumption

/-- …and what the second one does with it. -/
theorem second_diamond : ⊨ᶠ dl!{ ∀ uint i; ∀ uint r; ∀ uint s;
    ((i < data.length ∧ r == data[i]) → ⟨ s = byteAt(i); ⟩ r == s) } := by
  total_contract .view byteAt_total
  · sol_symex; sol_decide
  · sol_symex; read_leaf
    rename_i hr _ hs _ _
    exact congrArg Subtype.val (Option.some.inj (hr.trans hs.symm))

/-- **Two calls with one index return one byte**, each call by `byteAt_total`. -/
theorem byteAt_twice :
    ⊨ᶠ dl!{ ∀ uint i; ∀ uint r; ∀ uint s; [ r = byteAt(i); s = byteAt(i); ] r == s } :=
  fun σ i r s => holds_modal_cons_of <| holds_modal_mono (first_box σ i r s)
    fun τ hτ => second_box (τ.withEnv ()) τ.env.2.2.1 τ.env.2.1 τ.env.1 hτ

/-- …and in bounds both return (exhaustion aside). -/
theorem byteAt_twice_returns : ⊨ᶠ dl!{ ∀ uint i; ∀ uint r; ∀ uint s;
    (i < data.length → ⟨ r = byteAt(i); s = byteAt(i); ⟩ r == s) } :=
  fun σ i r s h => holds_modal_cons_of <| holds_modal_mono (first_diamond σ i r s h)
    fun τ hτ => second_diamond (τ.withEnv ()) τ.env.2.2.1 τ.env.2.1 τ.env.1 hτ

/-! ## The control -/

/-- **Control**: with `requires true` it is no total specification, whatever `ensures` and
frame: `byteAt(0)` reverts from the initial storage, whose `data` is empty. -/
theorem byteAt_true_not_total {ens frame} :
    ¬ TotalSpec (call_part% 1 byteAtCall) (call_part% 2 byteAtCall) cdlIn![uint se1]{ true }
      ens frame :=
  let σ : State ByteAt [.val .uint] := (State.init ByteAt).push (t := .val .uint) ⟨0, by decide⟩
  TotalSpec.not_of_reverts σ trivial
    (byteAt_total.revert σ fun h => nomatch (show some false = some true from h))

/-- info: 'Solidity.Examples.TotalSpecs.ByteAt.byteAt_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byteAt_total

/-- info: 'Solidity.Examples.TotalSpecs.ByteAt.byteAt_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byteAt_storage

/-- info: 'Solidity.Examples.TotalSpecs.ByteAt.byteAt_zero_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byteAt_zero_returns

/-- info: 'Solidity.Examples.TotalSpecs.ByteAt.byteAt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byteAt_bound

/-- info: 'Solidity.Examples.TotalSpecs.ByteAt.byteAt_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byteAt_twice

/-- info: 'Solidity.Examples.TotalSpecs.ByteAt.byteAt_twice_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byteAt_twice_returns

/-- info: 'Solidity.Examples.TotalSpecs.ByteAt.byteAt_true_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byteAt_true_not_total

end Solidity.Examples.TotalSpecs.ByteAt
