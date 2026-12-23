import Solidity.Solkey.Taclets.Loops

/-! Reads of a storage array of words at a quantified index, in the Theory's reading: the
slot read by `find(storage, xs[q])`, and that slot after a write at another symbolic
index, by the cases `q = i` and `q ≠ i` (solkey's `selectOnSaveCons`). -/

open Solidity

namespace Solidity.Taclets.Remaining.LoopsSpecPrefix

variable {C : Contract} {Γ : Ctx}

/-- `find(storage, xs[q])`, `q` the local bound last, reads the word of the state's storage
at the slot `q` of the root array `xs`. -/
theorem denote_find_index (τ : State C Γ) (q : PrimTy.uint.Denote) {p : PrimTy} (r : Name)
    (h : C.rootType r = some (.ref (.array (.prim p)))) :
    (Tm.app2 .find (.app0 .storage)
      (.app2 (.at (.arr .dyn)) (.app0 (.root r h)) (.pvV .here)) : Tm C _ (.val p)).denote
        (τ.push (t := .val .uint) q) =
      some (τ.storage.obs.word (.ref ((SRef.ofRoot r h).append (.at q .nil)))) := by
  simp only [CloseS.denote_find, CloseS.denote_storage, CloseS.denote_root, CloseS.denote_at,
    CloseS.denote_pvV, Option.getD_some, Path.index_dyn, SLoc.app_ref]
  rfl

/-- After `xs[i] = v` the slot `q` reads `v` where `i = q`, and what it read before
elsewhere. -/
theorem word_write {p : PrimTy} {st st' : Storage C} (r : SRef C (.ref (.array (.prim p))))
    {i : PrimTy.uint.Denote} {v : p.Denote}
    (hw : st.write (r.append (.at i .nil)) (.prim v) = some st') (q : PrimTy.uint.Denote) :
    st'.obs.word (.ref (r.append (.at q .nil))) =
      if i = q then v else st.obs.word (.ref (r.append (.at q .nil))) := by
  rw [Storage.obs_write hw, CloseS.copyTo_word_ite, CloseS.strip?_ref_append]
  by_cases h : i = q
  · simp only [Path.strip?, if_pos h, Option.isSome_some, if_true, CloseS.obs_word_prim_nil]
  · simp only [Path.strip?, if_neg h, Option.isSome_none, Bool.false_eq_true, if_false]

end Solidity.Taclets.Remaining.LoopsSpecPrefix
