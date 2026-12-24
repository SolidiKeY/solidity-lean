import Solidity.Examples.Benchmark.SolkeyData.ArrayReplaceFromEnd
import Solidity.Examples.TotalSpecs.Support

/-! Total specification of `ArrayReplaceFromEnd.remove(index)`, which overwrites `arr[index]`
by the last element and pops: with `index < arr.length` the call returns, one element shorter,
otherwise it reverts, on the empty array at every index.

The clauses are read by `holds`, in the theory. `total_contract` does not apply to this body,
since `Stmt.within` refuses `pop` (`remove_not_within`), so the clients below use `remove_total`
through the run of the call (`remove_call`). -/

namespace Solidity.Examples.TotalSpecs.ArrayReplaceFromEnd

variable {C : Contract}

/-! ## Reads after an indexed write and a pop -/

/-- The place `p[i]`. -/
abbrev slot {L : Ty → Type} [ObsLoc L] {E : Ty} (p : L (.ref (.array E)))
    (i : PrimTy.uint.Denote) : L E :=
  ObsLoc.app p (.at i .nil)

section
variable {L : Ty → Type} [ObsLoc L] (o : Obs L) {P : PrimTy} (p : L (.ref (.array (.prim P))))

/-- A read past a write at another index. -/
theorem word_write_other {i j : PrimTy.uint.Denote} (v : TVal (.prim P)) (h : i.1 ≠ j.1) :
    (o.copyTo (slot p i) v).word (slot p j) = o.word (slot p j) := by
  refine Obs.save_word_frame _ _ ?_
  rw [ObsLoc.strip?_app_app]
  simp [Path.strip?, show i ≠ j from fun e => h (congrArg _ e)]

/-- A write at an index keeps the length. -/
theorem len_write (i : PrimTy.uint.Denote) (v : TVal (.prim P)) :
    (o.copyTo (slot p i) v).len p = o.len p := by
  refine Obs.lenOnSaveFrame o v ?_
  have := ObsLoc.strip?_app_app p (.at i .nil : Path _ (.prim P))
    (.nil : Path _ (.ref (.array (.prim P))))
  rw [ObsLoc.app_nil] at this
  rw [this]; rfl

/-- A read below the new length after a pop. -/
theorem word_pop_below {i : PrimTy.uint.Denote} (hi : i.1 < (o.len p : Int) - 1)
    (hn : o.len p < 2 ^ 256) :
    (o.pop false p).word (slot p i) = o.word (slot p i) := by
  have h0 := PrimTy.uint_nonneg i
  have hu := uintOfNat_val (show o.len p - 1 < 2 ^ 256 by omega)
  rw [Obs.pop_prim o p (by omega), Obs.pop, Obs.save_word_below, TVal.popA]
  have key : (o.delAt (slot p (uintOfNat (o.len p - 1)))).word (slot p i) = o.word (slot p i) := by
    refine Obs.save_word_frame _ _ ?_
    rw [ObsLoc.strip?_app_app]
    have : uintOfNat (o.len p - 1) ≠ i := fun e => by
      have := congrArg (·.1) e; simp only [hu] at this; omega
    simp [Path.strip?, this]
  split <;> exact key

/-- A pop lowers the length by one, and keeps an empty array's. -/
theorem len_pop : (o.pop false p).len p = o.len p - 1 := by
  have e := congrArg (fun a : TVal _ => a.len .nil)
    (Obs.find_save_same o p (TVal.popA false (o.find p)))
  simp only [Obs.find_len, ObsLoc.app_nil] at e
  rw [Obs.pop, e, TVal.popA]
  simp only [Obs.find_len, ObsLoc.app_nil]
  split
  · simp only [Obs.find_len, ObsLoc.app_nil]; omega
  · rfl
end

/-- A nonempty array pops. -/
theorem pop_some {E : Ty} {st : Storage C} {r : SRef C (.ref (.array E))}
    {w : SVal (.ref (.array E))}
    (h : st.find r = some w) (h0 : (SVal.view w : ArrView E).n ≠ 0) :
    ∃ st', st.pop false r = some st' := by
  unfold Storage.pop
  rw [h]
  simp only [Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i hr
    have := congrArg List.length hr
    rw [List.length_reverse, SVec.length_toList] at this
    exact absurd this h0
  · exact Storage.save_of_find h _

/-- An index below the length has a value. -/
theorem find_slot {E : Ty} {st : Storage C} {r : SRef C (.ref (.array E))}
    {w : SVal (.ref (.array E))}
    (h : st.find r = some w) {i : PrimTy.uint.Denote}
    (hi : i.1.toNat < (SVal.view w : ArrView E).n) :
    ∃ x, st.find (r.append (.at i .nil)) = some x := by
  rw [Storage.find_append, h]
  cases w with
  | array e sh hn =>
    have hl : i.1.toNat < (e.toList ++ sh.toList).length := by
      rw [List.length_append, SVec.length_toList]; exact Nat.lt_add_right _ hi
    refine ⟨(e.toList ++ sh.toList)[i.1.toNat], ?_⟩
    simp [SVal.find_eq_findM, SVal.findM, List.getElem?_eq_getElem hl]

/-- An index below the length passes the bounds check. -/
theorem checkIndex_lt {E : Ty} {st : Storage C} {r : SRef C (.ref (.array E))}
    {w : SVal (.ref (.array E))}
    (h : st.find r = some w) {i : PrimTy.uint.Denote}
    (hi : i.1.toNat < (SVal.view w : ArrView E).n) :
    st.checkIndex r (.arr .dyn) i = some () := by
  unfold Storage.checkIndex; rw [h]; exact if_pos hi

/-- `r[i] = r[j]; r.pop();` with both indices in range, and what it leaves. -/
theorem removeAt_run {P : PrimTy} {st : Storage C} {r : SRef C (.ref (.array (.prim P)))} {w}
    (h : st.find r = some w) {i j : PrimTy.uint.Denote}
    (hi : i.1.toNat < (SVal.view w : ArrView (.prim P)).n)
    (hj : j.1.toNat < (SVal.view w : ArrView (.prim P)).n) :
    ∃ v st₁ st₂, st.find (r.append (.at j .nil)) = some v ∧
      st.write (r.append (.at i .nil)) (.prim v.view) = some st₁ ∧ st₁.pop false r = some st₂ ∧
      st₂.obs = (st.obs.copyTo (slot (.ref r) i) (SVal.prim (st.obs.word (slot (.ref r) j))).obs).pop
        false (.ref r) := by
  obtain ⟨v, hv⟩ := find_slot h hj
  obtain ⟨x, hx⟩ := find_slot h hi
  obtain ⟨st₁, h₁⟩ := Storage.save_of_find hx (.prim v.view)
  rw [← Storage.write_word] at h₁
  have hl := len_write st.obs (.ref r) i (SVal.prim v.view).obs
  have ho : st₁.obs = st.obs.copyTo (slot (.ref r) i) _ := Storage.obs_write h₁
  rw [← ho, Storage.obs_len_ref_some h] at hl
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, st₁.find r = some w₁ := by
    cases e : st₁.find r with
    | some w₁ => exact ⟨w₁, rfl⟩
    | none =>
      have := congrArg (fun a : TVal _ => a.len .nil) (Storage.obs_find st₁ r)
      simp only [Obs.find_len, ObsLoc.app_nil, e] at this
      rw [hl] at this; change _ = 0 at this; omega
  rw [Storage.obs_len_ref_some hw₁] at hl
  obtain ⟨st₂, h₂⟩ := pop_some hw₁ (by omega)
  refine ⟨v, st₁, st₂, hv, h₁, h₂, ?_⟩
  rw [Storage.obs_pop h₂, ho, show st.obs.word (slot (.ref r) j) = v.view from
    Storage.obs_word_ref_some hv]

/-- An index not below the length fails the bounds check. -/
theorem checkIndex_ge {E : Ty} {st : Storage C} {r : SRef C (.ref (.array E))}
    {w : SVal (.ref (.array E))}
    (h : st.find r = some w) {i : PrimTy.uint.Denote}
    (hi : ¬ i.1.toNat < (SVal.view w : ArrView E).n) :
    st.checkIndex r (.arr .dyn) i = none := by
  unfold Storage.checkIndex; rw [h]; exact if_neg hi

/-! ## The specification -/

open Solidity.Examples.TotalSpecs.Support
open Solidity.Examples.Benchmark.SolkeyData.ArrayReplaceFromEnd
open scoped Scoped
local instance : InContract := ⟨ArrayReplaceFromEnd⟩

def removeCall : Fml ArrayReplaceFromEnd [] := dl!{ [ remove(k); ] true }

/-- `requires index < arr.length`. -/
def req : Fml ArrayReplaceFromEnd [.val .uint] := cdlIn![uint se1]{ se1 < arr.length }

/-- `ensures arr.length == \old(arr.length) - 1`, `index < arr.length -> arr[index] ==
\old(arr[arr.length - 1])` and every other remaining element unchanged. -/
def ens : Fml ArrayReplaceFromEnd [.oldNet, .old, .val .uint] := cdlIn![uint se1, old, oldNet]{
    find(storage, arr.length) = find(old, arr.length) - 1 ∧
      (se1 < find(storage, arr.length) →
        find(storage, arr[se1]) = find(old, arr[find(old, arr.length) - 1])) ∧
      (∀ uint i; (i < find(storage, arr.length) ∧ i != se1 →
        find(storage, arr[i]) = find(old, arr[i]))) }

/-- The array `arr`. -/
abbrev arrR : SRef ArrayReplaceFromEnd (.ref (.array (.prim .uint))) := SRef.ofRoot "arr" rfl

/-- The length of `arr` in a storage. -/
abbrev lenN (st : Storage ArrayReplaceFromEnd) := st.obs.len (.ref arrR)

/-- A length fits a word. -/
theorem lenN_lt (st) : lenN st < 2 ^ 256 := by
  rw [lenN, Storage.obs_len_ref_some (st := st) (r := arrR) rfl]; exact ArrView.hn _

theorem lenW_eq {n : Nat} (h : n < 2 ^ 256) : lenW n = some (uintOfNat n) := by
  rw [lenW, dif_pos h, uintOfNat_eq_lenU h]

/-- A comparison with a length, as `holds` reads it. -/
theorem holds_lt (a : PrimTy.uint.Denote) {n : Nat} (h : n < 2 ^ 256) (hh) :
    ((some a).bind fun x => binopT (p := .uint) .lt hh x (lenW n)) = some true ↔ a.1 < n := by
  rw [lenW_eq h]
  show some (decide (a.1 < (uintOfNat n).1)) = some true ↔ _
  rw [uintOfNat_val h]; simp

/-- `req` on states. -/
theorem holds_req (σ : State ArrayReplaceFromEnd [.val .uint]) :
    holds σ req ↔ σ.env.1.1 < lenN σ.storage :=
  holds_lt σ.env.1 (lenN_lt _) rfl

/-- `length - 1` halts on the empty array only. -/
theorem sub_one {n : Nat} (h : n < 2 ^ 256) (hh) :
    ((lenW n).bind fun x => binopT (p := .uint) .sub hh x (some ⟨1, rfl⟩)) =
     if n = 0 then none else some (uintOfNat (n - 1)) := by
  rw [lenW_eq h]
  show PrimTy.uint.ofInt? ((uintOfNat n).1 - 1) = _
  rw [uintOfNat_val h, CloseS.ofInt?_uint]
  split <;> split <;> first
    | rfl
    | (exfalso; simp only [Semantics.uintBound] at *; omega)
    | (refine congrArg some (Subtype.ext ?_)
       rw [uintOfNat_val (by omega), CloseS.uintOf_val (by constructor <;> omega)]; omega)

theorem getD_sub {n : Nat} (h : n < 2 ^ 256) (h0 : n ≠ 0) (hh) (d) :
    ((lenW n).bind fun x => binopT (p := .uint) .sub hh x (some ⟨1, rfl⟩)).getD d =
      uintOfNat (n - 1) := by
  rw [sub_one h, if_neg h0]; rfl

/-- `ens` on states, where the old array is not empty. -/
theorem holds_ens (σ : State ArrayReplaceFromEnd [.oldNet, .old, .val .uint])
    (h0 : lenN σ.env.2.1 ≠ 0) : holds σ ens ↔
    lenN σ.storage = lenN σ.env.2.1 - 1 ∧
    (σ.env.2.2.1.1 < lenN σ.storage → σ.storage.obs.word (slot (.ref arrR) σ.env.2.2.1) =
      Obs.word (Storage.obs σ.env.2.1) (slot (.ref arrR) (uintOfNat (lenN σ.env.2.1 - 1)))) ∧
    ∀ i : PrimTy.uint.Denote, i.1 < lenN σ.storage → i.1 ≠ σ.env.2.2.1.1 →
      σ.storage.obs.word (slot (.ref arrR) i) =
        Obs.word (Storage.obs σ.env.2.1) (slot (.ref arrR) i) := by
  have hn := lenN_lt σ.storage
  have ho := lenN_lt σ.env.2.1
  refine and_congr ?_ (and_congr (imp_congr (holds_lt _ hn rfl) ?_)
    (forall_congr' fun i => Iff.trans and_imp (imp_congr (holds_lt _ hn rfl) (imp_congr ?_ ?_))))
  · show lenW (lenN σ.storage) =
      ((lenW (lenN σ.env.2.1)).bind fun x => binopT (p := .uint) .sub _ x (some ⟨1, rfl⟩)) ↔ _
    rw [sub_one ho, if_neg h0, lenW_eq hn, Option.some.injEq, Subtype.ext_iff, uintOfNat_val hn,
      uintOfNat_val (by omega)]
    omega
  · rw [holds_eq, CloseS.denote_find, CloseS.denote_find, CloseS.denote_at, CloseS.denote_at,
      Path.index_dyn, Path.index_dyn]
    refine Iff.trans (Option.some.injEq _ _).to_iff ?_
    rw [← getD_sub ho h0 rfl (PrimTy.dflt .uint)]
    exact Iff.rfl
  · refine not_congr (Iff.trans (Option.some.injEq _ _).to_iff Subtype.ext_iff)
  · rw [holds_eq, CloseS.denote_find, CloseS.denote_find, CloseS.denote_at,
      Path.index_dyn]
    exact (Option.some.injEq _ _).to_iff

/-- The body returns where `index < arr.length`, and the storage it leaves. -/
theorem remove_run (σ : State ArrayReplaceFromEnd [.val .uint])
    (h : σ.env.1.1 < lenN σ.storage) :
    ∃ st₂, (∃ hx, Prog.run σ (call_part% 2 removeCall) = .ok ⟨σ.withStorage st₂, hx⟩) ∧
      st₂.obs = (σ.storage.obs.copyTo (slot (.ref arrR) σ.env.1)
        (SVal.prim (σ.storage.obs.word (slot (.ref arrR) (uintOfNat (lenN σ.storage - 1))))).obs).pop
          false (.ref arrR) := by
  have hf : σ.storage.find arrR = some (σ.storage.get arrR.hroot) := rfl
  have hn : lenN σ.storage = _ := Storage.obs_len_ref_some hf
  have h0 := PrimTy.uint_nonneg σ.env.1
  have hlt := lenN_lt σ.storage
  have hu := uintOfNat_val (show lenN σ.storage - 1 < 2 ^ 256 by omega)
  have hi : σ.env.1.1.toNat < lenN σ.storage := by omega
  have hj : (uintOfNat (lenN σ.storage - 1)).1.toNat < lenN σ.storage := by omega
  have hs := sub_one hlt rfl
  rw [if_neg (by omega), lenW_eq hlt] at hs
  obtain ⟨v, st₁, st₂, h₁, h₂, h₃, h₄⟩ := removeAt_run hf
    (j := uintOfNat (lenN σ.storage - 1)) (hn ▸ hi) (hn ▸ hj)
  refine ⟨st₂, ⟨List.prefix_refl _, ?_⟩, h₄⟩
  have hl : σ.storage.len arrR = some (uintOfNat (lenN σ.storage)) := by
    rw [uintOfNat_eq_lenU hlt]; simp only [hn]; rfl
  have c₁ := checkIndex_lt hf (hn ▸ hi)
  have c₂ := checkIndex_lt hf (i := uintOfNat (lenN σ.storage - 1)) (hn ▸ hj)
  replace hs : BinOp.sub.evalT (p := .uint) rfl (uintOfNat (lenN σ.storage))
    (Simple.evalT σ (.lit 1 rfl)) = some (uintOfNat (lenN σ.storage - 1)) := hs
  simp only [Prog.run, TRun.assign, TRun.pop, Src.valueT, Val.evalT, Loc.resolveT, SPath.resolveT,
    Prog.runR, TRun.seq, bind, Except.bind, pure, Except.pure, hl, TRes.ofOpt, BinOp.shortT,
    SRef.index, Path.index_dyn]
  erw [hs]; simp only []
  erw [c₂]; simp only []
  erw [h₁]; simp only []
  erw [c₁]; simp only []
  erw [h₂]; simp only []
  erw [h₃]; rfl

/-- An index not below the length reverts, so every call on the empty array does. -/
theorem remove_reverts : RevertSpec (call_part% 1 removeCall) (call_part% 2 removeCall) req := by
  intro σ hq
  rw [holds_req] at hq
  refine ⟨.revert, ?_, .inl rfl⟩
  change Prog.run σ _ = _
  have hf : σ.storage.find arrR = some (σ.storage.get arrR.hroot) := rfl
  have hn : lenN σ.storage = _ := Storage.obs_len_ref_some hf
  have h0 := PrimTy.uint_nonneg σ.env.1
  have c₁ := checkIndex_ge hf (i := σ.env.1) (hn ▸ (by omega))
  have he : (Loc.resolveT σ (.index (.arr .dyn) (.loc (.root "arr" rfl)) (.simple (.local .here))) :
      TRes (SRef ArrayReplaceFromEnd (.prim .uint))) = .error .revert := by
    simp only [Loc.resolveT, SPath.resolveT, Val.evalT, bind, Except.bind]
    erw [c₁]; rfl
  simp only [Prog.run, TRun.assign, Prog.runR, TRun.seq, bind, Except.bind]
  split
  · rename_i heq
    split at heq
    · cases heq
    · erw [he] at heq; cases heq
  · rename_i e heq
    split at heq
    · rename_i hv; cases heq; exact congrArg _ (Src.valueT_revertOnly σ _ _ hv)
    · erw [he] at heq; cases heq; rfl

/-- `requires index < arr.length` with `ens` as normal behavior, a revert otherwise. -/
theorem remove_total :
    TotalSpec (call_part% 1 removeCall) (call_part% 2 removeCall) req ens .tt := by
  refine ⟨fun σ hq => ?_, remove_reverts⟩
  rw [holds_req] at hq
  obtain ⟨st₂, ⟨hx, hr⟩, ho⟩ := remove_run σ hq
  change Modality.diamond.afterRunTR _ (Except.map _ (Prog.run σ _))
  rw [hr]
  refine ⟨?_, nofun⟩
  change holds ((σ.withStorage st₂).withOlds [] σ.net σ.storage) ens ∧ True
  have h0 := PrimTy.uint_nonneg σ.env.1
  refine ⟨(holds_ens _ (show lenN σ.storage ≠ 0 by omega)).2 ?_, trivial⟩
  change lenN st₂ = lenN σ.storage - 1 ∧
    (σ.env.1.1 < lenN st₂ → st₂.obs.word (slot (.ref arrR) σ.env.1) =
      σ.storage.obs.word (slot (.ref arrR) (uintOfNat (lenN σ.storage - 1)))) ∧
    ∀ i : PrimTy.uint.Denote, i.1 < lenN st₂ → i.1 ≠ σ.env.1.1 →
      st₂.obs.word (slot (.ref arrR) i) = σ.storage.obs.word (slot (.ref arrR) i)
  have hlt := lenN_lt σ.storage
  have hl : lenN st₂ = lenN σ.storage - 1 := by rw [lenN, ho, len_pop, len_write]
  have hw := len_write σ.storage.obs (.ref arrR) σ.env.1
    (SVal.prim (σ.storage.obs.word (slot (.ref arrR) (uintOfNat (lenN σ.storage - 1))))).obs
  have below : ∀ i : PrimTy.uint.Denote, i.1 < lenN st₂ → i.1 < (lenN σ.storage : Int) - 1 := by
    intro i h; omega
  refine ⟨hl, fun h => ?_, fun i h hne => ?_⟩
  · rw [ho, word_pop_below _ _ (by rw [hw]; exact below _ h) (by rw [hw]; exact hlt),
      Obs.copyTo_word_same]
    rfl
  · rw [ho, word_pop_below _ _ (by rw [hw]; exact below _ h) (by rw [hw]; exact hlt),
      word_write_other _ _ _ (Ne.symm hne)]

/-- `remove_total` for a call in any context, in either spelling of "returns nothing". -/
theorem remove_total_at {Γ : Ctx} (ret : CallRet Γ [] Γ) :
    TotalSpec ret (call_part% 2 removeCall) req ens .tt := by
  cases ret with
  | none => exact ⟨remove_total.normal, remove_reverts⟩
  | rets bs => cases bs; exact ⟨remove_total.normal, remove_reverts⟩

/-- On the empty array every index reverts. -/
theorem remove_empty_reverts (σ : State ArrayReplaceFromEnd [.val .uint])
    (h : lenN σ.storage = 0) :
    ∃ e, Prog.run ((call_part% 1 removeCall).enterT σ).st (call_part% 2 removeCall) = .error e ∧
      (e = .revert ∨ ∃ d, e = .revertWith d) :=
  remove_reverts σ fun hq => by
    have := (holds_req σ).1 hq; have h0 := PrimTy.uint_nonneg σ.env.1; omega

/-- Control: with `requires true` no specification is total, by the empty array. -/
theorem not_total_true (ens frame) :
    ¬ TotalSpec (call_part% 1 removeCall) (call_part% 2 removeCall) .tt ens frame :=
  TotalSpec.not_of_reverts
    ((State.init ArrayReplaceFromEnd).withEnv (Γ := []) (Δ := [.val .uint]) (⟨0, rfl⟩, ())) trivial
    (remove_empty_reverts _ rfl)

/-- Removing the last element: every remaining element is unchanged. -/
theorem remove_last : FunContract (call_part% 1 removeCall) (call_part% 2 removeCall)
    cdlIn![uint se1]{ arr.length >= 1 ∧ se1 = arr.length - 1 }
    cdlIn![uint se1, old, oldNet]{
      find(storage, arr.length) = find(old, arr.length) - 1 ∧
        (∀ uint i; (i < find(storage, arr.length) → find(storage, arr[i]) = find(old, arr[i]))) }
    .diamond := by
  intro σ ⟨h1, h2⟩
  have hl := lenN_lt σ.storage
  have h1' : 1 ≤ lenN σ.storage := by
    change (lenW (lenN σ.storage)).bind (fun x => some (decide (x.1 ≥ 1))) = some true at h1
    rw [lenW_eq hl] at h1
    have : (uintOfNat (lenN σ.storage)).1 ≥ 1 := by simpa using h1
    rw [uintOfNat_val hl] at this; omega
  replace h2 : some σ.env.1 =
    (lenW (lenN σ.storage)).bind fun x => binopT (p := .uint) .sub rfl x (some ⟨1, rfl⟩) := h2
  rw [sub_one hl, if_neg (by omega), Option.some.injEq, Subtype.ext_iff,
    uintOfNat_val (by omega)] at h2
  have hi : σ.env.1.1 < lenN σ.storage := by omega
  obtain ⟨st, ⟨hx, hr⟩, -⟩ := remove_run σ hi
  have hn := remove_total.normal σ ((holds_req σ).2 hi)
  change Modality.diamond.afterRunTR _ (Except.map _ (Prog.run σ _)) at hn ⊢
  rw [hr] at hn ⊢
  refine ⟨⟨hn.1.1.1, fun i hlt => hn.1.1.2.2 i ⟨hlt, fun h => ?_⟩⟩, nofun⟩
  have e₁ : lenN st = lenN σ.storage - 1 :=
    ((holds_ens _ (show lenN σ.storage ≠ 0 by omega)).1 hn.1.1).1
  replace hlt : i.1 < lenN st := (holds_lt i (lenN_lt st) rfl).1 hlt
  replace h : i = σ.env.1 := Option.some.inj h
  rw [h] at hlt; omega

/-! ## Clients -/

/-- A call that returns nothing and whose body returns after writing storage alone leaves the
caller's state with that storage. -/
theorem call_run {Γ ps Γf : Ctx} {ret : CallRet Γ [] Γ} {f : Name} {args : Args C Γ ps}
    {body : Prog C ([] ++ ps) Γf} {σ : State C Γ} {a : TEnv C σ.H ps} (ha : args.evalT σ = .ok a)
    {st : Storage C} {e : TEnv C σ.H Γf} {hx : σ.H <+: σ.H}
    (hr : Prog.run (σ.withEnv a) body = .ok ⟨(σ.withEnv e).withStorage st, hx⟩) :
    Stmt.runSt σ (.call f args ret body) = .ok (σ.withStorage st) := by
  have he : ret.enterT (σ.withEnv a) = ⟨σ.withEnv a, List.prefix_refl _⟩ := by
    cases ret with
    | none => rfl
    | rets bs => cases bs; rfl
  show (TRun.call args ret body.ext body.runR σ).map (·.st) = _
  rw [TRun.call_eq, ha]
  show (TRun.callFrom ret body.ext body.runR σ (ret.enterT (σ.withEnv a))).map (·.st) = _
  rw [he, TRun.callFrom_eq, show body.runR _ = Prog.run (σ.withEnv a) body from rfl, hr]
  refine congrArg Except.ok ?_
  have hl (x : TEnv C σ.H Γ) (y) : ret.leaveT x y = x := by
    cases ret with
    | none => rfl
    | rets bs => cases bs; rfl
  show (σ.withStorage st).withEnv (ret.leaveT (TEnv.wk _ Γ σ.env) _) = _
  rw [hl, TEnv.wk_self]; rfl

/-- `remove_total` at a call from any context: it returns with `ens`. -/
theorem remove_call {Γ : Ctx} {ret : CallRet Γ [] Γ} {f : Name}
    {args : Args ArrayReplaceFromEnd Γ [.val .uint]}
    {σ : State ArrayReplaceFromEnd Γ} {i : PrimTy.uint.Denote} (ha : args.evalT σ = .ok (i, ()))
    (hi : i.1 < lenN σ.storage) :
    ∃ st, Stmt.runSt σ (.call (rs := []) f args ret (call_part% 2 removeCall)) =
        .ok (σ.withStorage st) ∧
      holds (((σ.withEnv (Γ := Γ) (Δ := [.val .uint]) (i, ())).withStorage st).withOlds []
        σ.net σ.storage) ens := by
  have hq : holds (σ.withEnv (Γ := Γ) (Δ := [.val .uint]) (i, ())) req := (holds_req _).2 hi
  obtain ⟨st, ⟨hx, hr⟩, -⟩ := remove_run _ ((holds_req _).1 hq)
  have hn := remove_total.normal _ hq
  change Modality.diamond.afterRunTR _ (Except.map _
    (Prog.run (σ.withEnv (Γ := Γ) (Δ := [.val .uint]) (i, ())) _)) at hn
  rw [hr] at hn
  exact ⟨st, call_run ha hr, hn.1.1⟩

/-- Two removals at index 0 from at least two elements return, two elements shorter. -/
theorem remove_twice : ⊨ᶠ dl!{
    n == arr.length && n >= 2 → ⟨ remove(0); remove(0); ⟩ arr.length == n - 2 } := by
  intro σ n ⟨h1, h2⟩
  change some n = lenW (lenN σ.storage) at h1
  have hl := lenN_lt σ.storage
  rw [lenW_eq hl, Option.some.injEq, Subtype.ext_iff, uintOfNat_val hl] at h1
  replace h2 : 2 ≤ n.1 := by
    simpa using (show some (decide (n.1 ≥ 2)) = some true from h2)
  obtain ⟨st₁, r₁, e₁⟩ := remove_call (σ := σ.push (t := .val .uint) n)
    (ret := .none) (f := "remove") (i := ⟨0, rfl⟩)
    (args := .snoc .nil .uint (Var.fresh "se" 1) (.simple (.lit 0 rfl))) rfl
    (by show (0 : Int) < (lenN σ.storage : Nat); omega)
  replace e₁ : lenN st₁ = lenN σ.storage - 1 :=
    ((holds_ens _ (show lenN σ.storage ≠ 0 by omega)).1 e₁).1
  obtain ⟨st₂, r₂, e₂⟩ := remove_call (σ := (σ.push (t := .val .uint) n).withStorage st₁)
    (ret := .none) (f := "remove") (i := ⟨0, rfl⟩)
    (args := .snoc .nil .uint (Var.fresh "se" 1) (.simple (.lit 0 rfl))) rfl
    (by show (0 : Int) < (lenN st₁ : Nat); omega)
  replace e₂ : lenN st₂ = lenN st₁ - 1 :=
    ((holds_ens _ (show lenN st₁ ≠ 0 by omega)).1 e₂).1
  rw [holds_modal_iff, Prog.runSt_cons]
  erw [r₁]
  show Modality.diamond.afterRunTR _ (Except.bind (Prog.runSt _ _) _)
  rw [Prog.runSt_cons]
  erw [r₂]
  refine ⟨?_, nofun⟩
  show lenW (lenN st₂) = BinOp.sub.evalT (p := .uint) rfl n ⟨2, rfl⟩
  have h₂ := lenN_lt st₂
  rw [lenW_eq h₂]
  show _ = PrimTy.uint.ofInt? (n.1 - 2)
  rw [CloseS.ofInt?_uint, if_pos (by simp only [Semantics.uintBound]; omega)]
  refine congrArg some (Subtype.ext ?_)
  rw [uintOfNat_val h₂,
    CloseS.uintOf_val (by simp only [Semantics.uintBound]; constructor <;> omega)]
  omega

/-- `total_contract` asks `Prog.within`, which refuses the `pop` of this body. -/
theorem remove_not_within (μ : Mutability) : Prog.within μ (call_part% 2 removeCall) = false := by
  simp [Prog.within, Stmt.within]

/-- `spec!{ remove }`, the port's `removeTarget`, from `remove_total`. -/
theorem remove_valid : ⊨ᶠ removeTarget := by
  intro σ i _
  refine (Upd.afterT_lands_iff (Upd.lands_decl (Upd.lands_nil _) _ (v := σ.storage) rfl) _ _).2 ?_
  by_cases hi : i.1 < lenN σ.storage
  · obtain ⟨st, r, e⟩ := remove_call
      (σ := (σ.push (t := .val .uint) i).push (t := .old) σ.storage) (ret := .rets .nil)
      (f := "remove") (args := .snoc .nil .uint (Var.fresh "se" 1) (.simple (.local (.there .here))))
      (i := i) rfl hi
    rw [holds_modal_iff, Prog.runSt_cons]
    erw [r]
    refine ⟨⟨e.1, e.2.1, fun j ⟨⟨_, hj⟩, hne⟩ => ?_⟩, nofun⟩
    exact e.2.2 j ⟨hj, hne⟩
  · obtain ⟨err, r, hr⟩ := (remove_total_at (.rets .nil)).revert.call_reverts "remove"
      (args := .snoc .nil .uint (Var.fresh "se" 1) (.simple (.local (.there .here))))
      (σ := (σ.push (t := .val .uint) i).push (t := .old) σ.storage) (a := (i, ())) rfl
      (fun hq => hi ((holds_req _).1 hq))
    replace r := congrArg (Except.map (·.st)) r
    change Stmt.runSt _ _ = .error err at r
    rw [holds_modal_iff, Prog.runSt_cons]
    erw [r]
    exact Modality.afterRunTR_box_of_revert hr

/-- info: 'Solidity.Examples.TotalSpecs.ArrayReplaceFromEnd.remove_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms remove_total
/-- info: 'Solidity.Examples.TotalSpecs.ArrayReplaceFromEnd.not_total_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_total_true
/-- info: 'Solidity.Examples.TotalSpecs.ArrayReplaceFromEnd.remove_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms remove_last
/-- info: 'Solidity.Examples.TotalSpecs.ArrayReplaceFromEnd.remove_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms remove_twice
/-- info: 'Solidity.Examples.TotalSpecs.ArrayReplaceFromEnd.remove_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms remove_valid

end Solidity.Examples.TotalSpecs.ArrayReplaceFromEnd
