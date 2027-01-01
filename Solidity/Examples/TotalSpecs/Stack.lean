import Solidity.Examples.Benchmark.DataStructures.Stack
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the storage stack

`push`, `pop` and `top` of the ported benchmark `Stack` (`uint256[] arr`) as `TotalSpec`s.
`push` requires nothing: in the model a push onto `2^256 - 1` elements is out of gas (`push_run`),
which the diamond sets aside and `RevertSpec` does not count (solc panics from `2^64` elements,
`docs/solc-alignment.md`).  `pop` and `top` require exactly `arr.length > 0`.

`total_contract` applies to `top()` only: `Stmt.within` admits no `push` or `pop`.
`storage_contract` is that rule for a call without result whose run changes only the storage.
The closers have no distinctness law at a symbolic index, and leave the bounds check of `top`'s
read under the diamond, so those are proved here from the runs and the storage laws.
-/

namespace Solidity.Examples.TotalSpecs.Stack

open Solidity.Examples.Benchmark.DataStructures.Stack
open scoped Scoped

/-! ## The element frame, at any array of any contract -/

section Frame

variable {L : Ty → Type} [ObsLoc L] (o : Obs L) {E : Ty} (p : L (.ref (.array E)))

/-- The length read back after a save of the whole array. -/
theorem save_len (x : TVal (.ref (.array E))) : (o.save p x).len p = x.len .nil := by
  have h := (Obs.find_len (o.save p x) p .nil).symm
  rwa [ObsLoc.app_nil, Obs.find_save_same] at h

/-- A push makes the array one longer. -/
theorem push_len (x : TVal E) : (o.push p x).len p = o.len p + 1 := by
  rw [Obs.push, save_len]
  show (o.find p).len .nil + 1 = _
  rw [Obs.find_len, ObsLoc.app_nil]

/-- The pushed value is at the old length. -/
theorem push_top (x : TVal E) {P : PrimTy} (r : Path E (.prim P)) :
    (o.push p x).word (ObsLoc.app p (.at (uintOfNat (o.len p)) r)) = x.word r := by
  rw [Obs.push, Obs.save_word_below]
  show (Obs.save _ _ _).word _ = _
  rw [Obs.find_len, ObsLoc.app_nil]
  simpa only [ObsLoc.app_path, Path.append_at, Path.append_nil] using
    Obs.save_word_below (L := Path (.ref (.array E))) (o.find p) (.at (uintOfNat _) .nil) r x

/-- A write of slot `n` keeps the slots below `n`. -/
theorem slot_frame {n : Nat} (hn : n < 2 ^ 256) (a : TVal (.ref (.array E))) (x : TVal E)
    {j : PrimTy.uint.Denote} (hj : j.1.toNat < n) {P : PrimTy} (r : Path E (.prim P)) :
    (a.save (.at (uintOfNat n) .nil) x).word (.at j r) = a.word (.at j r) := by
  refine Obs.save_word_frame (L := Path (.ref (.array E))) _ _ ?_
  simp only [ObsLoc.strip?_path, Path.strip?]
  exact if_neg fun e => by
    rw [← e, uintOfNat_val hn] at hj
    exact Nat.lt_irrefl _ (by simpa only [Int.toNat_natCast] using hj)

/-- **The frame of a push**: every old index reads as before. -/
theorem push_below (hn : o.len p < 2 ^ 256) (x : TVal E) {j : PrimTy.uint.Denote}
    (hj : j.1.toNat < o.len p) {P : PrimTy} (r : Path E (.prim P)) :
    (o.push p x).word (ObsLoc.app p (.at j r)) = o.word (ObsLoc.app p (.at j r)) := by
  rw [Obs.push, Obs.save_word_below, ← Obs.find_word]
  show (Obs.save _ _ _).word _ = _
  rw [Obs.find_len, ObsLoc.app_nil]
  exact slot_frame hn _ x hj r

/-- A pop makes the array one shorter. -/
theorem pop_len (keep : Bool) : (o.pop keep p).len p = o.len p - 1 := by
  rw [Obs.pop, save_len]
  have e : (o.find p).len .nil = o.len p := by rw [Obs.find_len, ObsLoc.app_nil]
  unfold TVal.popA
  rw [e]; split
  · rw [e]; omega
  · split <;> rfl

/-- **The frame of a pop**: every index below the new length reads as before. -/
theorem pop_below (keep : Bool) (hn : o.len p < 2 ^ 256) {j : PrimTy.uint.Denote}
    (hj : j.1.toNat < o.len p - 1) {P : PrimTy} (r : Path E (.prim P)) :
    (o.pop keep p).word (ObsLoc.app p (.at j r)) = o.word (ObsLoc.app p (.at j r)) := by
  rw [Obs.pop, Obs.save_word_below, ← Obs.find_word]
  unfold TVal.popA
  rw [Obs.find_len, ObsLoc.app_nil]; split
  · rfl
  · split <;> first | rfl |
      exact slot_frame (Nat.lt_of_le_of_lt (Nat.sub_le ..) hn) _ _ hj r

end Frame

/-! ## The calls, their formulas and their runs -/

local instance : InContract := ⟨Stack⟩

def pushCall : Fml Stack [] := dl!{ [ push(v); ] true }
def popCall : Fml Stack [] := dl!{ [ pop(); ] true }
def topCall : Fml Stack [] := dl!{ [ uint256 t = top(); ] true }

/-- `requires arr.length > 0`. -/
abbrev nonempty : Fml Stack [] := cdlIn![]{ arr.length > 0 }

/-- `push(se1)`: the length grows by one, `se1` is on top, the lower elements stay. -/
abbrev pushEns : Fml Stack [.oldNet, .old, .val .uint] := cdlIn![uint se1, old, oldNet]{
  find(storage, arr.length) = find(old, arr.length) + 1 ∧
    find(storage, arr[find(old, arr.length)]) = se1 ∧
    (∀ uint k; (k < find(old, arr.length) → find(storage, arr[k]) = find(old, arr[k]))) }

/-- `pop()`: the length shrinks by one, every element left (the new top among them) stays. -/
abbrev popEns : Fml Stack [.oldNet, .old] := cdlIn![old, oldNet]{
  find(storage, arr.length) = find(old, arr.length) - 1 ∧
    (∀ uint k; (k < find(storage, arr.length) → find(storage, arr[k]) = find(old, arr[k]))) }

/-- `top()`: the result is the last element. -/
abbrev topEns : Fml Stack [.val .uint, .oldNet, .old] :=
  cdlIn![old, oldNet, uint r]{ r = find(storage, arr[arr.length - 1]) }

/-- `top()`: length and elements stay. -/
abbrev topFrame : Fml Stack [.val .uint, .oldNet, .old] := cdlIn![old, oldNet, uint r]{
  find(storage, arr.length) = find(old, arr.length) ∧
    (∀ uint k; find(storage, arr[k]) = find(old, arr[k])) }

/-- The array `arr`, as a reference and as a location. -/
abbrev arrR : SRef Stack (.ref (.array (.prim .uint))) := SRef.ofRoot "arr" rfl
abbrev arrL : SLoc Stack (.ref (.array (.prim .uint))) := .ref arrR

/-- `arr.length` always has a value. -/
theorem lenW_arr (st : Storage Stack) :
    lenW (st.obs.len arrL) = some (uintOfNat (st.obs.len arrL)) := by
  simp only [lenW, uintOfNat, dif_pos (Decide.obs_len_lt st arrR)]

/-- `arr.length + 1` as a formula reads it, `none` out of range. -/
abbrev succW (st : Storage Stack) := (lenW (st.obs.len arrL)).bind fun x =>
  binopT (p := .uint) .add rfl x (some (PrimTy.ofLit .uint 1 rfl))

/-- `arr.length - 1` as a formula reads it, `none` out of range. -/
abbrev predW (st : Storage Stack) := (lenW (st.obs.len arrL)).bind fun x =>
  binopT (p := .uint) .sub rfl x (some (PrimTy.ofLit .uint 1 rfl))

/-- The new length is the old one plus one. -/
theorem lenW_succ {st so : Storage Stack} :
    lenW (st.obs.len arrL) = succW so ↔ st.obs.len arrL = so.obs.len arrL + 1 := by
  have ha := Decide.obs_len_lt st arrR
  rw [lenW_arr, succW, lenW_arr, Option.bind_some, binopT_some]
  show some _ = PrimTy.uint.ofInt? ((uintOfNat _).1 + 1) ↔ _
  rw [uintOfNat_val (Decide.obs_len_lt so arrR), PrimTy.ofInt?]
  split
  · refine ⟨fun h => ?_, fun h => congrArg some (Subtype.ext (by rw [uintOfNat_val ha, h]; rfl))⟩
    have h := congrArg Subtype.val (Option.some.inj h)
    rw [uintOfNat_val ha] at h; exact Int.ofNat.inj h
  · rename_i hn
    exact ⟨fun h => (nomatch h), fun h => absurd (lenU_inRange (h ▸ ha)) hn⟩

/-- `n - 1` does not underflow where `0 < n`. -/
theorem arith_sub {n : Nat} (h : n < 2 ^ 256) (h0 : 0 < n) : BinOp.evalT .sub (p := .uint) rfl
    (uintOfNat n) (PrimTy.ofLit .uint 1 rfl) = some (uintOfNat (n - 1)) := by
  refine (binopT_some .sub rfl _ _).symm.trans (PushSuffix.sub_one _ _ ?_)
  rw [uintOfNat_val h, uintOfNat_val (Nat.lt_of_le_of_lt (Nat.sub_le ..) h)]; omega

/-- `arr.length - 1` of a nonempty array. -/
theorem predW_eq {st : Storage Stack} (h : 0 < st.obs.len arrL) :
    predW st = some (uintOfNat (st.obs.len arrL - 1)) := by
  rw [predW, lenW_arr, Option.bind_some, binopT_some, arith_sub (Decide.obs_len_lt st arrR) h]

/-- `arr[k]`, read in the storage. -/
abbrev elemAt (st : Storage Stack) (k : PrimTy.uint.Denote) : PrimTy.uint.Denote :=
  st.obs.word (ObsLoc.app arrL (Path.index (.arr .dyn) k))

/-- `nonempty`, read in the storage. -/
theorem holds_nonempty (σ : State Stack []) : holds σ nonempty ↔ 0 < σ.storage.obs.len arrL := by
  show (lenW (σ.storage.obs.len arrL)).bind (fun x => binopT (p := .uint) .gt rfl x
    (some (PrimTy.ofLit .uint 0 rfl))) = some true ↔ _
  rw [lenW_arr, Option.bind_some, binopT_some]
  show some (decide ((uintOfNat (σ.storage.obs.len arrL)).1 > 0)) = some true ↔ _
  rw [uintOfNat_val (Decide.obs_len_lt σ.storage arrR), Option.some.injEq, decide_eq_true_eq]
  exact Int.natCast_pos

/-- `k < arr.length`, read in the storage. -/
theorem lt_arr {st : Storage Stack} {k : PrimTy.uint.Denote} :
    binopT (p := .uint) .lt rfl k (lenW (st.obs.len arrL)) = some true ↔
    k.1.toNat < st.obs.len arrL := by
  rw [lenW_arr, binopT_some]
  show some (decide (k.1 < (uintOfNat (st.obs.len arrL)).1)) = some true ↔ _
  rw [uintOfNat_val (Decide.obs_len_lt st arrR), Option.some.injEq, decide_eq_true_eq]
  exact (Int.toNat_lt (PrimTy.uint_nonneg k)).symm

/-- What `pushEns` says of the storages before and after. -/
def PushFact (st so : Storage Stack) (v : PrimTy.uint.Denote) : Prop :=
  lenW (st.obs.len arrL) = succW so ∧
  some (elemAt st ((lenW (so.obs.len arrL)).getD (PrimTy.dflt _))) = some v ∧
  ∀ k, binopT (p := .uint) .lt rfl k (lenW (so.obs.len arrL)) = some true →
    some (elemAt st k) = some (elemAt so k)

/-- What `popEns` says of the storages before and after. -/
def PopFact (st so : Storage Stack) : Prop :=
  lenW (st.obs.len arrL) = predW so ∧
  ∀ k, binopT (p := .uint) .lt rfl k (lenW (st.obs.len arrL)) = some true →
    some (elemAt st k) = some (elemAt so k)

/-- A push onto a full array is out of gas; any other returns, only the storage changed. -/
theorem push_run (τ : State Stack [.val .uint]) :
    τ.storage.full arrR = true ∧ Prog.run τ (call_part% 2 pushCall) = .error .exhausted ∨
    ∃ st, τ.storage.push arrR (fun _ => some (SVal.prim τ.env.1)) = some st ∧
      Prog.run τ (call_part% 2 pushCall) = .ok ⟨τ.withStorage st, List.prefix_refl _⟩ := by
  have e : Prog.run τ (call_part% 2 pushCall) = TRun.seq (fun σ : State Stack [.val .uint] =>
      if σ.storage.full arrR then .error .exhausted else
        (TRes.ofOpt (σ.storage.push arrR fun _ => some (SVal.prim σ.env.1).strip)).bind
          fun st => .ok ⟨σ.withStorage st, List.prefix_refl _⟩) Prog.nil.runR τ := rfl
  rw [e]; dsimp only [TRun.seq]; rw [SVal.strip_prim]
  cases hf : τ.storage.full arrR with
  | true => exact .inl ⟨rfl, by rw [if_pos rfl]⟩
  | false =>
    cases hp : τ.storage.push arrR fun _ => some (SVal.prim τ.env.1) with
    | some st => exact .inr ⟨st, rfl, by rw [if_neg Bool.false_ne_true]; rfl⟩
    | none =>
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total τ.storage arrR rfl)
      have h := Decide.Storage.push_isSome τ.storage arrR
        (fun _ => some (SVal.prim τ.env.1)) fun _ => rfl
      rw [hp, Decide.has_obs, hw, Decide.len_obs _ _ hw] at h
      simp only [Storage.full, hw] at hf
      simp only [Option.isSome_none, Option.isSome_some, Bool.true_and] at h
      rw [← h] at hf; cases hf

/-- A pop of the empty array reverts; any other returns, only the storage changed. -/
theorem pop_run (τ : State Stack []) :
    τ.storage.obs.len arrL = 0 ∧ Prog.run τ (call_part% 2 popCall) = .error .revert ∨
    0 < τ.storage.obs.len arrL ∧ ∃ st, τ.storage.pop false arrR = some st ∧
      Prog.run τ (call_part% 2 popCall) = .ok ⟨τ.withStorage st, List.prefix_refl _⟩ := by
  have e : Prog.run τ (call_part% 2 popCall) = TRun.seq (fun σ : State Stack [] =>
      (TRes.ofOpt (σ.storage.pop false arrR)).bind
        fun st => .ok ⟨σ.withStorage st, List.prefix_refl _⟩) Prog.nil.runR τ := rfl
  have h := Decide.Storage.pop_isSome τ.storage false arrR
  rw [Decide.has_obs, Option.isSome_iff_ne_none.2 (Storage.find_ne_none_total τ.storage arrR rfl),
    Bool.true_and] at h
  rw [e]; dsimp only [TRun.seq]
  cases hp : τ.storage.pop false arrR <;> rw [hp] at h
  · exact .inl ⟨Nat.eq_zero_of_not_pos (of_decide_eq_false h.symm), rfl⟩
  · exact .inr ⟨of_decide_eq_true h.symm, _, rfl, rfl⟩

/-- On a nonempty array `top` returns the last element. -/
theorem top_ok (τ : State Stack [.val .uint]) (h : 0 < τ.storage.obs.len arrL) :
    Prog.run τ (call_part% 2 topCall) = .ok ⟨τ.setLocal .here (τ.storage.obs.word
      (ObsLoc.app arrL (.at (uintOfNat (τ.storage.obs.len arrL - 1)) .nil))), List.prefix_refl _⟩ := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total τ.storage arrR rfl)
  have hl := Decide.len_obs _ _ hw
  cases w with | array e sh hn =>
  rename_i n; change _ = n at hl; rw [hl] at h ⊢
  have hv : (uintOfNat (n - 1)).1.toNat = n - 1 := by
    rw [uintOfNat_val (Nat.lt_of_le_of_lt (Nat.sub_le ..) hn), Int.toNat_natCast]
  have hlt : n - 1 < e.toList.length := by rw [SVec.length_toList]; omega
  have hf : τ.storage.find (arrR.append (.at (uintOfNat (n - 1)) .nil)) =
      some (e.toList[n - 1]) := by
    rw [Storage.find_append, hw, Option.bind_some, SVal.find_at, hv,
      List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    cases e.toList[n - 1]; rfl
  have hc : τ.storage.checkIndex arrR (.arr .dyn) (uintOfNat (n - 1)) = some () := by
    simp only [Storage.checkIndex, hw, Option.bind_eq_bind, Option.bind_some]
    show (if (uintOfNat (n - 1)).1.toNat < n then some () else none) = _
    rw [hv, if_pos (by omega)]
  have hL : τ.storage.len arrR = some (uintOfNat n) := by
    rw [uintOfNat_eq_lenU hn]; simp only [Storage.len, hw]; rfl
  rw [SLoc.app_ref, Storage.obs_word_ref_some hf]
  show TRun.seq (TRun.assignLocal .here _) _ τ = _
  simp only [TRun.seq, TRun.assignLocal, Val.evalT, Loc.resolveT, SPath.resolveT, bind, Except.bind,
    pure, Except.pure, hL, TRes.ofOpt, BinOp.shortT, Simple.evalT, arith_sub hn h, hc, SRef.index,
    Path.index_dyn, hf]
  rfl

/-! ## The specifications -/

/-- `PushFact` where the storage is the old one pushed onto. -/
theorem pushFact_of {st so : Storage Stack} {v : PrimTy.uint.Denote}
    (hp : st.obs = so.obs.push arrL (SVal.prim v).obs) : PushFact st so v := by
  refine ⟨lenW_succ.2 ((congrArg (·.len arrL) hp).trans (push_len ..)), ?_, fun k hk => ?_⟩ <;>
    simp only [elemAt, hp, Path.index_dyn]
  · rw [lenW_arr]; exact congrArg some (push_top _ _ _ .nil)
  · rw [push_below _ _ (Decide.obs_len_lt so arrR) _ (lt_arr.1 hk)]

/-- `PopFact` where the storage is the old one popped. -/
theorem popFact_of {st so : Storage Stack} (h0 : 0 < so.obs.len arrL)
    (hp : st.obs = so.obs.pop false arrL) : PopFact st so := by
  have hl : st.obs.len arrL = _ := (congrArg (·.len arrL) hp).trans (pop_len ..)
  refine ⟨by rw [lenW_arr, predW_eq h0, hl], fun k hk => ?_⟩
  simp only [elemAt, hp, Path.index_dyn]
  rw [pop_below _ _ _ (Decide.obs_len_lt so arrR) (hl ▸ lt_arr.1 hk)]

/-- **`push(i)`**: `requires true`; `ensures` as `pushEns`. It never reverts in the model. -/
theorem push_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 pushCall) .tt pushEns .tt := by
  refine ⟨fun σ _ => ?_, fun σ h => absurd trivial h⟩
  show Modality.diamond.afterRunTR _ (Except.map _ (Prog.run σ _))
  rcases push_run σ with ⟨-, h⟩ | ⟨st, hs, h⟩ <;> rw [h]
  · exact ⟨rfl, fun h => nomatch h⟩
  · exact ⟨⟨pushFact_of (Storage.obs_push hs), trivial⟩, fun h => nomatch h⟩

/-- **`pop()`**: `requires arr.length > 0`, a revert otherwise; `ensures` as `popEns`. -/
theorem pop_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 popCall) nonempty popEns .tt := by
  refine ⟨fun σ hq => ?_, fun σ hq => ?_⟩ <;> rw [holds_nonempty] at hq <;>
    rcases pop_run σ with ⟨h0, h⟩ | ⟨h0, st, hs, h⟩
  · omega
  · show Modality.diamond.afterRunTR _ (Except.map _ (Prog.run σ _))
    rw [h]
    exact ⟨⟨popFact_of h0 (Storage.obs_pop hs), trivial⟩, fun h => nomatch h⟩
  · exact ⟨_, h, .inl rfl⟩
  · exact absurd h0 hq

/-- **`top()`**: `requires arr.length > 0`, a revert otherwise; `ensures` as `topEns`, and
neither length nor elements change. -/
theorem top_total {Γ : Ctx} (r : Var) (res : Option (Idx Γ (.val .uint))) :
    TotalSpec (CallRet.val .uint r res) (call_part% 2 topCall) nonempty topEns topFrame := by
  have hr : Fml.Valid (FunContract.obligation (CallRet.val .uint r res) (call_part% 2 topCall)
      (.not nonempty) .ff .box) := by sol_symex; sol_close
  refine ⟨fun σ hq => ?_, fun σ hq => ?_⟩
  rotate_left
  · have h := FunContract.ofValid' (args := Args.nil (Γ := Γ)) hr σ hq
    have h' := Prog.run_revertOnly (call_part% 2 topCall) rfl ((CallRet.val .uint r res).enterT σ).st
    revert h h'
    cases Prog.run ((CallRet.val .uint r res).enterT σ).st (call_part% 2 topCall) with
    | ok o => exact fun h _ => absurd h.1 fun hf => hf trivial
    | error e => exact fun _ h => ⟨e, rfl, .inl (h e rfl)⟩
  rw [holds_nonempty] at hq
  show Modality.diamond.afterRunTR _ (Except.map _ (Prog.run (CallRet.enterT _ σ).st _))
  rw [top_ok _ hq]
  refine ⟨⟨?_, rfl, fun _ => rfl⟩, fun h => nomatch h⟩
  show some _ = some (elemAt σ.storage ((predW σ.storage).getD (PrimTy.dflt .uint)))
  rw [predW_eq hq, elemAt, Path.index_dyn]; rfl

/-- Two total specifications of one body have the same `requires`. -/
theorem requires_unique {C : Contract} {Γ rs Γ' ps Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req req' : Fml C ps} {ens frame ens' frame'}
    (h : TotalSpec ret body req ens frame) (h' : TotalSpec ret body req' ens' frame')
    (σ : State C ps) : holds σ req ↔ holds σ req' :=
  ⟨fun hq => Classical.byContradiction fun hn => TotalSpec.not_of_reverts σ hq (h'.revert σ hn) h,
   fun hq => Classical.byContradiction fun hn => TotalSpec.not_of_reverts σ hq (h.revert σ hn) h'⟩

/-- No `requires` that fails somewhere (`arr.length + 1 < 2^256`, say) is `push`'s. -/
theorem push_requires {Γ : Ctx} {req : Fml Stack [.val .uint]} {ens frame}
    (h : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 pushCall) req ens frame)
    (σ : State Stack [.val .uint]) : holds σ req :=
  (requires_unique push_total h σ).1 trivial

/-- **Control**: with `requires true`, `pop`'s specification is refuted by the empty array. -/
theorem pop_not_total {Γ : Ctx} : ¬ TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 popCall)
    .tt popEns .tt := fun h =>
  absurd ((holds_nonempty _).1 ((requires_unique pop_total h (State.init Stack)).2 trivial)) (by decide)

/-! ## Use -/

/-- A call without result by a `FunContract` of its body, as `useTotalC` and `useTotalBoxC` use
it, for a body that changes only the storage (`hs`, in place of `Prog.within` and `writesRets`),
written with no `returns` or an empty one (`hr`). -/
theorem useStorageC {m : Modality} {Γ ps Γ₂ Γ₀ : Ctx} {H : Hyps Stack [] Γ} {f : Name}
    {args : Args Stack Γ ps} {ret : CallRet Γ [] Γ} {body : Prog Stack ps ps}
    {ω : Prog Stack Γ Γ₂} {κ : Frames Stack Γ₂ Γ₀} {φ : Fml Stack Γ₀} {req} {ens}
    (hr : ∀ σ, Stmt.runSt σ (.call f args ret body) = Stmt.runSt σ (.call f args .none body))
    (hc : FunContract (rs := []) (CallRet.none (Γ := Γ)) body req ens m)
    (hs : ∀ τ o, Prog.run τ body = .ok o → ∃ st, o = ⟨τ.withStorage st, List.prefix_refl _⟩)
    («pre» : Fml.Valid (H.wrap (Fml.callPre args req m)))
    («post» : Fml.Valid (H.wrap (Fml.callPost .nonpayable args (CallRet.none (Γ := Γ)) ens ω κ φ m))) :
    Fml.Valid (H.wrap (.modal m (.cons (.call f args ret body) ω) κ φ)) := by
  refine fun σ₀ => H.wrap_and (fun σ hpre hpost => ?_) σ₀ («pre» σ₀) («post» σ₀)
  obtain ⟨hpe, hpa⟩ := holds_callPre hpre
  rw [holds_modal_iff, Prog.runSt_cons, hr]
  show m.afterRunTR _ ((((TRun.call args (.none (Γ := Γ)) body.ext body.runR σ).map
    (·.st)).bind _).bind _)
  rw [TRun.call_eq]
  cases hA : args.evalT σ with
  | error e => exact ⟨(hpe e hA).1, fun hp => (hpe e hA).2 (by cases hp; rfl)⟩
  | ok a =>
    have hct := hc _ (hpa a hA)
    rw [show Prog.run _ body = body.runR _ from rfl] at hct
    show m.afterRunTR _ (((Except.map (·.st) (TRun.callFrom (.none (Γ := Γ)) body.ext
      body.runR σ ((CallRet.none (Γ := Γ)).enterT (σ.withEnv a)))).bind _).bind _)
    unfold TRun.callFrom
    cases hB : body.runR ((CallRet.none (Γ := Γ)).enterT (σ.withEnv a)).st with
    | error e =>
      rw [hB] at hct
      exact ⟨hct.1, fun hp => hct.2 (by cases hp; rfl)⟩
    | ok o =>
      rw [hB] at hct
      obtain ⟨st, rfl⟩ := hs _ o hB
      have hM := holds_callPost hpost a hA st σ.net σ.selfBalance (fun h => absurd rfl h)
        (fun h => absurd rfl h) (holds_wkD (Thin.atop (Olds ++ ps) Γ) ens _ ?_)
      · rw [holds_modal_iff] at hM
        dsimp only [bind, Except.bind, Except.map, pure, Except.pure]
        rw [TEnv.wk_self]
        have hT : State.drop (Ext.append Γ (Olds ++ ps))
            ((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st σ.net σ.selfBalance) =
            (((CallRet.none (Γ := Γ)).enterT (σ.withEnv a)).st.withStorage st).withEnv σ.env :=
          State.ext' rfl rfl HEq.rfl (heq_of_eq (TEnv.drop_append ps a σ.env)) rfl rfl rfl
        simpa only [Prog.runSt_nil, Except.bind, Frames.runSt_pop, Frames.runSt_seq, hT] using hM
      · have hens := hct.1
        rw [Ext.eq_of_depth body.ext .refl] at hens
        have hst : State.thin (Thin.atop (Olds ++ ps) Γ)
            ((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st σ.net σ.selfBalance) =
            State.withOlds [] σ.net σ.storage ((σ.withEnv a).withStorage st) :=
          State.ext' rfl rfl HEq.rfl (heq_of_eq (congrArg (TEnv.olds σ.net σ.storage)
            (TEnv.thin_atop_append ps a σ.env))) rfl rfl rfl
        exact hst ▸ hens

/-- `push` changes only the storage. -/
theorem push_storage (τ) (o) (h : Prog.run τ (call_part% 2 pushCall) = .ok o) :
    ∃ st, o = ⟨τ.withStorage st, List.prefix_refl _⟩ := by
  rcases push_run τ with ⟨-, h'⟩ | ⟨st, -, h'⟩ <;> cases h'.symm.trans h; exact ⟨st, rfl⟩

/-- `pop` changes only the storage. -/
theorem pop_storage (τ) (o) (h : Prog.run τ (call_part% 2 popCall) = .ok o) :
    ∃ st, o = ⟨τ.withStorage st, List.prefix_refl _⟩ := by
  rcases pop_run τ with ⟨-, h'⟩ | ⟨-, st, -, h'⟩ <;> cases h'.symm.trans h; exact ⟨st, rfl⟩

open Lean Elab Tactic Meta in
/-- `storage_contract h hs`: `total_contract` by `useStorageC`, `hs` saying that the body
changes only the storage. -/
elab "storage_contract " h:term:max ppSpace hs:term:max : tactic => withMainContext do
  let_expr Fml.Valid C φ := ← whnfR (← instantiateMVars (← getMainTarget))
    | throwError "storage_contract: expected a goal `⊨ᶠ φ`, scoped"
  let (H, _, _) ← Contract.peel C (mkApp2 (mkConst ``Hyps.nil) C (ctxE [])) (ctxE []) φ
  let H ← Term.exprToSyntax H
  evalTactic (← `(tactic| first
    | refine useStorageC (H := $H) (fun _ => rfl) (TotalSpec.normal $h) $hs ?pre ?post
    | refine useStorageC (H := $H) (fun _ => rfl) (TotalSpec.boxTrue $h) $hs ?pre ?post))

/-- `intro`s the state an update of locals lands on, computed. -/
macro "land" : tactic => `(tactic| (intro _ hs; first
  | cases hs.eq (Upd.lands_pop_nil ..)
  | cases hs.eq (Upd.lands_drop_nil ..)
  | cases hs.eq (Upd.lands_snoc_local (Upd.lands_nil _) _ rfl)
  | cases hs.eq (Upd.lands_decl (Upd.lands_decl (Upd.lands_nil _) _ rfl) _ rfl)
  | cases hs.eq (Upd.lands_decl (Upd.lands_nil _) _ rfl)))

/-- `⟨ push(v); t = top(); ⟩ t == v`: a push, then `top`, returns the pushed value. -/
theorem push_then_top : ⊨ᶠ dl!{ ⟨ push(v); uint256 t = top(); ⟩ t == v } := by
  storage_contract push_total push_storage
  · sol_symex; sol_close
  · iterate 4 sol_step
    total_contract .view (top_total _ _) <;> sol_symex <;> intro σ v c <;>
      land <;> land <;> intro st _ _ (h : PushFact st σ.storage v ∧ _) <;>
      have hl := lenW_succ.1 h.1.1 <;> land <;> land <;> land
    · exact (holds_nonempty _).2 (show 0 < st.obs.len arrL from hl ▸ Nat.succ_pos _)
    · intro r hr; land; land
      have hr' : some r = some (elemAt st ((predW st).getD (PrimTy.dflt .uint))) := hr.1
      have ht := h.1.2.1
      rw [lenW_arr] at ht
      rw [predW_eq (hl ▸ Nat.succ_pos _), hl, Nat.add_sub_cancel] at hr'
      exact hr'.trans ht

/-- `⟨ push(v); pop(); ⟩` restores the length, of the empty array too, and, `j` being any
index, every element. -/
theorem push_then_pop : ⊨ᶠ dl!{ n == arr.length ∧ (j < n → x == arr[j]) →
    ⟨ push(v); pop(); ⟩ (arr.length == n ∧ (j < n → arr[j] == x)) } := by
  storage_contract push_total push_storage
  · sol_symex; sol_close
  · iterate 3 sol_step
    storage_contract pop_total pop_storage <;> sol_symex <;> intro σ v x j n hp c <;>
      land <;> land <;> intro st _ _ (h : PushFact st σ.storage v ∧ _) <;>
      have hl := lenW_succ.1 h.1.1 <;> land <;> land
    · exact (holds_nonempty _).2 (show 0 < st.obs.len arrL from hl ▸ Nat.succ_pos _)
    · intro st' _ _ (h' : PopFact st' st ∧ _); land
      obtain ⟨hn, hx⟩ : some n = lenW (σ.storage.obs.len arrL) ∧
        (binopT (p := .uint) .lt rfl j (some n) = some true → some x = some (elemAt _ j)) := hp
      have hl' := h'.1.1
      rw [lenW_arr, predW_eq (hl ▸ Nat.succ_pos _), hl, Nat.add_sub_cancel] at hl'
      replace hl' := Decide.netConst_inj (Decide.obs_len_lt _ arrR) (Decide.obs_len_lt _ arrR)
        (Option.some.inj hl')
      refine ⟨(congrArg lenW hl').trans hn.symm,
        fun (hj : binopT (p := .uint) .lt rfl j (some n) = some true) => ?_⟩
      have hx := hx hj
      rw [hn, lt_arr] at hj
      exact (h'.1.2 j (lt_arr.2 (hl' ▸ hj))).trans ((h.1.2.2 j (lt_arr.2 hj)).trans hx.symm)

/-! ## The port's two obligations -/

/-- The obligation the port records as unknown for `push`, valid by `push_total`. -/
theorem pushTarget_valid : ⊨ᶠ pushTarget := by
  unfold pushTarget; storage_contract push_total push_storage <;> sol_symex
  · sol_close
  · intro σ i _; land; intro _; land; land; intro st _ _ h; land; exact h.1

/-- The obligation the port records as unknown for `pop`, valid by `pop_total`. -/
theorem popTarget_valid : ⊨ᶠ popTarget := by
  unfold popTarget; storage_contract pop_total pop_storage <;> sol_symex
  · sol_close
  · intro σ _; land; land; intro st _ _ h; land; exact h.1

/-- info: 'Solidity.Examples.TotalSpecs.Stack.push_requires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push_requires
/-- info: 'Solidity.Examples.TotalSpecs.Stack.pop_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_not_total
/-- info: 'Solidity.Examples.TotalSpecs.Stack.push_then_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push_then_top
/-- info: 'Solidity.Examples.TotalSpecs.Stack.push_then_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push_then_pop
/-- info: 'Solidity.Examples.TotalSpecs.Stack.pushTarget_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pushTarget_valid
/-- info: 'Solidity.Examples.TotalSpecs.Stack.popTarget_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms popTarget_valid

end Solidity.Examples.TotalSpecs.Stack
