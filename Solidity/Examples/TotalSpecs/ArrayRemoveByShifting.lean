import Solidity.Examples.TotalSpecs.Support
import Solidity.Examples.Benchmark.SolkeyData.ArrayRemoveByShifting
import Solidity.Examples.Benchmark.SolkeyData.ArrayRemoveByShiftingOpen
import Solidity.Calculus.Closer.Bytes
import Solidity.Calculus.ExactRun
import Solidity.Semantics.RunAccel

/-!
# Total specification of `remove`, an array removal by shifting

`remove` of `Examples/Benchmark/SolkeyData/ArrayRemoveByShifting.lean` and of its open variant.
The published invariant loses the shifted elements, so the loop is run instead, by induction on
the turns left: each slot from `_index` to before the last gets its right neighbour (`loop_run`).
With the `pop`, `remove` erases slot `_index` and writes no root but `arr` (`remove_run`); outside
`arr` it reverts (`remove_reverts`).  `test` returns from every typed state (`test_returns`), so
none of its `assert`s fails.

`open_total` is the total specification: `requires` the bounds check, `ensures` the open port's
three clauses.  `arr` is that contract's only root, so the frame formula states the ledger; that
no other root is written is `OnlyArr` in `remove_run`, over any contract with a `uint256[] arr`.
Both `removeTarget`s follow from a total specification and the run's fact that `_index` keeps its
value, which `ensures` reads at the end (`holds_call_of_total`).

A `TotalSpec`'s diamond admits an exhausted run (a push past the length bound), but none occurs
here: the theorems on runs give the state returned, and `test` pushes on a short array.
-/

namespace Solidity.Examples.TotalSpecs.ArrayRemoveByShifting

local notation "𝕌" => PrimTy.uint.Denote
abbrev Ps : Ctx := [.val .uint]

/-! ## The array -/
abbrev UInts : Ty := .ref (.array (.prim .uint))
variable {C : Contract} (h : C.rootType "arr" = some UInts) (st : Storage C)
/-- The live elements of an array value. -/
def elems (v : SVal UInts) : List 𝕌 :=
  (SVal.view v : ArrView (.prim .uint)).elems.toList.map SVal.view
/-- The live elements of `arr`. -/
def words : List 𝕌 := elems (st.get h)
/-- `arr` is the only root written: every other root of `st` is kept. -/
def OnlyArr (st st' : Storage C) : Prop :=
  ∀ (r : Name) (T : Ty) (hr : C.rootType r = some T), r ≠ "arr" → st'.get hr = st.get hr

abbrev arrR : SRef C UInts := SRef.ofRoot "arr" h
abbrev slot (k : 𝕌) : SRef C (.prim .uint) := (arrR h).index (.arr .dyn) k
theorem save_arr {v : SVal UInts} {l : List 𝕌} (hv : elems v = l) :
    ∃ st', st.save (arrR h) v = some st' ∧ words h st' = l ∧ OnlyArr st st' := by
  refine ⟨st.set h v, ?_, by rw [words, SFields.get_set_same, hv],
    fun _ _ hr hne => SFields.get_set_ne st h hr (Ne.symm hne) v⟩
  simp only [Storage.save, SRef.ofRoot, SVal.save_eq_saveM]
  cases st.get h; rfl
/-- The value of `arr`, its live elements and their number. -/
theorem get_arr : ∃ (n : Nat) (e : SVec (.prim .uint) n) (sh : SList (.prim .uint)) (hn : n < 2 ^ 256),
    st.find (arrR h) = some (.array e sh hn) ∧ words h st = e.toList.map SVal.view ∧
      e.toList.length = n ∧ (words h st).length = n := by
  simp only [Storage.find, SRef.ofRoot, SVal.find_eq_findM, SVal.findM_nil', words]
  cases st.get h with
  | array e sh hn => exact ⟨_, e, sh, hn, rfl, rfl, SVec.length_toList e,
      (List.length_map _).trans (SVec.length_toList e)⟩
theorem words_len_lt : (words h st).length < 2 ^ 256 :=
  let ⟨_, _, _, hn, _, _, _, hl⟩ := get_arr h st; Nat.lt_of_le_of_lt (Nat.le_of_eq hl) hn
theorem find_slot {k x : 𝕌} (hx : (words h st)[k.1.toNat]? = some x) :
    st.checkIndex (arrR h) (.arr .dyn) k = some () ∧ st.find (slot h k) = some (.prim x) := by
  obtain ⟨n, e, sh, hn, hf, hw, he, hl⟩ := get_arr h st
  rw [hw, List.getElem?_map, Option.map_eq_some_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hk := (List.getElem?_eq_some_iff.1 hy).1
  constructor
  · rw [Storage.checkIndex, hf]; exact if_pos (show k.1.toNat < n by omega)
  · rw [show slot h k = (arrR h).append (.at k .nil) from congrArg _ (Path.index_dyn k),
      Storage.find_appendM, hf, Option.bind_some, SVal.findM_at_nil, List.getElem?_append_left hk, hy]
    cases y; rfl
theorem save_slot {k : 𝕌} (x : 𝕌) (hk : k.1.toNat < (words h st).length) :
    ∃ st', st.save (slot h k) (.prim x) = some st' ∧
      words h st' = (words h st).set k.1.toNat x ∧ OnlyArr st st' := by
  obtain ⟨n, e, sh, hn, hf, hw, he, hl⟩ := get_arr h st
  have hk' : k.1.toNat < e.toList.length := by omega
  rw [show slot h k = (arrR h).append (.at k .nil) from congrArg _ (Path.index_dyn k),
    Storage.save_append, hf, Option.bind_some, hw]
  simp only [SVal.saveM, List.getElem?_append_left hk', List.getElem?_eq_getElem hk']
  refine save_arr h st ?_
  simp only [elems, SVal.view_array, SVec.toList_ofList]
  rw [List.set_append_left _ _ hk', List.take_append_of_le_length (by simp [he]),
    List.take_of_length_le (by simp [he]), List.map_set]; rfl
theorem pop_arr (hk : words h st ≠ []) : ∃ st', st.pop false (arrR h) = some st' ∧
    words h st' = (words h st).dropLast ∧ OnlyArr st st' := by
  obtain ⟨n, e, sh, hn, hf, hw, -⟩ := get_arr h st
  simp only [Storage.pop, hf, hw, Option.bind_eq_bind, Option.bind_some, SVal.view_array]
  split
  · next hr => exact absurd (by rw [hw, List.reverse_eq_nil_iff.1 hr]; rfl) hk
  · exact save_arr h st (by simp only [elems, SVal.view_array, SVec.toList_ofList, List.map_dropLast])

/-! ## Programs over `arr` -/
variable {Γ : Ctx}
abbrev arrP : SPath C Γ UInts := .loc (.root "arr" h)
abbrev arrLen : Val C Γ .uint := .len (arrP h) rfl
abbrev arrAt (i : Val C Γ .uint) : Loc C Γ (.prim .uint) := .index (.arr .dyn) (arrP h) i
abbrev top : Val C (.val .uint :: Γ) .uint := .simple (.local .here)
abbrev next (v : Val C Γ .uint) : Val C Γ .uint := .binop .add rfl rfl v (.simple (.lit 1 rfl))
abbrev prev (v : Val C Γ .uint) : Val C Γ .uint := .binop .sub rfl rfl v (.simple (.lit 1 rfl))
/-- The loop's condition `i < arr.length - 1` and turn `arr[i] = arr[i + 1]; i++;`. -/
abbrev guard : Val C [.val .uint, .val .uint] .bool := .binop .lt rfl rfl top (prev (arrLen h))
abbrev turn : Prog C [.val .uint, .val .uint] [.val .uint, .val .uint] :=
  .cons (.assign (arrAt h top) (.val (.read (arrAt h (next top)))))
    (.cons (.incDec .postInc rfl (.local .here)) .nil)
/-- The body of `remove`, over any contract with `uint256[] arr`; the invariant is the ports'. -/
def removeBody : Prog C [.val .uint] [.val .uint, .val .uint] :=
  .cons (.require (.binop .lt rfl rfl top (arrLen h)))
    (.cons (.declLocal .uint (.fresh "se" 2) (some top))
      (.cons (.loop (.inv (.binop .le rfl rfl (next top) (arrLen h)) none false []) (guard h) (turn h))
        (.cons (.pop (arrP h)) .nil)))
theorem run_ok {Δ : Ctx} {σ : State C Γ} {P : Prog C Γ Δ} {τ : State C Δ}
    (hr : Prog.runSt σ P = .ok τ) : ∃ o, Prog.run σ P = .ok o ∧ o.st = τ := by
  unfold Prog.runSt at hr
  cases e : Prog.run σ P <;> rw [e] at hr <;> cases hr; exact ⟨_, rfl, rfl⟩

/-! ## What the clauses' terms denote -/
theorem denote_len {τ : State C Γ} {s : Tm C Γ .st} {st : Storage C} (hs : s.denote τ = st.obs) :
    Tm.denote τ (.app2 .len s (.app0 (.root "arr" h))) = some (lenU _ (words_len_lt h st)) := by
  show lenW ((s.denote τ).len (.ref (arrR h))) = _
  obtain ⟨n, e, sh, hn, hf, -, -, hl⟩ := get_arr h st
  rw [hs, Storage.obs_len_ref_some hf]
  exact (dif_pos hn).trans (congrArg some (Subtype.ext (congrArg Int.ofNat hl.symm)))
/-- `v < arr.length`, `arr` read in `s`. -/
theorem holds_lt {τ : State C Γ} {s : Tm C Γ .st} {st : Storage C} (hs : s.denote τ = st.obs)
    {v : Tm C Γ (.val .uint)} {x : 𝕌} (hv : v.denote τ = some x) (hp) :
    holds τ (.eq (.app2 (.binop .lt hp) v (.app2 .len s (.app0 (.root "arr" h))))
      (.app0 (.lit (p := .bool) true))) ↔ x.1.toNat < (words h st).length := by
  have hx := uint_bounds x
  show ((v.denote τ).bind fun x => binopT .lt hp x (Tm.denote τ (.app2 .len s _))) = some true ↔ _
  rw [hv, denote_len h hs]
  refine Iff.trans (b := x.1 < ((words h st).length : Int)) ⟨fun e => of_decide_eq_true
    (Option.some.inj e), fun e => congrArg some (decide_eq_true e)⟩ (by omega)
theorem denote_slot {τ : State C Γ} {s : Tm C Γ .st} {k : Tm C Γ (.val .uint)} {st : Storage C}
    {x : 𝕌} (hs : s.denote τ = st.obs) (hk : k.denote τ = some x)
    (hx : x.1.toNat < (words h st).length) : Tm.denote τ (.app2 .find s (.app2 (.at (.arr .dyn))
      (.app0 (.root "arr" h)) k)) = (words h st)[x.1.toNat]? := by
  have e := List.getElem?_eq_getElem hx
  show some ((s.denote τ).word (.ref (slot h ((k.denote τ).getD (PrimTy.dflt _))))) = _
  rw [hs, hk, Option.getD_some, Storage.obs_word_ref_some (find_slot h st e).2, e]; rfl

/-! ## The runs of `remove` -/
variable (τ : State C Γ)
theorem eval_len : (arrLen h).evalT τ = .ok (lenU _ (words_len_lt h τ.storage)) := by
  show (TRes.ofOpt (τ.storage.len (arrR h))).bind _ = _
  obtain ⟨n, e, sh, hn, hf, -, -, hl⟩ := get_arr h τ.storage
  rw [Storage.len, hf]; exact congrArg Except.ok (Subtype.ext (congrArg Int.ofNat hl.symm))
theorem read_at {i : Val C Γ .uint} {k x : 𝕌} (hi : i.evalT τ = .ok k)
    (hx : (words h τ.storage)[k.1.toNat]? = some x) :
    (arrAt h i).resolveT τ = .ok (slot h k) ∧ (Val.read (arrAt h i)).evalT τ = .ok x := by
  have e : (arrAt h i).resolveT τ = .ok (slot h k) := by
    show (i.evalT τ).bind (fun k => (TRes.ofOpt (τ.storage.checkIndex (arrR h) _ k)).bind _) = _
    rw [hi]
    show (TRes.ofOpt (τ.storage.checkIndex (arrR h) _ k)).bind _ = _
    rw [(find_slot h _ hx).1]; rfl
  refine ⟨e, ?_⟩
  show ((arrAt h i).resolveT τ).bind _ = _
  rw [e]
  show (TRes.ofOpt (τ.storage.find _)).bind _ = _
  rw [(find_slot h _ hx).2]; rfl
variable (σ : State C Ps)
/-- `σ` with local `i` on top and storage `st`: heap, ledger, balance and transaction kept. -/
abbrev at2 (i : 𝕌) (st : Storage C) : State C [.val .uint, .val .uint] :=
  { σ with env := (i, σ.env), storage := st }
abbrev index : 𝕌 := σ.env.1
theorem guard_eval (i : 𝕌) (st : Storage C) (hl : 0 < (words h st).length) :
    (guard h).evalT (at2 σ i st) = .ok (decide (i.1 < ((words h st).length : Int) - 1) : Bool) := by
  have hb := words_len_lt h st
  obtain ⟨m, hm, e⟩ := Decide.uint_ofInt?_some (n := (words h st).length - 1) (by omega) (by omega)
  have e' : (prev (arrLen h)).evalT (at2 σ i st) =
    ((arrLen h).evalT (at2 σ i st)).bind fun x => TRes.ofOpt (PrimTy.uint.ofInt? (x.1 - 1)) := rfl
  show ((prev (arrLen h)).evalT _).bind _ = _
  rw [e', eval_len]
  show (TRes.ofOpt (PrimTy.uint.ofInt? (((words h st).length : Int) - 1))).bind _ = _
  rw [hm, ← e]; rfl
theorem turn_run (i : 𝕌) (st : Storage C) (hi : i.1.toNat + 1 < (words h st).length) :
    ∃ st' j, Prog.runSt (at2 σ i st) (turn h) = .ok (at2 σ j st') ∧ j.1 = i.1 + 1 ∧
      words h st' = (words h st).set i.1.toNat (words h st)[i.1.toNat + 1] ∧ OnlyArr st st' := by
  have hb := words_len_lt h st
  have hr := uint_bounds i
  obtain ⟨j, hj, ej⟩ := Decide.uint_ofInt?_some (n := i.1 + 1) (by omega) (by omega)
  have hi0 : i.1.toNat < (words h st).length := by omega
  obtain ⟨st', hs, hw, ho⟩ := save_slot h st (words h st)[i.1.toNat + 1] hi0
  refine ⟨st', j, ?_, ej, hw, ho⟩
  have ha : Stmt.runSt (at2 σ i st) (.assign (arrAt h top) (.val (.read (arrAt h (next top))))) =
      .ok (at2 σ i st') := by
    show Except.map _ ((((Val.read (arrAt h _)).evalT _).bind _ : TRes (SVal (.prim .uint))).bind _) = _
    rw [(read_at h (at2 σ i st) (i := next top) (k := j) (congrArg TRes.ofOpt hj)
      (by rw [show j.1.toNat = i.1.toNat + 1 by omega]; exact List.getElem?_eq_getElem hi)).2]
    show Except.map _ (((arrAt h _).resolveT _).bind _) = _
    rw [(read_at h (at2 σ i st) (i := top) (k := i) rfl (List.getElem?_eq_getElem hi0)).1]
    show Except.map _ ((TRes.ofOpt (st.save _ _)).bind _) = _
    rw [hs]; rfl
  rw [Prog.runSt_cons, ha, Except.bind, Prog.runSt_cons]
  show (Except.map _ (((TRes.ofOpt (PrimTy.uint.ofInt? (i.1 + 1))).bind _ :
    TRes (Out C σ.H _ × _)).bind _)).bind _ = _
  rw [hj]; rfl

/-- **The loop**, from any state with `i` inside `arr`: it returns with `i` at the last slot `j`;
slots `i ≤ k < j` hold their old right neighbours, all others and the length are kept. -/
theorem loop_run (i : 𝕌) (st : Storage C) (n : Nat) (hn : i.1.toNat + n + 1 = (words h st).length) :
    ∃ st' j, (∀ ann, Stmt.runSt (at2 σ i st) (.loop ann (guard h) (turn h)) = .ok (at2 σ j st')) ∧
      j.1.toNat + 1 = (words h st).length ∧ (words h st').length = (words h st).length ∧
      (∀ k, (words h st')[k]? = if i.1.toNat ≤ k ∧ k < j.1.toNat then (words h st)[k + 1]?
        else (words h st)[k]?) ∧ OnlyArr st st' := by
  have hr := uint_bounds i
  induction n generalizing i st with
  | zero =>
    refine ⟨st, i, fun ann => ?_, hn, rfl, fun k => (if_neg (by omega)).symm, fun _ _ _ _ => rfl⟩
    rw [Stmt.runSt_loop_unfold, guard_eval h σ i st (by omega), decide_eq_false (by omega)]; rfl
  | succ n ih =>
    have hi : i.1.toNat + 1 < (words h st).length := by omega
    obtain ⟨st₁, j, hrun, ej, hw, ho⟩ := turn_run h σ i st hi
    have hl : (words h st₁).length = (words h st).length := by rw [hw, List.length_set]
    obtain ⟨st', m, hrun', hm, hl', hs, ho'⟩ := ih j st₁ (by omega) (uint_bounds j)
    refine ⟨st', m, fun ann => ?_, hm.trans hl, hl'.trans hl, fun k => ?_,
      fun r T hr hne => (ho' r T hr hne).trans (ho r T hr hne)⟩
    · rw [Stmt.runSt_loop_unfold, guard_eval h σ i st (by omega), decide_eq_true (by omega), hrun]
      exact hrun' ann
    · rw [hs, hw]
      have ej : j.1.toNat = i.1.toNat + 1 := by omega
      grind
theorem require_run : Stmt.runSt σ (.require (.binop .lt rfl rfl top (arrLen h))) =
    if (index σ).1.toNat < (words h σ.storage).length then .ok σ else .error .revert := by
  have hr := uint_bounds (index σ)
  have e : (Val.binop .lt rfl rfl top (arrLen h) : Val C _ .bool).evalT σ =
    ((arrLen h).evalT σ).bind fun n => .ok (decide ((index σ).1 < n.1) : Bool) := rfl
  have e' (c : Val C [.val .uint] .bool) (b : Bool) (hc : c.evalT σ = .ok b) :
      Stmt.runSt σ (.require c) = if b then .ok σ else .error .revert := by
    show Except.map _ ((c.evalT σ).bind _) = _
    rw [hc]; cases b <;> rfl
  rw [e' _ _ (by rw [e, eval_len]; rfl)]
  congr 1; rw [decide_eq_true_eq]
  exact propext (by show _ < ((words _ _).length : Int) ↔ _; omega)

/-- **`remove` returns inside `arr`**, its slot `_index` erased: no exhaustion, no panic. -/
theorem remove_run (ha : (index σ).1.toNat < (words h σ.storage).length) :
    ∃ st' j, Prog.runSt σ (removeBody h) = .ok (at2 σ j st') ∧
      words h st' = (words h σ.storage).eraseIdx (index σ).1.toNat ∧ OnlyArr σ.storage st' := by
  obtain ⟨st₁, j, hrun, hj, hl, hs, ho⟩ := loop_run h σ (index σ) σ.storage
    ((words h σ.storage).length - 1 - (index σ).1.toNat) (by omega)
  obtain ⟨st', hp, hw, ho'⟩ := pop_arr h st₁ fun he => by rw [he, List.length_nil] at hl; omega
  refine ⟨st', j, ?_, ?_, fun r T hr hne => (ho' r T hr hne).trans (ho r T hr hne)⟩
  · rw [removeBody, Prog.runSt_cons, require_run, if_pos ha, Except.bind, Prog.runSt_cons]
    show Prog.runSt (at2 σ (index σ) σ.storage) _ = _
    rw [Prog.runSt_cons, hrun, Except.bind, Prog.runSt_cons]
    show (Except.map _ ((TRes.ofOpt (st₁.pop false _)).bind _)).bind _ = _
    rw [hp]; rfl
  · refine List.ext_getElem? fun k => ?_
    rw [hw, List.getElem?_dropLast, List.getElem?_eraseIdx, hs k]
    grind
/-- `remove` reverts outside `arr`. -/
theorem remove_reverts (ha : ¬ (index σ).1.toNat < (words h σ.storage).length) :
    Prog.run σ (removeBody h) = .error .revert := by
  have hr : Prog.runSt σ (removeBody h) = .error .revert := by
    rw [removeBody, Prog.runSt_cons, require_run, if_neg ha]; rfl
  unfold Prog.runSt at hr
  cases e : Prog.run σ (removeBody h) <;> rw [e] at hr <;> cases hr; rfl
/-- `_index < arr.length`, the body's bounds check, as the total specifications' `requires`. -/
abbrev inside : Fml C [.val .uint] := .eq (.app2 (.binop .lt rfl) (.pvV .here)
  (.app2 .len (.app0 .storage) (.app0 (.root "arr" h)))) (.app0 (.lit (p := .bool) true))
/-- A total specification of `remove`'s body from what its `ensures` and frame say. -/
theorem total_of {ens frame : Fml C (Olds ++ Ps)}
    (hens : ∀ (σ : State C Ps) st', (index σ).1.toNat < (words h σ.storage).length →
      words h st' = (words h σ.storage).eraseIdx (index σ).1.toNat →
      holds (State.withOlds (ps := Ps) [] σ.net σ.storage (σ.withStorage st')) (.and ens frame)) :
    TotalSpec (CallRet.none (Γ := Γ)) (removeBody h) (inside h) ens frame := by
  refine ⟨fun σ hq => ?_, fun σ hq =>
    ⟨.revert, remove_reverts h σ fun ha => hq ((holds_lt h (st := σ.storage) rfl rfl _).2 ha), .inl rfl⟩⟩
  have ha := (holds_lt h (st := σ.storage) rfl rfl _).1 hq
  obtain ⟨st', j, hrun, hw, -⟩ := remove_run h σ ha
  obtain ⟨⟨_, _⟩, ho, rfl⟩ := run_ok hrun
  show Modality.diamond.afterRunTR _ ((Prog.run σ (removeBody h)).map _)
  rw [ho]; exact ⟨hens σ st' ha hw, nofun⟩

/-! ## Calls -/
/-- A call without results: its body's run, the caller's locals back. -/
theorem run_call {ps Γf : Ctx} {f : Name} {args : Args C Γ ps} {body : Prog C ps Γf}
    {ret : CallRet Γ [] Γ} (hret : ret = .none ∨ ret = .rets .nil) {a : TEnv C τ.H ps}
    (ha : args.evalT τ = .ok a) : Stmt.runSt τ (.call f args ret body) =
      (Prog.run (τ.withEnv a) body).map fun o => o.st.withEnv (TEnv.wk o.ext Γ τ.env) := by
  rcases hret with rfl | rfl <;>
  · show (TRun.call (rs := []) args _ body.ext body.runR τ).map _ = _
    rw [TRun.call_eq, ha]
    show (TRun.callFrom (rs := []) _ body.ext body.runR τ _).map _ = _
    unfold TRun.callFrom
    show ((Prog.run (τ.withEnv a) body).bind _).map _ = _
    cases Prog.run (τ.withEnv a) body <;> rfl
abbrev entry (k : 𝕌) : State C Ps := τ.withEnv (Δ := Ps) (k, ())
/-- `remove(k);` inside `arr`. -/
theorem run_remove {k : 𝕌} {f : Name} {args : Args C Γ [.val .uint]} (ha : args.evalT τ = .ok (k, ()))
    {l : List 𝕌} (hl : words h τ.storage = l) (hk : k.1.toNat < l.length) :
    ∃ st', Stmt.runSt τ (.call f args .none (removeBody h)) = .ok (τ.withStorage st') ∧
      words h st' = l.eraseIdx k.1.toNat := by
  subst hl
  obtain ⟨st', j, hrun, hw, -⟩ := remove_run h (entry τ k) hk
  obtain ⟨⟨_, ext⟩, ho, rfl⟩ := run_ok hrun
  refine ⟨st', ?_, hw⟩
  rw [run_call τ (.inl rfl) ha, ho]
  show Except.ok (State.withEnv _ (TEnv.wk ext Γ τ.env)) = _
  rw [TEnv.wk_self]; rfl
/-- A call of `remove` at the box, from a total specification: `requires` is not owed.  `ensures`
reads the parameter's final value, which the run (`remove_run`) keeps.  `useTotalBoxC` does not
apply: `Prog.within` admits no `pop`. -/
theorem holds_call_of_total {Γ₀ : Ctx} {req : Fml C Ps} {ens frame : Fml C (Olds ++ Ps)}
    (ht : TotalSpec (Γ := Γ₀) .none (removeBody h) req ens frame) {f : Name}
    {args : Args C Γ [.val .uint]} {φ : Fml C Γ} {k : 𝕌} (ha : args.evalT τ = .ok (k, ()))
    (hφ : ∀ st', holds (entry τ k) req →
      holds (State.withOlds (ps := Ps) [] τ.net τ.storage ((entry τ k).withStorage st'))
        (.and ens frame) → holds (τ.withStorage st') φ) :
    holds τ (.modal .box (.cons (.call f args (.rets .nil) (removeBody h)) .nil) .nil φ) := by
  rw [holds_modal_iff, Prog.runSt_single]
  by_cases hk : k.1.toNat < (words h τ.storage).length
  · obtain ⟨st', j, hrun, -⟩ := remove_run h (entry τ k) hk
    obtain ⟨⟨_, ext⟩, ho, rfl⟩ := run_ok hrun
    have hq : holds (entry τ k) req := Classical.byContradiction
      fun hq => by obtain ⟨_, he, -⟩ := ht.revert _ hq; exact nomatch ho.symm.trans he
    have hn : Modality.diamond.afterRunTR _ ((Prog.run (entry τ k) (removeBody h)).map _) :=
      ht.normal _ hq
    rw [ho] at hn
    rw [run_call τ (.inr rfl) ha, ho]
    refine ⟨?_, nofun⟩
    show holds (State.withEnv _ (TEnv.wk ext Γ τ.env)) φ
    rw [TEnv.wk_self]; exact hφ st' hq hn.1
  · rw [run_call τ (.inr rfl) ha, remove_reverts h _ hk]
    exact ⟨trivial, nofun⟩
/-- A specification's `\old` snapshot, declared. -/
theorem holds_old {x : Var} {φ : Fml C (.old :: Γ)} (hφ : holds (τ.push (t := .old) τ.storage) φ) :
    holds τ (.upd .box (Upd.nil.decl x (.store (.app0 .storage))) φ) := by
  refine (Upd.afterT_lands_iff (g := τ.globG) (τ := τ.push (t := .old) τ.storage)
    ⟨rfl, rfl, fun i => ?_⟩ .box _).2 hφ
  cases i <;> rfl

/-! ## The statements of `test` -/
variable {l : List 𝕌}
/-- One statement that writes at most `arr`, then the rest. -/
theorem step {Δ : Ctx} {s : Stmt C Γ Γ} {P : Prog C Γ Δ}
    (hs : ∃ st', Stmt.runSt τ s = .ok (τ.withStorage st') ∧ words h st' = l)
    (hP : ∀ st', words h st' = l → ∃ υ, Prog.runSt (τ.withStorage st') P = .ok υ) :
    ∃ υ, Prog.runSt τ (.cons s P) = .ok υ := by
  obtain ⟨st', hs, hl⟩ := hs
  rw [Prog.runSt_cons, hs]; exact hP st' hl
theorem run_delete : ∃ st', Stmt.runSt τ (.delete (.root "arr" h)) = .ok (τ.withStorage st') ∧
    words h st' = [] := by
  obtain ⟨n, e, sh, hn, hf, -⟩ := get_arr h τ.storage
  obtain ⟨st', hs, hw, -⟩ := save_arr h τ.storage (v := .array .nil (.ofList (e.defaultOf.toList ++
    sh.toList)) (by decide)) (l := [])
    (by simp only [elems, SVal.view_array, SVec.toList, List.map_nil])
  refine ⟨st', ?_, hw⟩
  have e : Stmt.runSt τ (.delete (.root "arr" h)) = ((TRes.ofOpt (τ.storage.delete (arrR h))).bind
    fun st => .ok ⟨τ.withStorage st, List.prefix_refl _⟩ : TRes (Out C τ.H Γ)).map (·.st) := rfl
  simp only [e, Storage.delete, hf, Option.bind_eq_bind, Option.bind_some, SVal.defaultOf_array, hs]
  rfl
theorem run_push (hl : words h τ.storage = l) (hk : l.length + 1 < 2 ^ 256) {n : Int} (hn) (hd) :
    ∃ st', Stmt.runSt τ (.push (arrP h) (some (.val (.simple (.lit n hn)))) hd) =
      .ok (τ.withStorage st') ∧ words h st' = l ++ [PrimTy.ofLit .uint n hn] := by
  subst hl
  obtain ⟨m, e, sh, hm, hf, hw, -, hl⟩ := get_arr h τ.storage
  rw [hl] at hk
  obtain ⟨st', hs, hw', -⟩ := save_arr h τ.storage (v := .array (.ofList (e.toList ++
    [.prim (PrimTy.ofLit .uint n hn)])) (.ofList (pushSlot _ sh.toList).2)
      (by rw [List.length_append, SVec.length_toList]; exact hk)) rfl
  refine ⟨st', ?_, by
    rw [hw', hw]; simp only [elems, SVal.view_array, SVec.toList_ofList, List.map_append]; rfl⟩
  have e : TRun.push (arrP h) (some (.val (.simple (.lit n hn)))) τ =
    if τ.storage.full (arrR h) then .error .exhausted else (TRes.ofOpt (τ.storage.push (arrR h)
      fun _ => some (SVal.prim (PrimTy.ofLit .uint n hn)).strip)).bind
      fun st => .ok ⟨τ.withStorage st, List.prefix_refl _⟩ := rfl
  show (TRun.push (arrP h) (some (.val (.simple (.lit n hn)))) τ).map _ = _
  simp only [e, Storage.full, Storage.push, hf, SVal.strip_prim, Option.bind_eq_bind,
    Option.bind_some, SVal.view_array, hk, decide_true, Bool.not_true, dite_true, hs]
  rfl
/-- `assert(v == n);` where `v` is `n`. -/
theorem run_assert (hl : words h τ.storage = l) {v : Val C Γ .uint} {n : Int} (hn)
    (hv : ∃ x : 𝕌, v.evalT τ = .ok x ∧ x.1 = n) : ∃ st', Stmt.runSt τ (.assert (.binop .eqB rfl rfl v
      (.simple (.lit n hn)))) = .ok (τ.withStorage st') ∧ words h st' = l := by
  obtain ⟨x, hx, e⟩ := hv
  refine ⟨τ.storage, ?_, hl⟩
  have e' : (Val.binop .eqB rfl rfl v (.simple (.lit n hn)) : Val C Γ .bool).evalT τ =
    (v.evalT τ).bind fun x => .ok (decide (x.1 = n) : Bool) := rfl
  show Except.map _ (((Val.binop .eqB rfl rfl v _ : Val C Γ .bool).evalT τ).bind _) = _
  rw [e', hx, Except.bind, decide_eq_true e]; rfl

/-! ## The ports -/
open scoped Scoped
section Open
open Benchmark.SolkeyData.ArrayRemoveByShiftingOpen
local instance : InContract := ⟨ArrayRemoveByShifting⟩
def openCall : Fml ArrayRemoveByShifting [] := dl!{ [ remove(x); ] true }

/-- **`remove`'s total specification**, at the open port. -/
theorem open_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 (openCall))
    cdlIn![uint se1]{ se1 < arr.length }
    cdlIn![uint se1, old, oldNet]{
      find(storage, arr.length) = find(old, arr.length) - 1 ∧
        (∀ uint j; (0 <= j ∧ j < se1 → find(storage, arr[j]) = find(old, arr[j]))) ∧
        (∀ uint j; (se1 <= j ∧ j < find(storage, arr.length) →
          find(storage, arr[j]) = find(old, arr[j + 1]))) }
    cdlIn![uint se1, old, oldNet]{ ∀ uint a; net(a) = net(oldNet, a) } := by
  refine total_of rfl fun σ st' ha hw => ?_
  have hr := uint_bounds (index σ)
  have hn := words_len_lt rfl σ.storage
  have hl : (words rfl st').length = (words rfl σ.storage).length - 1 :=
    hw ▸ List.length_eraseIdx_of_lt ha
  refine ⟨⟨?_, fun j hj => ?_, fun j hj => ?_⟩, fun a => congrArg some (decide_eq_true rfl)⟩
  · refine (denote_len rfl (st := st') rfl).trans (Eq.symm ?_)
    show (Tm.denote _ (Tm.app2 .len _ _)).bind (fun x => PrimTy.uint.ofInt? (x.1 - 1)) = _
    rw [denote_len rfl (st := σ.storage) rfl]
    refine (congrArg PrimTy.uint.ofInt? ?_).trans (Decide.uint_ofInt?_ival _)
    show ((words rfl σ.storage).length : Int) - 1 = ((words rfl st').length : Int)
    omega
  · have h1 : j.1 < (index σ).1 := of_decide_eq_true (Option.some.inj hj.2)
    have hj := uint_bounds j
    refine (denote_slot rfl (st := st') (x := j) rfl rfl (by omega)).trans (Eq.trans ?_
      (denote_slot rfl (st := σ.storage) (x := j) rfl rfl (by omega)).symm)
    rw [hw, List.getElem?_eraseIdx, if_pos (by omega)]
  · have h1 : (index σ).1 ≤ j.1 := of_decide_eq_true (Option.some.inj hj.1)
    have h2 := (holds_lt rfl (st := st') rfl (x := j) rfl _).1 hj.2
    have hj := uint_bounds j
    obtain ⟨m, hm, e⟩ := Decide.uint_ofInt?_some (n := j.1 + 1) (by omega) (by omega)
    refine (denote_slot rfl (st := st') (x := j) rfl rfl (by omega)).trans (Eq.trans ?_
      (denote_slot rfl (st := σ.storage) (x := m) rfl ?_ (by omega)).symm)
    · rw [hw, List.getElem?_eraseIdx, if_neg (by omega), show m.1.toNat = j.1.toNat + 1 by omega]
    · exact hm

theorem open_removeTarget_valid : ⊨ᶠ removeTarget := fun _ _ _ =>
  holds_old _ (holds_call_of_total rfl _ (Γ₀ := []) (k := _) open_total rfl fun _ _ h => h.1)

/-- **Control**: with `requires true` no `ensures` and frame give `remove` a total specification:
where `arr` is empty `remove(0)` reverts. -/
theorem remove_true_not_total {Γ : Ctx} {ens frame} :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 (openCall)) cdlIn![uint se1]{ true } ens frame := by
  obtain ⟨st, -, h0⟩ := run_delete (C := ArrayRemoveByShifting) rfl (State.init _)
  exact TotalSpec.not_of_reverts (entry ((State.init _).withStorage st) (PrimTy.dflt .uint)) trivial
    ⟨.revert, remove_reverts rfl _ (show ¬ _ < (words rfl st).length by rw [h0]; exact Nat.not_lt_zero _),
      .inl rfl⟩

end Open

section Closed
open Benchmark.SolkeyData.ArrayRemoveByShifting
local instance : InContract := ⟨ArrayRemoveByShifting⟩
def testCall : Fml ArrayRemoveByShifting [] := dl!{ [ test(); ] true }
/-- The other port's `ensures` is only the bounds check, so a total specification with that `requires`
and trivial `ensures` and frame suffices. -/
theorem closed_removeTarget_valid : ⊨ᶠ removeTarget := fun _ _ _ =>
  holds_old _ (holds_call_of_total rfl _ (Γ₀ := []) (k := _) (ens := .tt) (frame := .tt)
    (total_of (C := ArrayRemoveByShifting) rfl fun _ _ _ _ => And.intro trivial trivial) rfl
    fun _ hq _ => hq)

/-- **`test` returns from every typed state**: every `assert` holds (a failing one panics), no push
is exhausted and no loop diverges. -/
theorem test_returns (σ : State ArrayRemoveByShifting []) :
    ∃ τ, Prog.runSt σ (call_part% 2 (testCall)) = .ok τ := by
  have len {l l' : List 𝕌} (w : l = l') : (l.length : Int) = l'.length := by rw [w]
  refine step rfl σ (run_delete rfl σ) fun _ w => ?_
  iterate 5 refine step rfl _ (run_push rfl _ w (by decide) rfl rfl) fun _ w => ?_
  refine step rfl _ (run_remove rfl _ (k := PrimTy.ofLit .uint 2 rfl) rfl w (by decide)) fun _ w => ?_
  iterate 4 refine step rfl _ (run_assert rfl _ w rfl
    ⟨_, (read_at rfl _ rfl ((congrArg (·[_]?) w).trans rfl)).2, rfl⟩) fun _ w => ?_
  refine step rfl _ (run_assert rfl _ w rfl ⟨_, eval_len rfl _, len w⟩) fun _ w => ?_
  refine step rfl _ (run_delete rfl _) fun _ w => ?_
  refine step rfl _ (run_push rfl _ w (by decide) rfl rfl) fun _ w => ?_
  refine step rfl _ (run_remove rfl _ (k := PrimTy.ofLit .uint 0 rfl) rfl w (by decide)) fun _ w => ?_
  refine step rfl _ (run_assert rfl _ w rfl ⟨_, eval_len rfl _, len w⟩) fun _ w => ?_
  exact ⟨_, rfl⟩
theorem testTarget_valid : ⊨ᶠ testTarget := by
  intro σ _
  obtain ⟨o, ho, -⟩ := run_ok (test_returns σ).choose_spec
  refine (holds_modal_iff _ _ _ _).2 ?_
  rw [Prog.runSt_single, run_call σ (ps := []) (.inr rfl) (a := ()) rfl]
  show Modality.box.afterRunTR _ ((Except.map _ (Prog.run σ _)).bind _)
  rw [ho]; exact ⟨trivial, nofun⟩

end Closed

/-- info: 'Solidity.Examples.TotalSpecs.ArrayRemoveByShifting.open_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms open_total
/-- info: 'Solidity.Examples.TotalSpecs.ArrayRemoveByShifting.open_removeTarget_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms open_removeTarget_valid
/-- info: 'Solidity.Examples.TotalSpecs.ArrayRemoveByShifting.closed_removeTarget_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closed_removeTarget_valid
/-- info: 'Solidity.Examples.TotalSpecs.ArrayRemoveByShifting.testTarget_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms testTarget_valid
/-- info: 'Solidity.Examples.TotalSpecs.ArrayRemoveByShifting.remove_true_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remove_true_not_total

end Solidity.Examples.TotalSpecs.ArrayRemoveByShifting
