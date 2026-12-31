import Solidity.Examples.Benchmark.Bytes.SliceCopy
import Solidity.Examples.TotalSpecs.Support
import Solidity.Semantics.AllocBytes
import Solidity.Semantics.RunAccel
import Solidity.Typing.Constructibility
import Solidity.Theory.Typed.Leaves

/-!
# Total specification of `SliceCopy`

`function keep(bytes calldata data, uint256 startIndex, uint256 endIndex) external
{ stored = data[startIndex:endIndex]; }`, the slice of any length; every byte is a `uint` word.

* `save_reads`: a saved array of words reads back with its length and elements, by the copy's structure.
* `keep_returns_iff`: with `data` set, `keep` returns exactly within the bounds and reverts otherwise.
* `keep_stores`: the stored length and bytes; bytes of an earlier longer value read `0`.
* `keep_total`: length, bytes and cleared bytes as a total specification; `requires` excludes an unset `data`.
* `keepTarget_valid`: the port's obligation is valid (`⊨ᶠ`, by the run; no derivation is given).
* `three_empty`, `three_past_end`: the controls.
-/

namespace Solidity.Examples.TotalSpecs.SliceCopy
open Solidity.Examples.Benchmark.Bytes.SliceCopy Solidity.Examples.TotalSpecs.Support Scoped
local instance : InContract := ⟨SliceCopy⟩

abbrev U := PrimTy.uint.Denote
/-- The callee's frame: `endIndex`, `startIndex`, `data`. -/
abbrev Frame := State SliceCopy [.val .uint, .val .uint, .mem bytesR]

section
variable {C : Contract} {Γ : Ctx} {H : HTy} {P : PrimTy}

/-- **The storage law**, for any array of words saved whole: its length and elements read back; a slot
past them reads the default below the old length and is unchanged from there on. -/
theorem save_reads {st st' : Storage C} {r : SRef C (.ref (.array (.prim P)))} {hp : Heap H}
    {m : HRef H (.array (.prim P))} (h : st.write r (MVal.copyMToSt hp (T := .ref (.array (.prim P))) m) = some st') :
    ∃ n₀, st.len r = some n₀ ∧ st'.len r = some (hp.lenU m) ∧ ∀ i : U, st'.find (r.index (.arr .dyn) i) =
        if i.1 < (hp.lenU m).1 then (hp.index m .dyn i).map fun w => SVal.prim (p := P) w
        else if i.1 < n₀.1 then some (.prim (PrimTy.dflt P)) else st.find (r.index (.arr .dyn) i) := by
  unfold Storage.write at h
  simp only [SVal.isPrim, Ty.isPrimitive, Bool.false_eq_true, ite_false, Option.bind_eq_bind] at h
  cases hf : st.find r with
  | none => simp only [hf, Option.bind_none, reduceCtorEq] at h
  | some old =>
    rw [hf, Option.bind_some] at h
    have hs := Storage.find_save_same h
    have hl := MVal.copyMToSt_len hp m
    have hi := fun i => MVal.copyMToSt_findM_at hp m i Path.nil
    revert hs hl hi
    generalize MVal.copyMToSt hp (T := .ref (.array (.prim P))) m = new
    intro hs hl hi
    cases old with | @array _ m₀ oel osh h₀ =>
    cases new with | @array _ n nel nsh hn =>
    rw [SVal.overlay_array] at hs; rw [SVal.view_array] at hl; dsimp only at hl; subst hl
    refine ⟨lenU m₀ h₀, ?_, ?_, fun i => ?_⟩
    · simp only [Storage.len, hf]; rfl
    · simp only [Storage.len, hs]; rfl
    · have hb := uint_bounds i
      specialize hi i; rw [SVal.findM_at'] at hi
      have hr : r.index (.arr .dyn) i = r.append (.at i .nil) := by rw [SRef.index, Path.index_dyn]
      rw [hr, Storage.find_append, Storage.find_append, hs, hf, Option.bind_some, Option.bind_some,
        SVal.find_eq_findM, SVal.find_eq_findM, SVal.findM_at', SVal.findM_at']
      show _ = if i.1 < ((hp.len m .dyn : Nat) : Int) then _ else if i.1 < (m₀ : Int) then _ else _
      have hlo : (SVec.overlayOn (oel.toList ++ osh.toList) nel).toList.length = hp.len m .dyn := SVec.length_toList _
      by_cases h1 : i.1 < ((hp.len m .dyn : Nat) : Int)
      · rw [if_pos h1, List.getElem?_append_left (by omega), SVec.getElem?_overlayOn]
        rw [List.getElem?_append_left (by rw [SVec.length_toList]; omega)] at hi
        have hv (a b : Option (SVal (.prim P))) : SVal.overlayOpt a b = b := by
          rcases b with _ | b
          · exact SVal.overlayOpt_none a
          · cases a <;> cases b <;> simp [SVal.overlayOpt, SVal.strip_prim, SVal.overlay_prim']
        rw [hv, hi, Heap.index]
        rcases (MObj.elems ArrTy.dyn (hp.get m))[i.val.toNat]? with _ | w
        · rfl
        · exact congrArg (Option.bind · _) (congrArg some (MVal.copyMToSt_prim hp w))
      · rw [if_neg h1, List.getElem?_append_right (by omega), hlo, SList.toList_ofList]
        by_cases h2 : i.1 < (m₀ : Int)
        · have := shadow_getElem?_lt SVal.defaultOf oel.toList osh.toList (n := hp.len m .dyn)
            (i := i.1.toNat) (by omega) (by rw [SVec.length_toList]; omega)
          rw [SVec.length_toList] at this; rw [if_pos h2, this]
          rw [List.getElem?_eq_getElem (by rw [SVec.length_toList]; omega)]
          simp only [Option.map_some, Option.bind_some, SVal.defaultOf_prim', SVal.findM_nil']
        · have := shadow_getElem?_ge SVal.defaultOf oel.toList osh.toList (n := hp.len m .dyn)
            (i := i.1.toNat) (by omega) (by rw [SVec.length_toList]; omega)
          rw [SVec.length_toList] at this; rw [if_neg h2, this]

/-- `new bytes(n)` at any length `n`: a fresh object of `n` zero words. -/
theorem runSt_newBytes (σ : State C Γ) (x : Var) (n : Simple C Γ .uint) :
    Stmt.runSt σ (.declMem bytesR x (some (.newArr n rfl)) rfl rfl) =
      .ok (σ.allocPush (zerosObj σ.H (n.evalT σ).1.toNat (by have := uint_bounds (n.evalT σ); omega))) := by
  have h : TRun.declMem bytesR (some (.newArr n rfl)) rfl σ = .ok ⟨σ.allocPush (zerosObj σ.H (n.evalT σ).1.toNat
      (by have := uint_bounds (n.evalT σ); omega)), List.prefix_append _ _⟩ := by
    simp only [TRun.declMem, MRhs.evalT, State.copyStToMG, State.grow, newArrT, bind, Except.bind, pure, Except.pure]
    with_unfolding_all exact State.adopt_push_alloc σ _ _ (SVal.copyStToM_zeros σ.heap _ _ _ _) _ _
  exact congrArg (Except.map (·.st)) h

/-- The words of a `bytes` object. -/
def words {H : HTy} (hp : Heap H) (d : HRef H bytesR) : List U := MObj.elems .dyn (hp.get d)
theorem words_lt {H : HTy} (hp : Heap H) (d : HRef H bytesR) : (words hp d).length < 2 ^ 256 := hp.len_dyn_lt d
theorem words_alloc {H : HTy} (hp : Heap H) (d : HRef H bytesR) {R : RefTy} (o : MObj H R) :
    words (hp.alloc o).1 (d.wk (List.prefix_append _ _)) = words hp d := by
  unfold words; rw [Heap.keeps_alloc]; simp only [MObj.elems_dyn, MObj.wk]; exact List.map_id _

/-- An unsigned result in range. -/
theorem ofInt?_nat {z : Int} {n : Nat} (hz : z = n) (h : n < 2 ^ 256) : PrimTy.ofInt? .uint z = some (uintOfNat n) := by
  subst hz; simp only [PrimTy.ofInt?, dif_pos (lenU_inRange h), uintOfNat_eq_lenU h, lenU]
theorem add_nat (x : U) {k : Nat} (h : x.1.toNat + k < 2 ^ 256) :
    BinOp.add.evalT (p := .uint) rfl x (uintOfNat k) = some (uintOfNat (x.1.toNat + k)) := by
  have := uint_bounds x; exact ofInt?_nat (by rw [uintOfNat_val (by omega)]; omega) h

/-- `while (j < L) { r[j] = b[o + j]; j = j + 1; }`, below `j`, `r` and `L`. -/
def copyLoop (o : Idx Γ (.val .uint)) (b : Idx Γ (.mem bytesR)) :
    Stmt C (.val .uint :: .mem bytesR :: .val .uint :: Γ) (.val .uint :: .mem bytesR :: .val .uint :: Γ) :=
  .loop .auto (.binop .lt rfl rfl (.simple (.local .here)) (.simple (.local (.there (.there .here)))))
    (.cons (.assignMem (.index .dyn (.var (.there .here) rfl) (.simple (.local .here)))
      (.val (.readMem (.index .dyn (.var (.there (.there (.there b))) rfl)
        (.binop .add rfl rfl (.simple (.local (.there (.there (.there o))))) (.simple (.local .here)))))))
    (.cons (.assignLocal .here (.binop .add rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl)))) .nil))

/-- The head of the loop with `r` holding `W` and `j = k`. -/
def head (τ : State C (.val .uint :: Γ)) (W : List U) (hW : W.length < 2 ^ 256)
    (k : Nat) : State C (.val .uint :: .mem bytesR :: .val .uint :: Γ) :=
  (τ.allocPush (wordsObj τ.H W hW)).push (t := .val .uint) (uintOfNat k)

/-- The words written after `k` turns: the first `k` of the slice, zeros after. -/
def filled (l : List U) (s n k : Nat) : List U := (l.drop s).take k ++ List.replicate (n - k) (PrimTy.dflt .uint)
theorem head_congr (τ : State C (.val .uint :: Γ)) {V W : List U} (e : V = W)
    (hV hW k) : head τ V hV k = head τ W hW k := by subst e; rfl
theorem head_zeros (τ : State C (.val .uint :: Γ)) (l : List U) (s : Nat) {m n : Nat}
    (e : m = n) (hm hW) : (τ.allocPush (zerosObj τ.H m hm)).push (t := .val .uint) (uintOfNat 0) =
      head τ (filled l s n 0) hW 0 := by subst e; rfl

theorem copy_turn (τ : State C (.val .uint :: Γ)) (o : Idx Γ (.val .uint)) (b : Idx Γ (.mem bytesR))
    {d : HRef τ.H bytesR} (hb : TEnv.get b τ.env.2 = some d) (W hW) {k : Nat} (hk : k < W.length) {w : U}
    (hw : (words τ.heap d)[(TEnv.get o τ.env.2 : U).1.toNat + k]? = some w) :
    Stmt.run (head τ W hW k) (.assignMem (.index .dyn (.var (.there .here) rfl) (.simple (.local .here)))
      (.val (.readMem (.index .dyn (.var (.there (.there (.there b))) rfl)
        (.binop .add rfl rfl (.simple (.local (.there (.there (.there o))))) (.simple (.local .here))))))) =
      .ok ⟨head τ (W.set k w) (by rw [List.length_set]; exact hW) k, List.prefix_refl _⟩ := by
  have hg : TEnv.get (.there .here) (head τ W hW k).env = (some (τ.alloc (wordsObj τ.H W hW)).2 : Option (HRef _ bytesR)) := rfl
  have hj : (TEnv.get .here (head τ W hW k).env : U) = uintOfNat k := rfl
  have hs : (TEnv.get (.there (.there (.there o))) (head τ W hW k).env : U) = TEnv.get o τ.env.2 := TEnv.get_wk _ o τ.env.2
  have hd : (TEnv.get (.there (.there (.there b))) (head τ W hW k).env : Option (HRef _ bytesR)) =
      some (d.wk (List.prefix_append _ _)) := (TEnv.get_wk _ b τ.env.2).trans (by rw [hb]; rfl)
  show TRun.assignMem _ _ _ = _
  simp only [TRun.assignMem, MSrc.mvalT, Val.evalT, MLoc.addrT, MPath.mvalT, Simple.evalT, hg, hj, hs, hd,
    bind, Except.bind, pure, Except.pure]
  have hlt : (TEnv.get o τ.env.2 : U).1.toNat + k < 2 ^ 256 :=
    Nat.lt_trans (List.getElem?_eq_some_iff.1 hw).1 (Heap.len_dyn_lt τ.heap d)
  have hr : (head τ W hW k).heap.readAddr (.index (d.wk (List.prefix_append _ _)) .dyn
      (uintOfNat ((TEnv.get o τ.env.2 : U).1.toNat + k))) = some w := by
    show (words (τ.heap.alloc _).1 _)[_]? = _; rw [words_alloc, uintOfNat_val hlt]; exact hw
  have hwr : (head τ W hW k).heap.writeAddr (.index (τ.alloc (wordsObj τ.H W hW)).2 .dyn
      (uintOfNat k)) w = some (τ.heap.alloc (wordsObj τ.H (W.set k w) (by rw [List.length_set]; exact hW))).1 := by
    show (if _ < (MObj.elems .dyn ((τ.allocPush _).heap.get _)).length then some ((τ.allocPush _).heap.set _
      (MObj.setElem .dyn ((τ.allocPush _).heap.get _) _ _)) else none) = _
    rw [State.allocPush_get, MObj.wk_bytes_len, uintOfNat_val (by omega), if_pos (by exact hk),
      MObj.setElem_wk_bytes, State.allocPush_set]
    simp only [MObj.setElem_dyn]; rfl
  have ha : BinOp.add.shortT (TEnv.get o τ.env.2 : U) = none := rfl
  simp only [ha, add_nat _ hlt, TRes.ofOpt, hr, hwr]; rfl

theorem filled_length {l : List U} {s n k : Nat} (h : s + n ≤ l.length) (hk : k ≤ n) : (filled l s n k).length = n := by
  simp only [filled, List.length_append, List.length_take, List.length_drop, List.length_replicate]; omega
theorem filled_lt {l : List U} {s n : Nat} (hl : l.length < 2 ^ 256)
    (h : s + n ≤ l.length) (k : Nat) : (filled l s n k).length < 2 ^ 256 := by
  simp only [filled, List.length_append, List.length_take, List.length_drop, List.length_replicate]; omega
theorem filled_set {l : List U} {s n k : Nat} (hk : k < n) {w : U} (hw : l[s + k]? = some w) :
    (filled l s n k).set k w = filled l s n (k + 1) := by
  have hs := (List.getElem?_eq_some_iff.1 hw).1
  have hl : ((l.drop s).take k).length = k := by rw [List.length_take, List.length_drop]; omega
  rw [filled, List.set_append_right _ _ (Nat.le_of_eq hl), hl, Nat.sub_self,
    show n - k = n - (k + 1) + 1 by omega, List.replicate_succ, List.set_cons_zero, filled,
    List.take_add_one, List.getElem?_drop, hw, Option.toList_some, List.append_assoc]
  rfl

/-- **The copy loop**, by its turns: from the zeroed `r` it ends with `r` the slice. -/
theorem copyLoop_run (τ : State C (.val .uint :: Γ)) (o : Idx Γ (.val .uint)) (b : Idx Γ (.mem bytesR))
    {d : HRef τ.H bytesR} (hb : TEnv.get b τ.env.2 = some d) {s n : Nat}
    (hs : (TEnv.get o τ.env.2 : U).1.toNat = s) (hn : τ.env.1.1.toNat = n) (h : s + n ≤ (words τ.heap d).length) :
    have hl := filled_lt (words_lt τ.heap d) h
    Stmt.runSt (head τ (filled (words τ.heap d) s n 0) (hl 0) 0) (copyLoop o b) =
      .ok (head τ (filled (words τ.heap d) s n n) (hl n) n) := by
  intro hl
  have hb256 := uint_bounds τ.env.1
  let f : Nat → Out C τ.H _ := fun k => ⟨head τ (filled (words τ.heap d) s n k) (hl k) k, List.prefix_append _ _⟩
  have hc : ∀ k, k ≤ n → Val.evalT (f k).st (.binop .lt rfl rfl
      (.simple (.local .here)) (.simple (.local (.there (.there .here))))) = .ok (decide (k < n)) := fun k hk => by
    show TRes.ofOpt (some (decide ((uintOfNat k).1 < τ.env.1.1))) = _; rw [uintOfNat_val (by omega)]
    exact congrArg Except.ok (decide_eq_decide.2 (by omega))
  let g : Nat → Out C (f 0).st.H _ := fun k => ⟨(f k).st, List.prefix_refl _⟩
  have key : Stmt.run (f 0).st (copyLoop o b) = .ok (g n) := by
    rw [copyLoop, Stmt.run_loop]
    refine TLoop.run_of_steps g n (fun k hk => ?_) ?_
    · have hw : (words τ.heap d)[s + k]? = some ((words τ.heap d)[s + k]'(by omega)) := List.getElem?_eq_getElem _
      have h1 := copy_turn τ o b hb _ (hl k) (k := k)
        (by rw [filled_length h (Nat.le_of_lt hk)]; exact hk) (by rw [hs]; exact hw)
      have h2 (V hV) : Stmt.run (head τ V hV k) (.assignLocal .here (.binop .add rfl rfl (.simple (.local .here))
          (.simple (.lit 1 rfl)))) = .ok ⟨head τ V hV (k + 1), List.prefix_refl _⟩ := by
        have e : Val.evalT (head τ V hV k) (.binop .add rfl rfl (.simple (.local .here))
            (.simple (.lit 1 rfl))) = .ok (uintOfNat (k + 1)) := by
          show TRes.ofOpt (PrimTy.ofInt? .uint ((uintOfNat k).1 + 1)) = _
          rw [ofInt?_nat (n := k + 1) (by rw [uintOfNat_val (by omega)]; omega) (by omega)]
          rfl
        show TRun.assignLocal _ _ _ = _; simp only [TRun.assignLocal, e, bind, Except.bind, pure, Except.pure]; rfl
      unfold TLoop.step; dsimp only
      rw [hc k (Nat.le_of_lt hk), decide_eq_true hk, Prog.run_cons_ok h1, Prog.run_cons_ok (h2 _ _)]
      exact congrArg Sum.inl (Out.eq_of_st (head_congr τ (filled_set hk hw) _ _ _))
    · unfold TLoop.step; dsimp only; rw [hc n (Nat.le_refl _), decide_eq_false (Nat.lt_irrefl n)]
  exact congrArg (Except.map (·.st)) key
end

def keepCall : Fml SliceCopy [] := dl!{ ∀ uint a; ∀ uint b; [ bytes memory d; keep(d, a, b); ] true }
def keepBody := call_part% 2 keepCall

/-- `keep`'s frame with the locals of the slice's view, then with its length. -/
def view (σ : Frame) (d : HRef σ.H bytesR) : State SliceCopy
    (.val .uint :: .val .uint :: .mem bytesR :: [.val .uint, .val .uint, .mem bytesR]) :=
  ((σ.push (t := .mem bytesR) (some d)).push (t := .val .uint) σ.env.2.1).push (t := .val .uint) σ.env.1
def sliced (σ : Frame) (d : HRef σ.H bytesR) (n : Nat) := (view σ d).push (t := .val .uint) (uintOfNat n)
def storedRef : SRef SliceCopy (.ref bytesR) := .ofRoot "stored" rfl

theorem keepBody_bounds (σ : Frame) {d : HRef σ.H bytesR} (hd : σ.env.2.2.1 = some d) : Prog.runSt σ keepBody =
      if σ.env.2.1.1 ≤ σ.env.1.1 ∧ σ.env.1.1 ≤ (σ.heap.lenU d).1 then Prog.runSt (view σ d)
        (.cons (.declLocal .uint (.fresh "se" 8) (some (.binop .sub rfl rfl (.simple (.local .here))
            (.simple (.local (.there .here))))))
          (.cons (.declMem bytesR (.fresh "mv" 10) (some (.newArr (.local .here) rfl)) rfl rfl)
            (.cons (.declLocal .uint (.fresh "se" 9) (some (.simple (.lit 0 rfl))))
              (.cons (copyLoop (.there .here) (.there (.there .here)))
                (.cons (.assignFromMem (.root "stored" rfl) (.var (.there .here) rfl)) .nil)))))
      else .error .revert := by
  have hd' : (MPath.var (C := SliceCopy) (Idx.there (.there .here)) rfl).mvalT σ = .ok d := by
    simp only [MPath.mvalT, show TEnv.get (Idx.there (.there .here)) σ.env = some d from hd]
  unfold keepBody
  rw [Prog.runSt_declMem_cons, hd', show ∀ {β} (f : HRef σ.H bytesR → TRes β), (Except.ok d).bind f = f d
    from fun _ => rfl]
  rw [Prog.runSt_declLocal_cons]
  show Prog.runSt ((σ.push (t := .mem bytesR) (some d)).push (t := .val .uint) σ.env.2.1) _ = _
  rw [Prog.runSt_declLocal_cons]
  show Prog.runSt (view σ d) _ = _
  by_cases h1 : σ.env.2.1.1 ≤ σ.env.1.1
  · rw [Prog.runSt_require_true (by exact congrArg (TRes.ofOpt <| some ·) (decide_eq_true h1))]
    by_cases h2 : σ.env.1.1 ≤ (σ.heap.lenU d).1
    · rw [Prog.runSt_require_true (by exact congrArg (TRes.ofOpt <| some ·) (decide_eq_true h2)), if_pos ⟨h1, h2⟩]
      rfl
    · rw [Prog.runSt_require_false (by exact congrArg (TRes.ofOpt <| some ·) (decide_eq_false h2)), if_neg (h2 ·.2)]
  · rw [Prog.runSt_require_false (by exact congrArg (TRes.ofOpt <| some ·) (decide_eq_false h1)), if_neg (h1 ·.1)]

theorem denote_some {C : Contract} {Γ : Ctx} {p : PrimTy} {σ : State C Γ} {t : Tm C Γ (.val p)}
    {v : p.Denote} (h : t.eval σ = some v) : t.denote σ = some v := Tm.denote_eval σ t v h

/-- A comparison between terms with values. -/
theorem holds_cmp {C : Contract} {Γ : Ctx} {σ : State C Γ} {a b : Tm C Γ (.val .uint)}
    {x y : U} (ha : a.denote σ = some x) (hb : b.denote σ = some y) :
    (holds σ (.eq (.app2 (.binop .le rfl) a b) (.app0 (.lit (true : Bool)))) ↔ x.1 ≤ y.1) ∧
    (holds σ (.eq (.app2 (.binop .lt rfl) a b) (.app0 (.lit (true : Bool)))) ↔ x.1 < y.1) := by
  constructor <;>
  · rw [holds_eq, CloseS.denote_binop, ha, hb]
    show some (decide _) = some true ↔ _; rw [Option.some.injEq, decide_eq_true_iff]

/-- `requires`: the two checks that solc makes on the slice. -/
def req : Fml SliceCopy [.val .uint, .val .uint, .mem bytesR] :=
  cdlIn![uint[] memory data, uint startIndex, uint endIndex]{ startIndex <= endIndex ∧ endIndex <= data.length }

/-- `requires` also excludes an unset `data`, whose length has no value. -/
theorem holds_req (σ) : holds σ req ↔
    ∃ d, σ.env.2.2.1 = some d ∧ σ.env.2.1.1 ≤ σ.env.1.1 ∧ σ.env.1.1 ≤ (σ.heap.lenU d).1 := by
  obtain ⟨st, H, hp, ⟨e, s, dd, u⟩, nt, sb, tx⟩ := σ
  cases dd with
  | none =>
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => nomatch h⟩
    have h := h.2
    change Tm.denote _ _ = _ at h
    rw [CloseS.denote_binop] at h; exact nomatch h
  | some d =>
    exact ((and_congr (holds_cmp rfl rfl).1 (holds_cmp rfl (denote_some (v := hp.lenU d)
      (by exact Grown.lenId_ref (H := H) ⟨List.prefix_refl H, hp, ()⟩ d))).1).trans
      ⟨fun h => ⟨d, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩)

/-- `stored[j]`. -/
def storedAt (j : U) : SRef SliceCopy (.prim .uint) := storedRef.index (.arr .dyn) j

/-- **What a returning run leaves**: the length, the slice's bytes, `0` below the old length, the rest unchanged. -/
theorem keep_stores (σ : Frame) {d : HRef σ.H bytesR}
    (hd : σ.env.2.2.1 = some d) (h1 : σ.env.2.1.1 ≤ σ.env.1.1) (h2 : σ.env.1.1 ≤ (σ.heap.lenU d).1) :
    ∃ (W : List U) (hW : W.length < 2 ^ 256) (st : Storage SliceCopy) (n : Nat) (L L₀ : U),
      Prog.runSt σ keepBody = .ok ((head (sliced σ d n) W hW n).withStorage st) ∧
      st.len storedRef = some L ∧ L.1 = σ.env.1.1 - σ.env.2.1.1 ∧ σ.storage.len storedRef = some L₀ ∧ ∀ j : U,
        (j.1 < σ.env.1.1 - σ.env.2.1.1 → ∃ w, (words σ.heap d)[σ.env.2.1.1.toNat + j.1.toNat]? = some w ∧
          st.find (storedAt j) = some (.prim w)) ∧
        (σ.env.1.1 - σ.env.2.1.1 ≤ j.1 → j.1 < L₀.1 → st.find (storedAt j) = some (.prim (PrimTy.dflt .uint))) ∧
        (σ.env.1.1 - σ.env.2.1.1 ≤ j.1 → L₀.1 ≤ j.1 → st.find (storedAt j) = σ.storage.find (storedAt j)) := by
  have hs := uint_bounds σ.env.2.1; have he := uint_bounds σ.env.1
  have h2' : σ.env.1.1 ≤ ((words σ.heap d).length : Int) := h2
  let n := (σ.env.1.1 - σ.env.2.1.1).toNat
  have hn : ((n : Nat) : Int) = σ.env.1.1 - σ.env.2.1.1 := by omega
  have hN : (uintOfNat n).1.toNat = n := by rw [uintOfNat_val (by omega)]; omega
  have hle : σ.env.2.1.1.toNat + n ≤ (words σ.heap d).length := by omega
  have hloop : Stmt.runSt (head (sliced σ d n) (filled (words σ.heap d) σ.env.2.1.1.toNat n 0)
      (filled_lt (words_lt σ.heap d) hle 0) 0) (copyLoop (.there .here) (.there (.there .here))) =
        .ok (head (sliced σ d n) (filled (words σ.heap d) σ.env.2.1.1.toNat n n)
          (filled_lt (words_lt σ.heap d) hle n) n) :=
    copyLoop_run (sliced σ d n) (.there .here) (.there (.there .here)) (d := d) rfl rfl hN hle
  have hlen := filled_length hle (Nat.le_refl n); have hW := filled_lt (words_lt σ.heap d) hle n
  obtain ⟨st, hst⟩ : ∃ st, σ.storage.write storedRef (MVal.copyMToSt (T := .ref bytesR)
    (σ.heap.alloc (wordsObj σ.H _ hW)).1 (σ.heap.alloc (wordsObj σ.H _ hW)).2) = some st := ⟨_, rfl⟩
  obtain ⟨L₀, h0, hL, hj⟩ := save_reads hst
  have hw : words (σ.heap.alloc (wordsObj σ.H _ hW)).1 (σ.heap.alloc (wordsObj σ.H _ hW)).2 =
      filled (words σ.heap d) σ.env.2.1.1.toNat n n := by
    unfold words; rw [Heap.get_alloc]; simp only [MObj.elems_dyn, MObj.wk]; exact List.map_id _
  have hL' : ((σ.heap.alloc (wordsObj σ.H _ hW)).1.lenU (σ.heap.alloc (wordsObj σ.H _ hW)).2).1 =
      σ.env.1.1 - σ.env.2.1.1 := by show ((words _ _).length : Int) = _; rw [hw, hlen, hn]
  refine ⟨_, hW, st, n, _, L₀, ?_, hL, hL', h0, fun j => ?_⟩
  · have hsub : Val.evalT (view σ d) (.binop .sub rfl rfl (.simple (.local .here))
          (.simple (.local (.there .here)))) = .ok (uintOfNat n) := by
      show TRes.ofOpt (PrimTy.ofInt? .uint (σ.env.1.1 - σ.env.2.1.1)) = _; rw [ofInt?_nat hn.symm (by omega)]; rfl
    rw [keepBody_bounds σ hd, if_pos ⟨h1, h2⟩, Prog.runSt_declLocal_cons, hsub]
    show Prog.runSt (sliced σ d n) _ = _; rw [Prog.runSt_cons, runSt_newBytes]
    show Prog.runSt _ _ = _; rw [Prog.runSt_declLocal_cons]
    show Prog.runSt (((sliced σ d n).allocPush (zerosObj σ.H (uintOfNat n).1.toNat _)).push (t := .val .uint) (uintOfNat 0)) _ = _
    rw [show (((sliced σ d n).allocPush (zerosObj σ.H (uintOfNat n).1.toNat _)).push (t := .val .uint)
      (uintOfNat 0)) = _ from head_zeros (sliced σ d n) (words σ.heap d) σ.env.2.1.1.toNat hN _
        (filled_lt (words_lt σ.heap d) hle 0), Prog.runSt_cons, hloop]
    show Prog.runSt _ _ = _; rw [Prog.runSt_single]
    show Except.map _ (TRun.assignFromMem _ _ _) = _
    have hg : TEnv.get (.there .here) (head (sliced σ d n) (filled (words σ.heap d) σ.env.2.1.1.toNat n n) hW n).env =
        (some (σ.heap.alloc (wordsObj σ.H _ hW)).2 : Option (HRef _ bytesR)) := rfl
    have hst' : (head (sliced σ d n) _ hW n).storage.write storedRef (MVal.copyMToSt (T := .ref bytesR)
        (head (sliced σ d n) _ hW n).heap (σ.heap.alloc (wordsObj σ.H _ hW)).2) = some st := hst
    simp only [TRun.assignFromMem, MPath.mvalT, hg, bind, Except.bind, pure, Except.pure, Loc.resolveT]
    rw [show SRef.ofRoot "stored" _ = storedRef from rfl, hst']; rfl
  have h := hj j; rw [hL'] at h
  have hb := uint_bounds j
  refine ⟨fun hlt => ?_, fun hge hlt => h.trans ((if_neg (Int.not_lt.2 hge)).trans (if_pos hlt)),
    fun hge hge' => h.trans ((if_neg (Int.not_lt.2 hge)).trans (if_neg (Int.not_lt.2 hge')))⟩
  · obtain ⟨w, hx⟩ : ∃ w, (filled (words σ.heap d) σ.env.2.1.1.toNat n n)[j.1.toNat]? = some w :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine ⟨w, ?_, h.trans ((if_pos hlt).trans ?_)⟩
    · rw [← hx, filled, Nat.sub_self, List.replicate_zero, List.append_nil, List.getElem?_take, if_pos (by omega), List.getElem?_drop]
    · show Option.map _ (words _ _)[j.1.toNat]? = _; rw [hw, hx]; rfl

theorem sub_len {e s L : U} (h : L.1 = e.1 - s.1) : PrimTy.ofInt? .uint (e.1 - s.1) = some L := by
  rw [← h]; simp only [PrimTy.ofInt?]; rw [dif_pos L.2]; rfl

/-- The ensures: the stored length and bytes. -/
def ens : Fml SliceCopy [.oldNet, .old, .val .uint, .val .uint, .mem bytesR] :=
  cdlIn![uint[] memory data, uint startIndex, uint endIndex, old, oldNet]{
    find(storage, stored.length) = endIndex - startIndex ∧
    (∀ uint j; (j < endIndex - startIndex → find(storage, stored[j]) = data[startIndex + j])) }

/-- In the place of the frame clause: bytes of an earlier longer value read `0`. -/
def cleared : Fml SliceCopy [.oldNet, .old, .val .uint, .val .uint, .mem bytesR] :=
  cdlIn![uint[] memory data, uint startIndex, uint endIndex, old, oldNet]{
    (∀ uint j; (endIndex - startIndex <= j → (j < find(old, stored.length) → find(storage, stored[j]) = 0))) }
theorem holds_ens {st : Storage SliceCopy} {H : HTy} {hp : Heap H} {nt : LTy.oldNet.TDenote SliceCopy H}
    {ol : Storage SliceCopy} {e s : U} {d : HRef H bytesR} {net sb tx} {L L₀ : U} (hL : st.len storedRef = some L)
    (hL' : L.1 = e.1 - s.1) (h0 : ol.len storedRef = some L₀) (hj : ∀ j : U,
      (j.1 < e.1 - s.1 → ∃ w, (words hp d)[s.1.toNat + j.1.toNat]? = some w ∧ st.find (storedAt j) = some (.prim w)) ∧
      (e.1 - s.1 ≤ j.1 → j.1 < L₀.1 → st.find (storedAt j) = some (.prim (PrimTy.dflt .uint)))) :
    holds (⟨st, H, hp, (nt, ol, e, s, some d, ()), net, sb, tx⟩ :
      State SliceCopy [.oldNet, .old, .val .uint, .val .uint, .mem bytesR]) (.and ens cleared) := by
  have be := uint_bounds e; have bs := uint_bounds s
  have hsub := sub_len hL'
  have hr : ∀ {j w}, st.find (storedAt j) = some (.prim w) →
      some (st.obs.word (.ref (storedAt j))) = some w := fun h => by rw [Decide.obs_word_ref_find, h]; rfl
  refine ⟨⟨?_, fun j hlt => ?_⟩, fun j hge hlt => ?_⟩
  · exact (denote_some (by show st.len storedRef = _; exact hL)).trans hsub.symm
  · have bj := uint_bounds j
    obtain ⟨w, hw, hf⟩ := (hj j).1 (hL' ▸ (holds_cmp (y := L) rfl (by exact hsub)).2.1 hlt)
    have hx := (List.getElem?_eq_some_iff.1 hw).1
    have hx' := words_lt hp d
    have ha : PrimTy.ofInt? .uint (s.1 + j.1) = some (uintOfNat (s.1.toNat + j.1.toNat)) := ofInt?_nat (by omega) (by omega)
    refine (hr hf).trans (denote_some (v := w) ?_).symm
    show Option.bind (Option.bind (PrimTy.ofInt? .uint (s.1 + j.1)) _) _ = _; rw [ha]
    show Grown.readT (H := H) (T := .prim .uint) ⟨List.prefix_refl H, hp, ()⟩ (.index d.id .dyn _) = _
    simp only [Grown.readT, MAddrT.resolve, HRef.ofId?_self, Option.map_some, bind, Option.bind]
    show (words hp d)[_]? = _; rw [uintOfNat_val (by omega)]; exact hw
  · exact hr ((hj j).2 (hL' ▸ (holds_cmp (x := L) (by exact hsub) rfl).1.1 hge)
      ((holds_cmp (y := L₀) rfl (denote_some (by show ol.len storedRef = _; exact h0))).2.1 hlt))

theorem run_drop (σ : Frame) {r} (h : Prog.runSt σ keepBody = r) :
    (Prog.run σ keepBody).map (fun o => o.st.drop keepBody.ext) = r.map (State.drop keepBody.ext) := by
  subst h
  show _ = Except.map _ (Except.map _ (Prog.run σ keepBody))
  cases Prog.run σ keepBody <;> rfl

/-- Outside `requires`, an unset `data` included, `keep` reverts. -/
theorem keep_reverts (σ : Frame) (h : ¬ holds σ req) : Prog.runSt σ keepBody = .error .revert := by
  rw [holds_req] at h
  cases hd : σ.env.2.2.1 with
  | none =>
    unfold keepBody
    rw [Prog.runSt_declMem_cons, show (MPath.var (C := SliceCopy) (Idx.there (.there .here)) rfl).mvalT σ =
      .error .revert by
        have hg : TEnv.get (Idx.there (.there .here)) σ.env = (none : Option (HRef σ.H bytesR)) := hd
        simp only [MPath.mvalT, hg]]
    rfl
  | some d => rw [keepBody_bounds σ hd, if_neg fun h' => h ⟨d, hd, h'⟩]

/-- **Total specification** of `keep`, `data` named by its memory parameter. -/
theorem keep_total {Γ : Ctx} : TotalSpec (CallRet.rets (Γ := Γ) RetBinders.nil) keepBody req ens cleared := by
  constructor
  · intro σ hq
    obtain ⟨st₀, H, hp, ⟨e, s, _ | d, u⟩, nt, sb, tx⟩ := σ <;> obtain ⟨_, h, h1, h2⟩ := (holds_req _).1 hq
    all_goals cases h
    obtain ⟨W, hW, st, n, L, L₀, hr, hL, hL', h0, hj⟩ := keep_stores _ rfl h1 h2
    refine Eq.mpr (congrArg (Modality.diamond.afterRunTR _) (run_drop _ hr)) ⟨holds_ens
      (d := d.wk (List.prefix_append _ _)) hL hL' h0 fun j => ⟨fun h => ?_, (hj j).2.1⟩, nofun⟩
    obtain ⟨w, hw, hf⟩ := (hj j).1 h
    exact ⟨w, (congrArg (·[_]?) (words_alloc hp d _)).trans hw, hf⟩
  · intro σ hq
    have h := run_drop σ (keep_reverts σ hq)
    show ∃ e, Prog.run σ keepBody = _ ∧ _
    cases hx : Prog.run σ keepBody <;> rw [hx] at h <;> cases h; exact ⟨_, rfl, .inl rfl⟩

/-- The call of `keep` runs its body and gives the caller its locals back. -/
theorem call_run {Γ : Ctx} {τ : State SliceCopy Γ} {args : Args SliceCopy Γ [.val .uint, .val .uint, .mem bytesR]}
    {a} (ha : args.evalT τ = .ok a) : Stmt.runSt τ (.call "keep" args (.rets .nil) keepBody) =
      (Prog.run (τ.withEnv a) keepBody).map fun o => o.st.withEnv (TEnv.wk o.ext Γ τ.env) := by
  show Except.map _ (TRun.call args _ _ _ _) = _; rw [TRun.call_eq, ha]
  show Except.map _ (TRun.callFrom _ _ _ _ _) = _; unfold TRun.callFrom
  show Except.map _ (Except.bind (Prog.run (τ.withEnv a) keepBody) _) = _
  cases Prog.run (τ.withEnv a) keepBody <;> rfl

theorem box_alias {Γ Γ₁ Γ₀ : Ctx} {σ : State SliceCopy Γ} {x : Var} {i : Idx Γ (.mem bytesR)} {h h₁ h₂}
    {P : Prog SliceCopy _ Γ₁} {κ : Frames SliceCopy Γ₁ Γ₀} {φ} (H : ∀ d : HRef σ.H bytesR, TEnv.get i σ.env = some d →
      holds (σ.push (t := .mem bytesR) (some d)) (.modal .box P κ φ)) :
    holds σ (.modal .box (.cons (.declMem bytesR x (some (.alias (.var i h))) h₁ h₂) P) κ φ) := by
  rw [holds_modal_iff, Prog.runSt_declMem_cons]
  cases hd : (TEnv.get i σ.env : Option (HRef σ.H bytesR)) with
  | none => rw [show (MPath.var i h).mvalT σ = .error .revert by simp only [MPath.mvalT, hd]]; exact ⟨trivial, nofun⟩
  | some d => rw [show (MPath.var i h).mvalT σ = .ok d by simp only [MPath.mvalT, hd]]; exact (holds_modal_iff ..).1 (H d hd)
theorem box_local {Γ Γ₁ Γ₀ : Ctx} {σ : State SliceCopy Γ} {x : Var} {i : Idx Γ (.val .uint)}
    {P : Prog SliceCopy _ Γ₁} {κ : Frames SliceCopy Γ₁ Γ₀} {φ}
    (H : holds (σ.push (t := .val .uint) (TEnv.get i σ.env)) (.modal .box P κ φ)) :
    holds σ (.modal .box (.cons (.declLocal .uint x (some (.simple (.local i)))) P) κ φ) := by
  rw [holds_modal_iff, Prog.runSt_declLocal_cons]; exact (holds_modal_iff ..).1 H

/-- The call at the end of a box: it may assume the length that a returning run stores. -/
theorem box_keep {Γ : Ctx} {τ : State SliceCopy Γ} {args : Args SliceCopy Γ [.val .uint, .val .uint, .mem bytesR]}
    {φ} {a} (ha : args.evalT τ = .ok a)
    (H : ∀ {Δ} (o : Out SliceCopy τ.H Δ) L, o.st.storage.len storedRef = some L → L.1 = a.1.1 - a.2.1.1 →
      holds (o.st.withEnv (TEnv.wk o.ext Γ τ.env)) φ) :
    holds τ (.modal .box (.cons (.call "keep" args (.rets .nil) keepBody) .nil) .nil φ) := by
  rw [holds_modal_iff, Prog.runSt_single, call_run ha]
  by_cases hq : holds (τ.withEnv a) req
  · obtain ⟨d, hd, h1, h2⟩ := (holds_req _).1 hq
    obtain ⟨W, hW, st, n, L, -, hr, hL, hL', -⟩ := keep_stores _ hd h1 h2
    have h := run_drop _ hr
    cases hx : Prog.run (τ.withEnv a) keepBody <;> rw [hx] at h
    · cases h
    · exact ⟨H _ L ((congrArg (·.storage.len storedRef) (Except.ok.inj h)).trans hL) hL', nofun⟩
  · have h := run_drop _ (keep_reverts _ hq)
    cases hx : Prog.run (τ.withEnv a) keepBody <;> rw [hx] at h <;> cases h; exact ⟨trivial, nofun⟩

/-- The port's obligation is valid: the call returns only with `stored.length == endIndex - startIndex`. -/
theorem keepTarget_valid : ⊨ᶠ keepTarget := by
  unfold keepTarget
  intro σ dd s e _
  refine box_alias fun d hd => box_local (box_local ?_)
  refine box_keep (a := (e, s, some d, ())) rfl fun {_} o L hL hL' => ?_
  exact (denote_some (by show o.st.storage.len storedRef = _; exact hL)).trans (sub_len (e := e) (s := s) hL').symm

/-! ## Runs -/

/-- **When `keep` returns**: exactly within the bounds; elsewhere it reverts. -/
theorem keep_returns_iff (σ : Frame) {d : HRef σ.H bytesR} (hd : σ.env.2.2.1 = some d) :
    ((∃ τ, Prog.runSt σ keepBody = .ok τ) ↔ σ.env.2.1.1 ≤ σ.env.1.1 ∧ σ.env.1.1 ≤ (σ.heap.lenU d).1) ∧
    (¬ (σ.env.2.1.1 ≤ σ.env.1.1 ∧ σ.env.1.1 ≤ (σ.heap.lenU d).1) → Prog.runSt σ keepBody = .error .revert) := by
  have hr (h) := (keepBody_bounds σ hd).trans (if_neg h)
  exact ⟨⟨fun ⟨τ, h⟩ => Classical.byContradiction fun hn => (nomatch (hr hn).symm.trans h),
    fun h => (have ⟨_, _, _, _, _, _, h, _⟩ := keep_stores σ hd h.1 h.2; ⟨_, h⟩)⟩, hr⟩

/-- The frame of `keep([7, 8, 9], s, e)` on the initial storage. -/
def three (s e : U) : Frame :=
  let p := (State.init SliceCopy).alloc (wordsObj [] [uintOfNat 7, uintOfNat 8, uintOfNat 9] (by decide))
  p.1.withEnv (Γ := []) (e, s, some p.2, ())

/-- **Control**: the empty slice `keep([7, 8, 9], 3, 3)` returns and stores no byte. -/
theorem three_empty : ∃ τ, Prog.runSt (three (uintOfNat 3) (uintOfNat 3)) keepBody = .ok τ ∧
    τ.storage.len storedRef = some (uintOfNat 0) := by
  obtain ⟨W, hW, st, n, L, -, hr, hL, hL', -⟩ := keep_stores (three (uintOfNat 3) (uintOfNat 3))
    rfl (by decide +kernel) (by decide +kernel)
  exact ⟨_, hr, hL.trans (congrArg some (Subtype.ext hL'))⟩

/-- **Control**: `keep([7, 8, 9], 3, 4)`, `endIndex` one past the end, reverts. -/
theorem three_past_end : Prog.runSt (three (uintOfNat 3) (uintOfNat 4)) keepBody = .error .revert :=
  (keep_returns_iff _ rfl).2 (by decide +kernel)

-- Every law, specification and control rests on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``save_reads, ``keep_returns_iff, ``keep_stores, ``keep_total, ``keepTarget_valid,
      ``three_empty, ``three_past_end] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.SliceCopy
