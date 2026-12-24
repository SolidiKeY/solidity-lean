import Solidity.Examples.Benchmark.Bytes.SliceCopy
import Solidity.Examples.TotalSpecs.Support
import Solidity.Semantics.AllocBytes
import Solidity.Semantics.RunAccel
import Solidity.Typing.Constructibility
import Solidity.Theory.Typed.Leaves
namespace Solidity.Examples.TotalSpecs.SliceCopy
open Solidity.Examples.Benchmark.Bytes.SliceCopy
open Solidity.Examples.TotalSpecs.Support
open scoped Scoped
local instance : InContract := ⟨SliceCopy⟩

section Saved
variable {C : Contract} {H : HTy} {P : PrimTy}

/-- **The storage law.** -/
theorem save_reads {st st' : Storage C} {r : SRef C (.ref (.array (.prim P)))} {hp : Heap H}
    {m : HRef H (.array (.prim P))}
    (h : st.write r (MVal.copyMToSt hp (T := .ref (.array (.prim P))) m) = some st') :
    ∃ n₀, st.len r = some n₀ ∧ st'.len r = some (hp.lenU m) ∧
      ∀ i : PrimTy.uint.Denote, st'.find (r.index (.arr .dyn) i) =
        if i.1 < (hp.lenU m).1 then (hp.index m .dyn i).map fun w => SVal.prim (p := P) w
        else if i.1 < n₀.1 then some (.prim (PrimTy.dflt P))
        else st.find (r.index (.arr .dyn) i) := by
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
    rw [SVal.overlay_array] at hs
    rw [SVal.view_array] at hl
    dsimp only at hl
    subst hl
    refine ⟨lenU m₀ h₀, ?_, ?_, fun i => ?_⟩
    · simp only [Storage.len, hf]; rfl
    · simp only [Storage.len, hs]; rfl
    · have hb := uint_bounds i
      specialize hi i
      rw [SVal.findM_at'] at hi
      have hr : r.index (.arr .dyn) i = r.append (.at i .nil) := by
        rw [SRef.index, Path.index_dyn]
      rw [hr, Storage.find_append, Storage.find_append, hs, hf, Option.bind_some, Option.bind_some, SVal.find_eq_findM, SVal.find_eq_findM, SVal.findM_at',
        SVal.findM_at']
      show _ = if i.1 < ((hp.len m .dyn : Nat) : Int) then _ else if i.1 < (m₀ : Int) then _ else _
      have hlo : (SVec.overlayOn (oel.toList ++ osh.toList) nel).toList.length = hp.len m .dyn :=
        SVec.length_toList _
      by_cases h1 : i.1 < ((hp.len m .dyn : Nat) : Int)
      · rw [if_pos h1, List.getElem?_append_left (by omega), SVec.getElem?_overlayOn]
        rw [List.getElem?_append_left (by rw [SVec.length_toList]; omega)] at hi
        have hv (a b : Option (SVal (.prim P))) : SVal.overlayOpt a b = b := by
          cases b with
          | none => exact SVal.overlayOpt_none a
          | some b => cases a <;> cases b <;> simp [SVal.overlayOpt, SVal.strip_prim, SVal.overlay_prim']
        rw [hv, hi, Heap.index]
        cases (MObj.elems ArrTy.dyn (hp.get m))[i.val.toNat]? with
        | none => rfl
        | some w => exact congrArg (Option.bind · _) (congrArg some (MVal.copyMToSt_prim hp w))
      · rw [if_neg h1, List.getElem?_append_right (by omega), hlo, SList.toList_ofList]
        by_cases h2 : i.1 < (m₀ : Int)
        · have := shadow_getElem?_lt SVal.defaultOf oel.toList osh.toList (n := hp.len m .dyn) (i := i.1.toNat) (by omega) (by rw [SVec.length_toList]; omega)
          rw [SVec.length_toList] at this
          rw [if_pos h2, this]
          rw [List.getElem?_eq_getElem (by rw [SVec.length_toList]; omega)]
          simp only [Option.map_some, Option.bind_some, SVal.defaultOf_prim', SVal.findM_nil']
        · have := shadow_getElem?_ge SVal.defaultOf oel.toList osh.toList (n := hp.len m .dyn) (i := i.1.toNat) (by omega) (by rw [SVec.length_toList]; omega)
          rw [SVec.length_toList] at this
          rw [if_neg h2, this]

end Saved

section Loop
variable {C : Contract} {Γ : Ctx}

/-- `new bytes(n)` at any length `n`: a fresh object of `n` zero words. -/
theorem runSt_newBytes (σ : State C Γ) (x : Var) (n : Simple C Γ .uint) :
    Stmt.runSt σ (.declMem bytesR x (some (.newArr n rfl)) rfl rfl) =
      .ok (σ.allocPush (zerosObj σ.H (n.evalT σ).1.toNat (by have := uint_bounds (n.evalT σ); omega))) := by
  have h : TRun.declMem bytesR (some (.newArr n rfl)) rfl σ = .ok ⟨σ.allocPush (zerosObj σ.H (n.evalT σ).1.toNat
      (by have := uint_bounds (n.evalT σ); omega)), List.prefix_append _ _⟩ := by
    simp only [TRun.declMem, MRhs.evalT, State.copyStToMG, State.grow, newArrT, bind, Except.bind,
      pure, Except.pure]
    with_unfolding_all exact State.adopt_push_alloc σ _ _ (SVal.copyStToM_zeros σ.heap _ _ _ _) _ _
  exact congrArg (Except.map (·.st)) h

/-- The words of a `bytes` object. -/
def words {H : HTy} (hp : Heap H) (d : HRef H bytesR) : List PrimTy.uint.Denote :=
  MObj.elems .dyn (hp.get d)

theorem words_lt {H : HTy} (hp : Heap H) (d : HRef H bytesR) : (words hp d).length < 2 ^ 256 :=
  hp.len_dyn_lt d

theorem words_alloc {H : HTy} (hp : Heap H) (d : HRef H bytesR) {R : RefTy} (o : MObj H R) :
    words (hp.alloc o).1 (d.wk (List.prefix_append _ _)) = words hp d := by
  unfold words
  rw [Heap.keeps_alloc]
  simp only [MObj.elems_dyn, MObj.wk]
  exact List.map_id _

/-- An unsigned result in range. -/
theorem ofInt?_nat {z : Int} {n : Nat} (hz : z = n) (h : n < 2 ^ 256) :
    PrimTy.ofInt? .uint z = some (uintOfNat n) := by
  subst hz
  simp only [PrimTy.ofInt?, dif_pos (lenU_inRange h), uintOfNat_eq_lenU h, lenU]

theorem add_nat (x : PrimTy.uint.Denote) {k : Nat} (h : x.1.toNat + k < 2 ^ 256) :
    BinOp.add.evalT (p := .uint) rfl x (uintOfNat k) = some (uintOfNat (x.1.toNat + k)) := by
  have := uint_bounds x
  exact ofInt?_nat (by rw [uintOfNat_val (by omega)]; omega) h

/-- `while (j < L) { r[j] = b[o + j]; j = j + 1; }`, below `j`, `r` and `L`. -/
def copyLoop (o : Idx Γ (.val .uint)) (b : Idx Γ (.mem bytesR)) :
    Stmt C (.val .uint :: .mem bytesR :: .val .uint :: Γ) (.val .uint :: .mem bytesR :: .val .uint :: Γ) :=
  .loop .auto (.binop .lt rfl rfl (.simple (.local .here)) (.simple (.local (.there (.there .here)))))
    (.cons (.assignMem (.index .dyn (.var (.there .here) rfl) (.simple (.local .here)))
      (.val (.readMem (.index .dyn (.var (.there (.there (.there b))) rfl)
        (.binop .add rfl rfl (.simple (.local (.there (.there (.there o))))) (.simple (.local .here)))))))
    (.cons (.assignLocal .here (.binop .add rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl)))) .nil))

/-- The head of the loop with `r` holding `W` and `j = k`. -/
def head (τ : State C (.val .uint :: Γ)) (W : List PrimTy.uint.Denote) (hW : W.length < 2 ^ 256)
    (k : Nat) : State C (.val .uint :: .mem bytesR :: .val .uint :: Γ) :=
  (τ.allocPush (wordsObj τ.H W hW)).push (t := .val .uint) (uintOfNat k)

/-- The words written after `k` turns: the first `k` of the slice, zeros after. -/
def filled (l : List PrimTy.uint.Denote) (s n k : Nat) : List PrimTy.uint.Denote :=
  (l.drop s).take k ++ List.replicate (n - k) (PrimTy.dflt .uint)

theorem head_congr (τ : State C (.val .uint :: Γ)) {V W : List PrimTy.uint.Denote} (e : V = W)
    (hV hW k) : head τ V hV k = head τ W hW k := by subst e; rfl

theorem head_zeros (τ : State C (.val .uint :: Γ)) (l : List PrimTy.uint.Denote) (s : Nat) {m n : Nat}
    (e : m = n) (hm hW) : (τ.allocPush (zerosObj τ.H m hm)).push (t := .val .uint) (uintOfNat 0) =
      head τ (filled l s n 0) hW 0 := by subst e; rfl

theorem copy_turn (τ : State C (.val .uint :: Γ)) (o : Idx Γ (.val .uint)) (b : Idx Γ (.mem bytesR))
    {d : HRef τ.H bytesR} (hb : TEnv.get b τ.env.2 = some d) (W hW) {k : Nat} (hk : k < W.length)
    {w : PrimTy.uint.Denote}
    (hw : (words τ.heap d)[(TEnv.get o τ.env.2 : PrimTy.uint.Denote).1.toNat + k]? = some w) :
    Stmt.run (head τ W hW k) (.assignMem (.index .dyn (.var (.there .here) rfl) (.simple (.local .here)))
      (.val (.readMem (.index .dyn (.var (.there (.there (.there b))) rfl)
        (.binop .add rfl rfl (.simple (.local (.there (.there (.there o))))) (.simple (.local .here))))))) = .ok ⟨head τ (W.set k w) (by rw [List.length_set]; exact hW) k, List.prefix_refl _⟩ := by
  have hg : TEnv.get (.there .here) (head τ W hW k).env =
      (some (τ.alloc (wordsObj τ.H W hW)).2 : Option (HRef _ bytesR)) := rfl
  have hj : (TEnv.get .here (head τ W hW k).env : PrimTy.uint.Denote) = uintOfNat k := rfl
  have hs : (TEnv.get (.there (.there (.there o))) (head τ W hW k).env : PrimTy.uint.Denote) =
      TEnv.get o τ.env.2 := TEnv.get_wk _ o τ.env.2
  have hd : (TEnv.get (.there (.there (.there b))) (head τ W hW k).env : Option (HRef _ bytesR)) =
      some (d.wk (List.prefix_append _ _)) := (TEnv.get_wk _ b τ.env.2).trans (by rw [hb]; rfl)
  show TRun.assignMem _ _ _ = _
  simp only [TRun.assignMem, MSrc.mvalT, Val.evalT, MLoc.addrT, MPath.mvalT, Simple.evalT, hg, hj, hs, hd,
    bind, Except.bind, pure, Except.pure]
  have hlt : (TEnv.get o τ.env.2 : PrimTy.uint.Denote).1.toNat + k < 2 ^ 256 :=
    Nat.lt_trans (List.getElem?_eq_some_iff.1 hw).1 (Heap.len_dyn_lt τ.heap d)
  have hr : (head τ W hW k).heap.readAddr (.index (d.wk (List.prefix_append _ _)) .dyn
      (uintOfNat ((TEnv.get o τ.env.2 : PrimTy.uint.Denote).1.toNat + k))) = some w := by
    show (words (τ.heap.alloc _).1 _)[_]? = _
    rw [words_alloc, uintOfNat_val hlt]
    exact hw
  have hwr : (head τ W hW k).heap.writeAddr (.index (τ.alloc (wordsObj τ.H W hW)).2 .dyn
      (uintOfNat k)) w = some (τ.heap.alloc (wordsObj τ.H (W.set k w)
        (by rw [List.length_set]; exact hW))).1 := by
    show (if _ < (MObj.elems .dyn ((τ.allocPush _).heap.get _)).length then some ((τ.allocPush _).heap.set _
      (MObj.setElem .dyn ((τ.allocPush _).heap.get _) _ _)) else none) = _
    rw [State.allocPush_get, MObj.wk_bytes_len, uintOfNat_val (by omega), if_pos (by exact hk),
      MObj.setElem_wk_bytes, State.allocPush_set]
    simp only [MObj.setElem_dyn]; rfl
  have ha : BinOp.add.shortT (TEnv.get o τ.env.2 : PrimTy.uint.Denote) = none := rfl
  simp only [ha, add_nat _ hlt, TRes.ofOpt, hr, hwr]
  rfl

theorem filled_length {l : List PrimTy.uint.Denote} {s n k : Nat} (h : s + n ≤ l.length) (hk : k ≤ n) :
    (filled l s n k).length = n := by
  simp only [filled, List.length_append, List.length_take, List.length_drop, List.length_replicate]
  omega

theorem filled_lt {l : List PrimTy.uint.Denote} {s n : Nat} (hl : l.length < 2 ^ 256)
    (h : s + n ≤ l.length) (k : Nat) : (filled l s n k).length < 2 ^ 256 := by
  simp only [filled, List.length_append, List.length_take, List.length_drop, List.length_replicate]
  omega

theorem filled_set {l : List PrimTy.uint.Denote} {s n k : Nat} (hk : k < n)
    {w : PrimTy.uint.Denote} (hw : l[s + k]? = some w) :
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
    (hs : (TEnv.get o τ.env.2 : PrimTy.uint.Denote).1.toNat = s) (hn : τ.env.1.1.toNat = n)
    (h : s + n ≤ (words τ.heap d).length) :
    have hl := filled_lt (words_lt τ.heap d) h
    Stmt.runSt (head τ (filled (words τ.heap d) s n 0) (hl 0) 0) (copyLoop o b) =
      .ok (head τ (filled (words τ.heap d) s n n) (hl n) n) := by
  intro hl
  have hb256 := uint_bounds τ.env.1
  let f : Nat → Out C τ.H _ := fun k => ⟨head τ (filled (words τ.heap d) s n k) (hl k) k, List.prefix_append _ _⟩
  have hc : ∀ k, k ≤ n → Val.evalT (f k).st (.binop .lt rfl rfl
      (.simple (.local .here)) (.simple (.local (.there (.there .here))))) = .ok (decide (k < n)) := fun k hk => by
    show TRes.ofOpt (some (decide ((uintOfNat k).1 < τ.env.1.1))) = _
    rw [uintOfNat_val (by omega)]
    exact congrArg Except.ok (decide_eq_decide.2 (by omega))
  let g : Nat → Out C (f 0).st.H _ := fun k => ⟨(f k).st, List.prefix_refl _⟩
  have key : Stmt.run (f 0).st (copyLoop o b) = .ok (g n) := by
    rw [copyLoop, Stmt.run_loop]
    refine TLoop.run_of_steps g n (fun k hk => ?_) ?_
    · have hw : (words τ.heap d)[s + k]? = some ((words τ.heap d)[s + k]'(by omega)) :=
        List.getElem?_eq_getElem _
      have h1 := copy_turn τ o b hb _ (hl k) (k := k)
        (by rw [filled_length h (Nat.le_of_lt hk)]; exact hk) (by rw [hs]; exact hw)
      have h2 : ∀ V hV, Stmt.run (head τ V hV k) (.assignLocal .here (.binop .add rfl rfl
          (.simple (.local .here)) (.simple (.lit 1 rfl)))) =
          .ok ⟨head τ V hV (k + 1), List.prefix_refl _⟩ := fun V hV => by
        have e : Val.evalT (head τ V hV k) (.binop .add rfl rfl (.simple (.local .here))
            (.simple (.lit 1 rfl))) = .ok (uintOfNat (k + 1)) := by
          show TRes.ofOpt (PrimTy.ofInt? .uint ((uintOfNat k).1 + 1)) = _
          rw [ofInt?_nat (n := k + 1) (by rw [uintOfNat_val (by omega)]; omega) (by omega)]
          rfl
        show TRun.assignLocal _ _ _ = _
        simp only [TRun.assignLocal, e, bind, Except.bind, pure, Except.pure]
        rfl
      unfold TLoop.step
      dsimp only
      rw [hc k (Nat.le_of_lt hk), decide_eq_true hk, Prog.run_cons_ok h1, Prog.run_cons_ok (h2 _ _)]
      exact congrArg Sum.inl (Out.eq_of_st (head_congr τ (filled_set hk hw) _ _ _))
    · unfold TLoop.step
      dsimp only
      rw [hc n (Nat.le_refl _), decide_eq_false (Nat.lt_irrefl n)]
  exact congrArg (Except.map (·.st)) key

end Loop

def keepCall : Fml SliceCopy [] :=
  dl!{ ∀ uint a; ∀ uint b; [ bytes memory d; keep(d, a, b); ] true }

def keepBody := call_part% 2 keepCall

/-- `keep`'s frame past the bounds checks: the view's locals and its length. -/
def sliced (σ : State SliceCopy [.val .uint, .val .uint, .mem bytesR]) (d : HRef σ.H bytesR) (n : Nat) :
    State SliceCopy (.val .uint :: .val .uint :: .val .uint :: .mem bytesR ::
      [.val .uint, .val .uint, .mem bytesR]) :=
  (((σ.push (t := .mem bytesR) (some d)).push (t := .val .uint) σ.env.2.1).push (t := .val .uint)
    σ.env.1).push (t := .val .uint) (uintOfNat n)

theorem le_eval {Γ : Ctx} (σ : State SliceCopy Γ) (a b : Val SliceCopy Γ .uint) {x y : PrimTy.uint.Denote}
    (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y) :
    Val.evalT σ (.binop .le rfl rfl a b) = .ok (decide (x.1 ≤ y.1)) := by
  simp only [Val.evalT, ha, hb]; rfl

def storedRef : SRef SliceCopy (.ref bytesR) := .ofRoot "stored" rfl

theorem write_stored (st : Storage SliceCopy) (v : SVal (.ref bytesR)) :
    ∃ st', st.write storedRef v = some st' := ⟨_, rfl⟩

theorem keepBody_bounds (σ : State SliceCopy [.val .uint, .val .uint, .mem bytesR]) {d : HRef σ.H bytesR}
    (hd : σ.env.2.2.1 = some d) : Prog.runSt σ keepBody =
      if σ.env.2.1.1 ≤ σ.env.1.1 ∧ σ.env.1.1 ≤ (σ.heap.lenU d).1 then
        Prog.runSt (((σ.push (t := .mem bytesR) (some d)).push (t := .val .uint) σ.env.2.1).push
          (t := .val .uint) σ.env.1)
        (.cons (.declLocal .uint (.fresh "se" 8) (some (.binop .sub rfl rfl (.simple (.local .here))
            (.simple (.local (.there .here))))))
          (.cons (.declMem bytesR (.fresh "mv" 10) (some (.newArr (.local .here) rfl)) rfl rfl)
            (.cons (.declLocal .uint (.fresh "se" 9) (some (.simple (.lit 0 rfl))))
              (.cons (copyLoop (.there .here) (.there (.there .here)))
                (.cons (.assignFromMem (.root "stored" rfl) (.var (.there .here) rfl)) .nil)))))
      else .error .revert := by
  have hd' : (MPath.var (C := SliceCopy) (Idx.there (.there .here)) rfl).mvalT σ = .ok d := by
    have hg : TEnv.get (Idx.there (.there .here)) σ.env = (some d : Option (HRef σ.H bytesR)) := hd
    simp only [MPath.mvalT, hg]
  unfold keepBody
  rw [Prog.runSt_declMem_cons, hd', show ∀ {β} (f : HRef σ.H bytesR → TRes β), (Except.ok d).bind f = f d
    from fun _ => rfl]
  rw [Prog.runSt_declLocal_cons]
  show Prog.runSt ((σ.push (t := .mem bytesR) (some d)).push (t := .val .uint) σ.env.2.1) _ = _
  rw [Prog.runSt_declLocal_cons]
  show Prog.runSt (((σ.push (t := .mem bytesR) (some d)).push (t := .val .uint) σ.env.2.1).push
    (t := .val .uint) σ.env.1) _ = _
  by_cases h1 : σ.env.2.1.1 ≤ σ.env.1.1
  · rw [Prog.runSt_require_true ((le_eval _ _ _ rfl rfl).trans (congrArg _ (decide_eq_true h1)))]
    by_cases h2 : σ.env.1.1 ≤ (σ.heap.lenU d).1
    · rw [Prog.runSt_require_true ((le_eval _ _ _ rfl rfl).trans (congrArg _ (decide_eq_true h2))),
        if_pos ⟨h1, h2⟩]
      rfl
    · rw [Prog.runSt_require_false ((le_eval _ _ _ rfl rfl).trans (congrArg _ (decide_eq_false h2))),
        if_neg fun h => h2 h.2]
  · rw [Prog.runSt_require_false ((le_eval _ _ _ rfl rfl).trans (congrArg _ (decide_eq_false h1))),
      if_neg fun h => h1 h.1]

/-- **A returning run**: `stored` written with a fresh object of the slice's words. -/
theorem keepBody_ok (σ : State SliceCopy [.val .uint, .val .uint, .mem bytesR]) {d : HRef σ.H bytesR}
    (hd : σ.env.2.2.1 = some d) (h1 : σ.env.2.1.1 ≤ σ.env.1.1) (h2 : σ.env.1.1 ≤ (σ.heap.lenU d).1) :
    ∃ (W : List PrimTy.uint.Denote) (hW : W.length < 2 ^ 256) (st : Storage SliceCopy) (n : Nat),
      W = ((words σ.heap d).drop σ.env.2.1.1.toNat).take (σ.env.1.1 - σ.env.2.1.1).toNat ∧
      (W.length : Int) = σ.env.1.1 - σ.env.2.1.1 ∧
      σ.storage.write storedRef (MVal.copyMToSt (T := .ref bytesR) (σ.heap.alloc (wordsObj σ.H W hW)).1
        (σ.heap.alloc (wordsObj σ.H W hW)).2) = some st ∧
      Prog.runSt σ keepBody = .ok ((head (sliced σ d n) W hW n).withStorage st) := by
  have hs := uint_bounds σ.env.2.1
  have he := uint_bounds σ.env.1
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
  have hf : filled (words σ.heap d) σ.env.2.1.1.toNat n n =
      ((words σ.heap d).drop σ.env.2.1.1.toNat).take n := by simp [filled]
  have hlen := filled_length hle (Nat.le_refl n)
  have hW := filled_lt (words_lt σ.heap d) hle n
  obtain ⟨st, hst⟩ := write_stored σ.storage (MVal.copyMToSt (T := .ref bytesR)
    (σ.heap.alloc (wordsObj σ.H _ hW)).1 (σ.heap.alloc (wordsObj σ.H _ hW)).2)
  refine ⟨_, hW, st, n, hf, by rw [hlen, hn], hst, ?_⟩
  have hsub : Val.evalT (((σ.push (t := .mem bytesR) (some d)).push (t := .val .uint) σ.env.2.1).push
      (t := .val .uint) σ.env.1) (.binop .sub rfl rfl (.simple (.local .here))
        (.simple (.local (.there .here)))) = .ok (uintOfNat n) := by
    show TRes.ofOpt (PrimTy.ofInt? .uint (σ.env.1.1 - σ.env.2.1.1)) = _
    rw [ofInt?_nat hn.symm (by omega)]; rfl
  rw [keepBody_bounds σ hd, if_pos ⟨h1, h2⟩, Prog.runSt_declLocal_cons, hsub]
  show Prog.runSt (sliced σ d n) _ = _
  rw [Prog.runSt_cons, runSt_newBytes]
  show Prog.runSt _ _ = _
  rw [Prog.runSt_declLocal_cons]
  show Prog.runSt (((sliced σ d n).allocPush (zerosObj σ.H (uintOfNat n).1.toNat _)).push (t := .val .uint) (uintOfNat 0)) _ = _
  rw [show (((sliced σ d n).allocPush (zerosObj σ.H (uintOfNat n).1.toNat _)).push (t := .val .uint)
    (uintOfNat 0)) = _ from head_zeros (sliced σ d n) (words σ.heap d) σ.env.2.1.1.toNat hN _
      (filled_lt (words_lt σ.heap d) hle 0), Prog.runSt_cons, hloop]
  show Prog.runSt _ _ = _
  rw [Prog.runSt_single]
  show Except.map _ (TRun.assignFromMem _ _ _) = _
  have hg : TEnv.get (.there .here) (head (sliced σ d n) (filled (words σ.heap d) σ.env.2.1.1.toNat n n) hW n).env =
      (some (σ.heap.alloc (wordsObj σ.H _ hW)).2 : Option (HRef _ bytesR)) := rfl
  have hst' : (head (sliced σ d n) _ hW n).storage.write storedRef (MVal.copyMToSt (T := .ref bytesR)
      (head (sliced σ d n) _ hW n).heap (σ.heap.alloc (wordsObj σ.H _ hW)).2) = some st := hst
  simp only [TRun.assignFromMem, MPath.mvalT, hg, bind, Except.bind, pure, Except.pure, Loc.resolveT]
  rw [show SRef.ofRoot "stored" _ = storedRef from rfl, hst']
  rfl

end Solidity.Examples.TotalSpecs.SliceCopy
