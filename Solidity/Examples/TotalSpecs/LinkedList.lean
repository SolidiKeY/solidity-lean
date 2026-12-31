import Solidity.Examples.Benchmark.DataStructures.LinkedList
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the mapping-linked list

`insertAfter(node, fresh)` and `remove(node)` of the port `Benchmark/DataStructures/LinkedList.lean`, which are unchanged.
`requires` holds only what the calls need not to revert: room in `size` when a node is inserted, `size >= 1` when one is removed.
Link consistency is a hypothesis inside `ensures`, where a clause needs it.

* `link_put`: `list[a][b] = v;` read back at `list[a'][b']`, by cases on equal and different outer keys; both proofs use it.
* `insertAfter_total`, `remove_total`: the total specifications.
* `not_total_true`: `remove` has none with `requires true`; at `uncounted` a present node has `size == 0`.
* `insertAfter_box`, `remove_box`: the port's two obligations, which its verdicts leave unknown.

The proofs run the bodies on words of the storage: `sol_symex; sol_close` does not split on the aliasing outer keys.
-/
namespace Solidity.Examples.TotalSpecs.LinkedList
open scoped Scoped
open Solidity.Examples.Benchmark.DataStructures.LinkedList
local instance : InContract := ⟨LinkedList⟩
/-- `r = insertAfter(a, b);`, for its return and body. -/
def insertCall : Fml LinkedList [] := dl!{ [ bool r = insertAfter(a, b); ] true }
/-- `r = remove(a);`, for its return and body. -/
def removeCall : Fml LinkedList [] := dl!{ [ uint r = remove(a); ] true }

/-! ## Words of the storage -/
abbrev W := PrimTy.uint.Denote
abbrev St := Storage LinkedList
abbrev LRef := SRef LinkedList .uint
/-- The words `0` and `1`. -/
abbrev zero : W := PrimTy.ofLit .uint 0 rfl
@[inherit_doc zero] abbrev one : W := PrimTy.ofLit .uint 1 rfl
/-- `list`. -/
abbrev listRef : SRef LinkedList (.mapping .uint (.mapping .bool .uint)) := .ofRoot "list" rfl
/-- `list[a][b]`. -/
abbrev linkRef (a : W) (b : Bool) : LRef := ⟨"list", rfl, .key (K := .uint) a (.key (K := .bool) b .nil)⟩
/-- `size`. -/
abbrev sizeRef : LRef := .ofRoot "size" rfl
/-- The word at a reference. -/
def word (st : St) (r : LRef) : W := st.obs.word (.ref r)
/-- The storage after `r = v;`. -/
def put (st : St) (r : LRef) (v : W) : St := (st.save r (.prim v)).getD st
/-- The word at `list[a][b]`. -/
abbrev link (st : St) (a : W) (b : Bool) : W := word st (linkRef a b)
/-- The word at `size`. -/
abbrev len (st : St) : W := word st sizeRef
/-- A word is found where it is read. -/
theorem find_word (st : St) (r : LRef) (h : r.path.total = true) : st.find r = some (.prim (word st r)) := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total st r h)
  rw [word, Storage.obs_word_ref_some hv]; cases v; exact hv
/-- A word is saved at every reference. -/
theorem save_put (st : St) (r : LRef) (h : r.path.total = true) (v : W) : st.save r (.prim v) = some (put st r v) := by
  obtain ⟨st', hs⟩ := Storage.save_of_find (find_word st r h) (.prim v)
  rw [put, hs]; rfl
/-- `r = v;` read back at `r`. -/
theorem word_put_same (st : St) (r : LRef) (h : r.path.total = true) (v : W) : word (put st r v) r = v :=
  Storage.obs_word_ref_some (Storage.find_save_same (save_put st r h v))
/-- `r = v;` read back at a reference apart from `r`. -/
theorem word_put_frame (st : St) (r q : LRef) (h : r.path.total = true) (v : W) (hq : q.path.total = true)
    (hd : Theory.diverges r.labels q.labels = true) : word (put st r v) q = word st q :=
  Storage.obs_word_ref_some (w := .prim (word st q))
    (by rw [Storage.find_save_frame hd (save_put st r h v), find_word st q hq])
/-- `list[a][b] = v;` read back at `list[a'][b']`, by cases on equal and different outer keys. -/
theorem link_put (st : St) (a a' : W) (b b' : Bool) (v : W) :
    link (put st (linkRef a b) v) a' b' = if a' = a ∧ b' = b then v else link st a' b' := by
  by_cases ha : a' = a
  · subst ha
    by_cases hb : b' = b
    · subst hb; rw [if_pos ⟨rfl, rfl⟩, link, word_put_same _ _ rfl]
    · rw [if_neg fun h => hb h.2]
      refine word_put_frame _ _ _ rfl _ rfl ?_
      cases b <;> cases b' <;> first | exact absurd rfl hb | simp [SRef.labels_eq, Path.labels_key, Path.labels_nil, Theory.diverges]
  · rw [if_neg fun h => ha h.1]
    have hne : (Semantics.Selector.key ⟨.uint, a⟩ : Semantics.Selector) ≠ .key ⟨.uint, a'⟩ := fun e => by cases e; exact ha rfl
    exact word_put_frame _ _ _ rfl _ rfl (by simp [SRef.labels_eq, Path.labels_key, Path.labels_nil, Theory.diverges, hne])
/-- `list[a][b] = v;` leaves `size`. -/
theorem size_put_link (st : St) (a : W) (b : Bool) (v : W) : len (put st (linkRef a b) v) = len st :=
  word_put_frame _ _ _ rfl _ rfl (by simp [SRef.labels_eq, SRef.ofRoot, Theory.diverges, Path.labels_key])
/-- `size = v;` leaves every link. -/
theorem link_put_size (st : St) (a : W) (b : Bool) (v : W) : link (put st sizeRef v) a b = link st a b :=
  word_put_frame _ _ _ rfl _ rfl (by simp [SRef.labels_eq, SRef.ofRoot, Theory.diverges, Path.labels_key])
/-- `list[x]` occurs: a link of `x` is set, or `x` is the head's successor. -/
abbrev Present (st : St) (x : W) : Prop := link st x false ≠ zero ∨ link st x true ≠ zero ∨ link st zero true = x

/-! ## The runs of the two bodies -/
section Run
variable {Γ : Ctx} (σ : State LinkedList Γ) (i : Simple LinkedList Γ .uint) (j : Simple LinkedList Γ .bool)
/-- The program's `list[i][j]`. -/
abbrev linkLoc : Loc LinkedList Γ .uint := .index .map (.loc (.index .map (.loc (.root "list" rfl)) (.simple i))) (.simple j)
/-- `list[a]`, normalized; `index_link` likewise `list[a][b]`. -/
theorem index_list (a : W) : listRef.index .map a = ⟨"list", rfl, .key (K := .uint) a .nil⟩ := by
  simp only [SRef.index, SRef.append, SRef.ofRoot, Path.append_nil, Path.index]
@[inherit_doc index_list] theorem index_link (a : W) (b : Bool) : (listRef.index .map a).index .map b = linkRef a b := by
  rw [index_list]; simp only [SRef.index, SRef.append, Path.append_nil, Path.append_key, Path.index]
/-- `list[i][j]`, resolved. -/
theorem resolve_link : (linkLoc i j).resolveT σ = .ok (linkRef (i.evalT σ) (j.evalT σ)) := by
  show (do TRes.ofOpt (σ.storage.checkIndex (listRef.index .map (i.evalT σ)) .map (j.evalT σ))
           pure ((listRef.index .map (i.evalT σ)).index .map (j.evalT σ)) : TRes _) = _
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total σ.storage (listRef.index .map (i.evalT σ))
    (by rw [index_list]; rfl))
  rw [index_link, Storage.checkIndex, hm]; rfl
/-- `list[i][j]`, read. -/
theorem eval_link : (Val.read (linkLoc i j)).evalT σ = .ok (link σ.storage (i.evalT σ) (j.evalT σ)) := by
  rw [Val.evalT, resolve_link]
  show TRes.ofOpt _ >>= _ = _
  rw [find_word _ (linkRef (i.evalT σ) (j.evalT σ)) rfl]; rfl
variable {a b : Val LinkedList Γ .bool} {c d : Val LinkedList Γ .uint} {x y : Bool} {u w : W}
/-- `a || b`; `&&`, `==` and `!=` likewise below. -/
theorem eval_or (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y) :
    (Val.binop (p := .bool) .or rfl rfl a b).evalT σ = .ok (x || y) := by
  rw [Val.evalT, ha]; cases x <;> first | rfl | (show b.evalT σ >>= _ = _; rw [hb]; rfl)
@[inherit_doc eval_or] theorem eval_and (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y) :
    (Val.binop (p := .bool) .and rfl rfl a b).evalT σ = .ok (x && y) := by
  rw [Val.evalT, ha]; cases x <;> first | rfl | (show b.evalT σ >>= _ = _; rw [hb]; rfl)
@[inherit_doc eval_or] theorem eval_eq (hc : c.evalT σ = .ok u) (hd : d.evalT σ = .ok w) :
    (Val.binop (p := .uint) .eqB rfl rfl c d).evalT σ = .ok (decide (u = w)) := by
  rw [Val.evalT, hc]
  show (do let y ← d.evalT σ; TRes.ofOpt (BinOp.eqB.evalT _ u y) : TRes _) = _
  rw [hd]; exact congrArg Except.ok (decide_eq_decide.2 Subtype.ext_iff.symm)
@[inherit_doc eval_or] theorem eval_ne (hc : c.evalT σ = .ok u) (hd : d.evalT σ = .ok w) :
    (Val.binop (p := .uint) .neB rfl rfl c d).evalT σ = .ok (decide (u ≠ w)) := by
  rw [Val.evalT, hc]
  show (do let y ← d.evalT σ; TRes.ofOpt (BinOp.neB.evalT _ u y) : TRes _) = _
  rw [hd]; simp only [ne_eq, decide_not]; exact congrArg (fun b => Except.ok (!b)) (decide_eq_decide.2 Subtype.ext_iff.symm)
/-- The program's `list[i][false] != 0 || list[i][true] != 0 || list[0][true] == i`. -/
abbrev presentVal : Val LinkedList Γ .bool :=
  .binop (p := .bool) .or rfl rfl (.binop (p := .uint) .neB rfl rfl (.read (linkLoc i (.bool false))) (.simple (.lit 0 rfl)))
    (.binop (p := .bool) .or rfl rfl
      (.binop (p := .uint) .neB rfl rfl (.read (linkLoc i (.bool true))) (.simple (.lit 0 rfl)))
      (.binop (p := .uint) .eqB rfl rfl (.read (linkLoc (.lit 0 rfl) (.bool true))) (.simple i)))
/-- It says whether the node is present. -/
theorem eval_present : (presentVal i).evalT σ = .ok (decide (Present σ.storage (i.evalT σ))) := by
  rw [presentVal, eval_or σ (eval_ne σ (eval_link σ _ _) rfl)
    (eval_or σ (eval_ne σ (eval_link σ _ _) rfl) (eval_eq σ (eval_link σ _ _) rfl))]
  simp only [Present, Bool.decide_or]; rfl
end Run
/-- A run that returns with `Q` of the state it ends in, or reverts with `R`. -/
def Ends {Γ : Ctx} (R : Prop) (Q : State LinkedList Γ → Prop) : TRes (State LinkedList Γ) → Prop
  | .ok τ => Q τ
  | .error e => e = .revert ∧ R
/-- `σ₀` with the storage `st` and the locals `e`. -/
abbrev on {Δ Γ : Ctx} (σ₀ : State LinkedList Δ) (st : St) (e : TEnv LinkedList σ₀.H Γ) : State LinkedList Γ :=
  ⟨st, σ₀.H, σ₀.heap, e, σ₀.net, σ₀.selfBalance, σ₀.tx⟩
section Steps
variable {Δ Γ Γ₁ Γ₂ : Ctx} {R : Prop} {Q : State LinkedList Γ₂ → Prop} {σ₀ : State LinkedList Δ} {st : St} {e : TEnv LinkedList σ₀.H Γ}
  {P : Prog LinkedList Γ Γ₂} {i v : Simple LinkedList Γ .uint} {j : Simple LinkedList Γ .bool} (a w : W) (b : Bool)
/-- `T x = v;`, before the rest; `list[i][j] = v;` and `delete list[i][j];` likewise below. -/
theorem Ends.decl {p : PrimTy} {x : Var} {v : Val LinkedList Γ p} {P : Prog LinkedList (.val p :: Γ) Γ₂} (w : p.Denote)
    (h : v.evalT (on σ₀ st e) = .ok w) (hP : Ends R Q (Prog.runSt (on (Γ := .val p :: Γ) σ₀ st (w, e)) P)) :
    Ends R Q (Prog.runSt (on σ₀ st e) (.cons (.declLocal p x (some v)) P)) := by
  rw [Prog.runSt_declLocal_cons, h]; exact hP
@[inherit_doc Ends.decl] theorem Ends.put (ha : i.evalT (on σ₀ st e) = a) (hb : j.evalT (on σ₀ st e) = b)
    (hw : v.evalT (on σ₀ st e) = w) (hP : Ends R Q (Prog.runSt (on σ₀ (LinkedList.put st (linkRef a b) w) e) P)) :
    Ends R Q (Prog.runSt (on σ₀ st e) (.cons (.assign (linkLoc i j) (.val (.simple v))) P)) := by
  have h : st.write (linkRef a b) (.prim w) = some _ := save_put _ _ rfl _
  rw [Prog.runSt_cons, Stmt.runSt, show Stmt.run (on σ₀ st e) (.assign (linkLoc i j) (.val (.simple v))) = TRun.assign _ _ _ from rfl]
  simp only [TRun.assign, resolve_link, Src.valueT, Val.evalT, bind, Except.bind, pure, Except.pure, ha, hb, hw, h, TRes.ofOpt]
  exact hP
@[inherit_doc Ends.decl] theorem Ends.del (ha : i.evalT (on σ₀ st e) = a) (hb : j.evalT (on σ₀ st e) = b)
    (hP : Ends R Q (Prog.runSt (on σ₀ (LinkedList.put st (linkRef a b) zero) e) P)) :
    Ends R Q (Prog.runSt (on σ₀ st e) (.cons (.delete (linkLoc i j)) P)) := by
  have h : st.delete (linkRef a b) = some (LinkedList.put st (linkRef a b) zero) := by
    rw [Storage.delete, find_word _ (linkRef a b) rfl]; simp only [Option.bind_eq_bind, Option.bind_some, SVal.defaultOf_prim]
    exact save_put st (linkRef a b) rfl zero
  rw [Prog.runSt_cons, Stmt.runSt, show Stmt.run (on σ₀ st e) (.delete (linkLoc i j)) = TRun.delete _ _ from rfl]
  simp only [TRun.delete, resolve_link, bind, Except.bind, pure, Except.pure, ha, hb, h, TRes.ofOpt]
  exact hP
/-- `size ⊕= 1;`, before the rest: it reverts where the result is not a word. -/
theorem Ends.size {op : BinOp} {h₁ h₂ h₃} (hR : compoundT op .uint (len st).1 1 = none → R)
    (hP : ∀ w, compoundT op .uint (len st).1 1 = some w → Ends R Q (Prog.runSt (on σ₀ (LinkedList.put st sizeRef w) e) P)) :
    Ends R Q (Prog.runSt (on σ₀ st e) (.cons (.opAssign op h₁ h₂ (.root "size" rfl) (.simple (.lit 1 h₃))) P)) := by
  rw [Prog.runSt_cons, Stmt.runSt, show Stmt.run (on σ₀ st e) (.opAssign op h₁ h₂ (.root "size" rfl) (.simple (.lit 1 h₃))) =
    opStoreT _ op sizeRef _ from rfl, opStoreT, find_word _ sizeRef rfl]
  show Ends R Q (((TRes.ofOpt (compoundT op .uint (len st).1 1) >>= _ : TRes _).map _).bind _)
  cases hc : compoundT op .uint (len st).1 1 with
  | none => exact ⟨rfl, hR hc⟩
  | some w => simp only [TRes.ofOpt, bind, Except.bind, save_put _ sizeRef rfl]; exact hP w hc
/-- `if (c) { thn } else { els }` at the end. -/
theorem Ends.ite {Q : State LinkedList Γ → Prop} {σ : State LinkedList Γ} {c : Val LinkedList Γ .bool} {thn : Prog LinkedList Γ Γ₁}
    {els : Prog LinkedList Γ Γ₂} (b : Bool) (hc : c.evalT σ = .ok b)
    (ht : b = true → Ends R (fun τ => Q (τ.drop thn.ext)) (Prog.runSt σ thn))
    (he : b = false → Ends R (fun τ => Q (τ.drop els.ext)) (Prog.runSt σ els)) :
    Ends R Q (Prog.runSt σ (.cons (.ite c thn els) .nil)) := by
  rw [Prog.runSt_single, Stmt.runSt_ite, hc]
  cases b
  · have := he rfl; revert this; show _ → Ends R Q ((Prog.runSt σ els).map _); cases Prog.runSt σ els <;> exact id
  · have := ht rfl; revert this; show _ → Ends R Q ((Prog.runSt σ thn).map _); cases Prog.runSt σ thn <;> exact id
end Steps
/-- A total specification from the runs of the body: `requires` fails where they revert and holds, with the clauses, where they end. -/
theorem totalSpec_of_ends {Γ rs Γ' ps Γf : Ctx} {ret : CallRet Γ rs Γ'} {body : Prog LinkedList (rs ++ ps) Γf}
    {req : Fml LinkedList ps} {ens frame : Fml LinkedList (rs ++ (Olds ++ ps))}
    (h : ∀ σ : State LinkedList ps, ∃ R Q, Ends R Q (Prog.runSt (ret.enterT σ).st body) ∧ (R → ¬ holds σ req) ∧
      ∀ τ, Q τ → holds σ req ∧ holds ((τ.drop body.ext).withOlds rs σ.net σ.storage) (.and ens frame)) :
    TotalSpec ret body req ens frame := by
  refine ⟨fun σ hq => ?_, fun σ hq => ?_⟩ <;> obtain ⟨R, Q, h, hR, hQ⟩ := h σ <;> revert h <;>
    unfold Prog.runSt <;> cases Prog.run (ret.enterT σ).st body
  · exact fun h => absurd hq (hR h.2)
  · exact fun h => ⟨(hQ _ h).2, nofun⟩
  · exact fun h => ⟨_, rfl, .inl h.1⟩
  · exact fun h => absurd (hQ _ h).1 hq

/-! ## The specifications -/
/-- `requires` of `insertAfter`: `size` can grow when a node is inserted. -/
def insReq : Fml LinkedList [.val .uint, .val .uint] := cdlIn![uint node, uint fresh]{
  (list[fresh][false] = 0 ∧ list[fresh][true] = 0 ∧ list[0][true] != fresh) ∧
    (list[node][false] != 0 ∨ list[node][true] != 0 ∨ list[0][true] = node) →
  size <= 115792089237316195423570985008687907853269984665640564039457584007913129639934 }
/-- `ensures` of `insertAfter`: the result says whether `fresh` was absent and `node` present; on `true` the links and the
size change, `list[fresh][false] == node` where the old links were consistent at `node`; on `false` nothing changes. -/
def insEns : Fml LinkedList (LTy.val .bool :: (Olds ++ [.val .uint, .val .uint])) :=
  cdlIn![uint node, uint fresh, old, oldNet, bool result]{
  (result = true ↔ (find(old, list[fresh][false]) = 0 ∧ find(old, list[fresh][true]) = 0 ∧ ¬ find(old, list[0][true]) = fresh) ∧
    (¬ find(old, list[node][false]) = 0 ∨ ¬ find(old, list[node][true]) = 0 ∨ find(old, list[0][true]) = node)) ∧
  (result = true → find(storage, list[node][true]) = fresh ∧
    find(storage, list[find(old, list[node][true])][false]) = fresh ∧
    find(storage, list[fresh][true]) = find(old, list[node][true]) ∧ find(storage, size) = find(old, size) + 1) ∧
  (result = true → find(old, list[find(old, list[node][true])][false]) = node → find(storage, list[fresh][false]) = node) ∧
  (result = false → find(storage, size) = find(old, size) ∧
    (∀ uint k; ∀ bool d; find(storage, list[k][d]) = find(old, list[k][d]))) }
/-- The frame of `insertAfter`: the links it does not write stay. -/
def insFrame : Fml LinkedList (LTy.val .bool :: (Olds ++ [.val .uint, .val .uint])) :=
  cdlIn![uint node, uint fresh, old, oldNet, bool result]{ ∀ uint k; (k != fresh →
    (¬ k = find(old, list[node][true]) → find(storage, list[k][false]) = find(old, list[k][false])) ∧
    (k != node → find(storage, list[k][true]) = find(old, list[k][true]))) }
/-- `requires` of `remove`: `size` can shrink when a node is removed. -/
def remReq : Fml LinkedList [.val .uint] := cdlIn![uint node]{
  node != 0 ∧ (list[node][false] != 0 ∨ list[node][true] != 0 ∨ list[0][true] = node) → size >= 1 }
/-- `ensures` of `remove`: a present nonzero node is returned, its links cleared, the size one less and each
neighbour but itself linked to the other; for `0` or a missing node, `0` is returned and nothing changes. -/
def remEns : Fml LinkedList (.val .uint :: (Olds ++ [.val .uint])) := cdlIn![uint node, old, oldNet, uint result]{
  (node != 0 ∧ (¬ find(old, list[node][false]) = 0 ∨ ¬ find(old, list[node][true]) = 0 ∨ find(old, list[0][true]) = node) →
    result = node ∧ find(storage, list[node][false]) = 0 ∧ find(storage, list[node][true]) = 0 ∧
    find(storage, size) = find(old, size) - 1 ∧
    (¬ find(old, list[node][false]) = node → find(storage, list[find(old, list[node][false])][true]) = find(old, list[node][true])) ∧
    (¬ find(old, list[node][true]) = node → find(storage, list[find(old, list[node][true])][false]) = find(old, list[node][false]))) ∧
  (¬ (node != 0 ∧ (¬ find(old, list[node][false]) = 0 ∨ ¬ find(old, list[node][true]) = 0 ∨ find(old, list[0][true]) = node)) →
    result = 0 ∧ find(storage, size) = find(old, size) ∧
    (∀ uint k; ∀ bool d; find(storage, list[k][d]) = find(old, list[k][d]))) }
/-- The frame of `remove`: the links it does not write stay. -/
def remFrame : Fml LinkedList (.val .uint :: (Olds ++ [.val .uint])) := cdlIn![uint node, old, oldNet, uint result]{
  ∀ uint k; (k != node →
    (¬ k = find(old, list[node][true]) → find(storage, list[k][false]) = find(old, list[k][false])) ∧
    (¬ k = find(old, list[node][false]) → find(storage, list[k][true]) = find(old, list[k][true]))) }

/-! ## The clauses read as facts about words -/
section Read
variable {Γ : Ctx} (σ : State LinkedList Γ) (m : Tm LinkedList Γ .st) (a : Tm LinkedList Γ (.val .uint)) (y : Tm LinkedList Γ (.val .bool))
/-- `find(m, list[a][y])` is the word there; the other terms of the clauses likewise below. -/
theorem den_link : Tm.denote σ (.app2 .find m (.app2 (.at .map) (.app2 (.at .map) (.app0 (.root "list" rfl)) a) y)) =
    some ((m.denote σ).word (.ref (linkRef ((a.denote σ).getD (PrimTy.dflt .uint)) ((y.denote σ).getD (PrimTy.dflt .bool))))) := by
  rw [← index_link]; rfl
@[inherit_doc den_link] theorem den_size : Tm.denote σ (.app2 .find m (.app0 (.root "size" rfl))) =
    some ((m.denote σ).word (.ref sizeRef)) := rfl
@[inherit_doc den_link] theorem den_storage (r : LRef) : (Tm.denote σ (.app0 .storage)).word (.ref r) = word σ.storage r := rfl
@[inherit_doc den_link] theorem den_old (i : Idx Γ .old) (r : LRef) : (Tm.denote σ (.pvS i)).word (.ref r) = word (TEnv.get i σ.env) r := rfl
@[inherit_doc den_link] theorem den_pvV {p : PrimTy} (i : Idx Γ (.val p)) : Tm.denote σ (.pvV i) = some (TEnv.get i σ.env) := rfl
@[inherit_doc den_link] theorem den_lit {p : PrimTy} (v : p.Denote) : Tm.denote σ (.app0 (.lit v)) = some v := rfl
end Read
/-- A formula of the clauses, read at a state as a fact about its words. -/
local macro "read_clause" : tactic => `(tactic| simp only [CloseS.holds_and, CloseS.holds_imp, CloseS.holds_not,
  CloseS.holds_all, holds_eq, den_link, den_size, den_storage, den_old, den_pvV, den_lit, Option.getD_some,
  Option.some.injEq])
/-- An absent node, spelled as the clauses spell it. -/
theorem not_present (st : St) (x : W) :
    ¬ Present st x ↔ link st x false = zero ∧ link st x true = zero ∧ ¬ link st zero true = x := by
  simp only [Present, not_or, ne_eq, Classical.not_not]
/-- `insReq`, read. -/
theorem insReq_iff (σ : State LinkedList [.val .uint, .val .uint]) : holds σ insReq ↔
    (¬ Present σ.storage σ.env.1 ∧ Present σ.storage σ.env.2.1 → (len σ.storage).1 < 2 ^ 256 - 1) := by
  unfold insReq; read_clause
  simp only [not_present, Present, ne_eq, Classical.not_not, Classical.not_and_iff_not_or_not]
  exact imp_congr Iff.rfl ((Option.some_inj.trans decide_eq_true_iff).trans <| by show (len σ.storage).1 ≤ (115792089237316195423570985008687907853269984665640564039457584007913129639934 : Int) ↔ _; omega)
/-- `remReq`, read. -/
theorem remReq_iff (σ : State LinkedList [.val .uint]) : holds σ remReq ↔
    (σ.env.1 ≠ zero ∧ Present σ.storage σ.env.1 → 1 ≤ (len σ.storage).1) := by
  unfold remReq; read_clause
  simp only [Present, ne_eq, Classical.not_not, Classical.not_and_iff_not_or_not]
  exact imp_congr Iff.rfl (Option.some_inj.trans decide_eq_true_iff)
/-- `insEns` and `insFrame`, read. -/
theorem insEns_iff {Δ : Ctx} (σ₀ : State LinkedList Δ) (s : St) (r : Bool) (nt : Ledger) (st : St) (f n : W) :
    holds (on σ₀ s (r, nt, st, f, n, ()) : State LinkedList (LTy.val .bool :: (Olds ++ [.val .uint, .val .uint]))) (.and insEns insFrame) ↔
    (((r = true → ¬ Present st f ∧ Present st n) ∧ (¬ Present st f ∧ Present st n → r = true)) ∧
    (r = true → link s n true = f ∧ link s (link st n true) false = f ∧ link s f true = link st n true ∧
      (some (len s) : Option W) = PrimTy.uint.ofInt? ((len st).1 + 1)) ∧
    (r = true → link st (link st n true) false = n → link s f false = n) ∧
    (r = false → len s = len st ∧ ∀ k d, link s k d = link st k d)) ∧
    ∀ k, k ≠ f → (k ≠ link st n true → link s k false = link st k false) ∧ (k ≠ n → link s k true = link st k true) := by
  unfold insEns insFrame; read_clause
  simp only [not_present, Present, ne_eq, Classical.not_not, Classical.not_and_iff_not_or_not]; exact Iff.rfl
/-- `remEns` and `remFrame`, read. -/
theorem remEns_iff {Δ : Ctx} (σ₀ : State LinkedList Δ) (s : St) (r : W) (nt : Ledger) (st : St) (x : W) :
    holds (on σ₀ s (r, nt, st, x, ()) : State LinkedList (.val .uint :: (Olds ++ [.val .uint]))) (.and remEns remFrame) ↔
    ((x ≠ zero ∧ Present st x → r = x ∧ link s x false = zero ∧ link s x true = zero ∧
        (some (len s) : Option W) = PrimTy.uint.ofInt? ((len st).1 - 1) ∧
        (link st x false ≠ x → link s (link st x false) true = link st x true) ∧
        (link st x true ≠ x → link s (link st x true) false = link st x false)) ∧
      (¬ (x ≠ zero ∧ Present st x) → r = zero ∧ len s = len st ∧ ∀ k d, link s k d = link st k d)) ∧
    ∀ k, k ≠ x → (k ≠ link st x true → link s k false = link st k false) ∧
      (k ≠ link st x false → link s k true = link st k true) := by
  unfold remEns remFrame; read_clause
  simp only [Present, ne_eq, Classical.not_not, Classical.not_and_iff_not_or_not]; exact Iff.rfl

/-! ## The total specifications -/
/-- The storage `insertAfter` leaves when it inserts `f` after `n`, `w` the new size. -/
def inserted (st : St) (n f w : W) : St :=
  let c := link st n true
  put (put (put (put (put st (linkRef f false) n) (linkRef n true) f) (linkRef c false) f) (linkRef f true) c) sizeRef w
/-- The links after an insertion. -/
theorem link_inserted (st : St) (n f w k : W) (d : Bool) : link (inserted st n f w) k d =
    if k = f ∧ d = true then link st n true else if k = link st n true ∧ d = false then f else
      if k = n ∧ d = true then f else if k = f ∧ d = false then n else link st k d := by
  simp only [inserted, link_put_size, link_put]
/-- The storage `remove` leaves when it removes `x`, `w` the new size. -/
def removed (st : St) (x w : W) : St :=
  let p := link st x false
  let n := link st x true
  put (put (put (put (put st (linkRef n false) p) (linkRef p true) n) (linkRef x false) zero) (linkRef x true) zero) sizeRef w
/-- The links after a removal. -/
theorem link_removed (st : St) (x w k : W) (d : Bool) : link (removed st x w) k d =
    if k = x ∧ d = true then zero else if k = x ∧ d = false then zero else
      if k = link st x false ∧ d = true then link st x true else
      if k = link st x true ∧ d = false then link st x false else link st k d := by
  simp only [removed, link_put_size, link_put]
/-- **`insertAfter`**: with `size` able to grow when a node is inserted, it returns and `insEns` and `insFrame` hold; without, it
reverts. Links need not be consistent. -/
theorem insertAfter_total : TotalSpec (call_part% 1 insertCall) (call_part% 2 insertCall) insReq insEns insFrame := by
  refine totalSpec_of_ends fun σ => ?_
  obtain ⟨st, H, hp, ⟨f, n, ⟨⟩⟩, net, sb, tx⟩ := σ
  refine ⟨(¬ Present st f ∧ Present st n) ∧ PrimTy.uint.ofInt? ((len st).1 + 1) = none, fun τ => τ.env.2.2.2 = (f, n, ()) ∧
    ((τ.env.2.2.1 = false ∧ τ.storage = st ∧ ¬ (¬ Present st f ∧ Present st n)) ∨
      (τ.env.2.2.1 = true ∧ (¬ Present st f ∧ Present st n) ∧
        ∃ w, PrimTy.uint.ofInt? ((len st).1 + 1) = some w ∧ τ.storage = inserted st n f w)), ?_, ?_, ?_⟩
  · refine .decl (decide (Present st f)) (eval_present _ _) (.decl (decide (Present st n)) (eval_present _ _) ?_)
    refine .ite (!decide (Present st f) && decide (Present st n))
      (eval_and _ (a := .unop .not rfl rfl (.simple (.local _))) rfl rfl) (fun h => ?_)
      fun h => ⟨rfl, .inl ⟨rfl, rfl, by simpa using h⟩⟩
    refine .decl (link st n true) (eval_link _ _ _) (.put f n false rfl rfl rfl (.put n f true rfl rfl rfl
      (.put _ f false rfl rfl rfl (.put f _ true rfl rfl rfl (.size ?_ ?_)))))
    all_goals simp only [size_put_link]
    · exact fun hc => ⟨by simpa using h, hc⟩
    · exact fun w hc => ⟨rfl, .inr ⟨rfl, by simpa using h, w, hc, rfl⟩⟩
  · rintro ⟨h, hw⟩ hq
    have hq := (insReq_iff _).1 hq h; have := CloseS.uintRange (len st)
    simp only [CloseS.ofInt?_uint, Semantics.uintBound, ite_eq_right_iff, reduceCtorEq, imp_false] at hw hq
    omega
  · rintro ⟨s1, H1, hp1, ⟨a, b, r, rest⟩, net1, sb1, tx1⟩ ⟨he, h⟩
    cases he
    refine (and_congr (insReq_iff _) (insEns_iff (Δ := []) ⟨s1, H1, hp1, (), net1, sb1, tx1⟩ s1 r net st f n)).2 ?_
    show (_ → (len st).1 < _) ∧ _
    rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, h, w, hw, rfl⟩
    · exact ⟨fun h' => absurd h' h, ⟨⟨nofun, fun h' => absurd h' h⟩, nofun, nofun, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩,
        fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · have hne : n ≠ f := fun e => h.1 (e ▸ h.2)
      have h0 := (not_present st f).1 h.1
      have : w.1 = _ := Decide.ofInt?_ival hw; have := CloseS.uintRange w
      have hs : len (inserted st n f w) = w := word_put_same _ _ rfl _
      refine ⟨fun _ => by omega, ⟨⟨fun _ => h, fun _ => rfl⟩, fun _ => ?_, fun _ hc => ?_, nofun⟩, fun k hk => ?_⟩
      · simp [link_inserted, hs, hne, hw]
      · have hcf : f ≠ link st n true := fun e => by rw [← e, h0.1] at hc; exact h0.2.2 (hc ▸ e.symm)
        simp [link_inserted, hcf]
      · simp +contextual [link_inserted, hk]
/-- **`remove`**: with `size` positive when a node is removed, it returns and `remEns` and `remFrame` hold; without, it reverts.
Links need not be consistent. -/
theorem remove_total : TotalSpec (call_part% 1 removeCall) (call_part% 2 removeCall) remReq remEns remFrame := by
  refine totalSpec_of_ends fun σ => ?_
  obtain ⟨st, H, hp, ⟨x, ⟨⟩⟩, net, sb, tx⟩ := σ
  refine ⟨(x ≠ zero ∧ Present st x) ∧ PrimTy.uint.ofInt? ((len st).1 - 1) = none, fun τ => τ.env.2.2 = (x, ()) ∧
    ((τ.env.2.1 = zero ∧ τ.storage = st ∧ ¬ (x ≠ zero ∧ Present st x)) ∨
      (τ.env.2.1 = x ∧ (x ≠ zero ∧ Present st x) ∧
        ∃ w, PrimTy.uint.ofInt? ((len st).1 - 1) = some w ∧ τ.storage = removed st x w)), ?_, ?_, ?_⟩
  · refine .decl (decide (Present st x)) (eval_present _ _) (.ite (decide (x = zero) || !decide (Present st x))
      (eval_or _ (eval_eq _ (c := .simple (.local _)) rfl rfl) (b := .unop .not rfl rfl (.simple (.local _))) rfl)
      (fun h => ⟨rfl, .inl ⟨rfl, rfl, fun h' => by simp [h'] at h⟩⟩) fun h => ?_)
    have h : x ≠ zero ∧ Present st x := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_iff] at h; exact h
    refine .decl (link st x false) (eval_link _ _ _) (.decl (link st x true) (eval_link _ _ _) (.put _ _ false rfl rfl rfl
      (.put _ _ true rfl rfl rfl (.del x false rfl rfl (.del x true rfl rfl (.size ?_ ?_))))))
    all_goals simp only [size_put_link]
    · exact fun hc => ⟨h, hc⟩
    · exact fun w hc => ⟨rfl, .inr ⟨rfl, h, w, hc, rfl⟩⟩
  · rintro ⟨h, hw⟩ hq
    have hq := (remReq_iff _).1 hq h; have := CloseS.uintRange (len st)
    simp only [CloseS.ofInt?_uint, Semantics.uintBound, ite_eq_right_iff, reduceCtorEq, imp_false] at hw hq
    omega
  · rintro ⟨s1, H1, hp1, ⟨a, r, rest⟩, net1, sb1, tx1⟩ ⟨he, h⟩
    cases he
    refine (and_congr (remReq_iff _) (remEns_iff (Δ := []) ⟨s1, H1, hp1, (), net1, sb1, tx1⟩ s1 r net st x)).2 ?_
    show (_ → 1 ≤ (len st).1) ∧ _
    rcases h with ⟨rfl, rfl, h⟩ | ⟨hr, h, w, hw, rfl⟩
    · exact ⟨fun h' => absurd h' h, ⟨fun h' => absurd h' h, fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩⟩,
        fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · obtain rfl : r = x := hr
      have : w.1 = _ := Decide.ofInt?_ival hw; have := CloseS.uintRange w
      have hs : len (removed st r w) = w := word_put_same _ _ rfl _
      refine ⟨fun _ => by omega, ⟨fun _ => ?_, fun h' => absurd h h'⟩, fun k hk => ?_⟩
      · simp +contextual [link_removed, hs, hw]
      · simp +contextual [link_removed, hk]

/-! ## Control: `remove` needs its `requires` -/
/-- The list `0 <-> 1` with `size == 0`, and the argument `1`. -/
def uncounted : State LinkedList [.val .uint] :=
  on (State.init LinkedList) (put (put (Storage.init LinkedList) (linkRef zero true) one) (linkRef zero false) one) (one, ())
/-- There `remReq` fails. -/
theorem not_remReq : ¬ holds uncounted remReq := by
  intro h
  have h := (remReq_iff _).1 h ⟨by decide, .inr (.inr (by simp [uncounted, link_put]))⟩
  simp only [uncounted, size_put_link] at h; exact absurd h (by decide)
/-- With `requires true`, no clauses make a total specification of `remove`: at `uncounted` it reverts. -/
theorem not_total_true {ens frame} : ¬ TotalSpec (call_part% 1 removeCall) (call_part% 2 removeCall) .tt ens frame :=
  TotalSpec.not_of_reverts uncounted trivial (remove_total.revert uncounted not_remReq)

/-! ## The port's box obligations -/
section Box
variable {Γ Δ Γ₁ Γ₂ : Ctx} {σ : State LinkedList Γ}
/-- An update that lands in `τ`, before the rest. -/
theorem holds_lands {U : Upd LinkedList Γ Δ} {φ : Fml LinkedList Δ} {τ : State LinkedList Δ} {g} (hU : U.applyV σ = some g)
    (hg : g.1.1 = τ.glob) (hl : ∀ {t} (i : Idx Δ t), g.2 t i = τ.getV i) (h : holds τ φ) : holds σ (.upd .box U φ) := by
  show Upd.afterT .box σ _ _
  rw [Upd.afterT_applyV, hU]
  exact fun σ' hg' hl' => State.eq_of_readsAs ⟨hg'.trans hg, fun i => (hl' i).trans (hl i)⟩ ▸ h
/-- `{old := storage}` and the callee's `{old := storage ‖ oldNet := net}`, before the rest. -/
theorem holds_old {x : Var} {φ : Fml LinkedList (.old :: Γ)} (h : holds (σ.push (t := .old) σ.storage) φ) :
    holds σ (.upd .box (.decl .nil x (.store (.app0 .storage))) φ) :=
  holds_lands rfl rfl (fun i => by cases i <;> rfl) h
@[inherit_doc holds_old] theorem holds_snap {φ : Fml LinkedList (Olds ++ Γ)} (h : holds σ.snap φ) : holds σ (.upd .box snapOld φ) :=
  holds_lands rfl rfl (fun i => by rcases i with _ | _ | _ <;> rfl) h
/-- A result declared at its default, before the rest. -/
theorem holds_declDflt {p : PrimTy} {x : Var} {P : Prog LinkedList (.val p :: Γ) Γ₁} {κ : Frames LinkedList Γ₁ Γ₂}
    {φ : Fml LinkedList Γ₂} (h : holds (σ.push (t := .val p) p.dflt) (.modal .box P κ φ)) :
    holds σ (.modal .box (.cons (.declLocal p x none) P) κ φ) := by
  rw [holds_modal_iff] at h ⊢; rwa [Prog.runSt_cons, Stmt.runSt_declLocal_none]
/-- A weakened formula, read back where it was written (`holds_wkD` is the other direction). -/
theorem holds_unwkD {h : Thin Δ Γ} {φ : Fml LinkedList Δ} (e : (φ.wkFO h).isSome = true) (hφ : holds σ (φ.wkD h)) :
    holds (σ.thin h) φ := by
  obtain ⟨ψ, hψ⟩ := Option.isSome_iff_exists.1 e
  rw [Fml.wkD, hψ] at hφ
  exact (holds_wkFO h φ hψ σ).1 hφ
/-- A program that ends, read at the state it ends in. -/
theorem box_ok {P : Prog LinkedList Γ Γ₁} {κ : Frames LinkedList Γ₁ Γ₂} {φ : Fml LinkedList Γ₂} (τ : State LinkedList Γ₂)
    (he : Prog.runFrames σ P κ = .ok τ) (h : holds τ φ) : holds σ (.modal .box P κ φ) := by
  show Modality.box.afterRunTR _ (Prog.runFrames σ P κ)
  rw [he]; exact ⟨h, nofun⟩
end Box
/-- The port's `T result; result = f(…);` by the contract rule at the box `h`, whose clauses are left as a premise. -/
local macro "use_total " p:term:max h:term : tactic => `(tactic|
  refine holds_old (holds_declDflt (holds_callContract (μ := .nonpayable)
    (show FunContract (.rets (.snoc .nil $p _)) _ .tt _ .box from $h) rfl rfl ⟨trivial, nofun⟩ ⟨holds_snap ?_, nofun⟩)))
/-- The port's nested `||`, as `Present` nests it. -/
theorem present_or {A B C : Prop} : ¬(¬¬(¬¬A ∧ ¬¬B) ∧ ¬C) ↔ ¬A ∨ ¬B ∨ C := by
  by_cases A <;> by_cases B <;> by_cases C <;> simp [*]
/-- **The port's box obligation of `insertAfter`**, from its total specification by the contract rule. -/
theorem insertAfter_box : ⊨ᶠ insertAfterTarget := by
  intro σ n f h1
  use_total .bool insertAfter_total.boxTrue
  intro st net sb r h0
  have hc := (insEns_iff (σ.havoc st net sb) st r σ.net σ.storage f n).1 (holds_unwkD rfl h0)
  refine box_ok (on (Γ := [.val .bool, .val .bool, .old, .val .uint, .val .uint]) (σ.havoc st net sb) st
    (r, r, σ.storage, f, n, σ.env)) rfl ?_
  have hq := show holds (on (Γ := [.val .uint, .val .uint]) σ σ.storage (f, n, σ.env)) _ from h1.2.2.2.2.2
  clear h0 h1
  revert hq hc; generalize σ.storage = s0; intro hc; read_clause
  obtain ⟨⟨⟨ha, hb⟩, h2, h3, h4⟩, -⟩ := hc
  have h4 := fun h => h4 (Bool.eq_false_iff.2 h)
  exact fun hq => ⟨⟨fun h => ⟨mt present_or.1 (ha h).1, present_or.2 (ha h).2⟩,
      fun h => hb ⟨mt present_or.2 h.1, present_or.1 h.2⟩⟩,
    fun h => ⟨(h2 h).1, h3 h hq⟩, fun h => ⟨(h2 h).2.2.1, (h2 h).2.1⟩, fun h => (h2 h).2.2.2,
    fun h => (h4 h).1, fun h k => ⟨(h4 h).2 k false, (h4 h).2 k true⟩⟩
/-- **The port's box obligation of `remove`**, from its total specification by the contract rule. -/
theorem remove_box : ⊨ᶠ removeTarget := by
  intro σ x h1
  use_total .uint remove_total.boxTrue
  intro st net sb r h0
  have hc := (remEns_iff (σ.havoc st net sb) st r σ.net σ.storage x).1 (holds_unwkD rfl h0)
  refine box_ok (on (Γ := [.val .uint, .val .uint, .old, .val .uint]) (σ.havoc st net sb) st (r, r, σ.storage, x, σ.env)) rfl ?_
  have hq := show holds (on (Γ := [.val .uint]) σ σ.storage (x, σ.env)) _ from h1.2.2.2
  clear h0 h1
  revert hq hc; generalize σ.storage = s0; intro hc; read_clause
  rintro ⟨⟨h0, hx⟩, -, hs⟩
  obtain ⟨h1, h2, h3, -, h4, h5⟩ := hc.1.1 ⟨h0, present_or.1 hx⟩
  exact ⟨h1, h4 hs.1, h5 hs.2, h2, h3⟩

end Solidity.Examples.TotalSpecs.LinkedList

/-- info: 'Solidity.Examples.TotalSpecs.LinkedList.insertAfter_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.LinkedList.insertAfter_total
/-- info: 'Solidity.Examples.TotalSpecs.LinkedList.remove_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.LinkedList.remove_total
/-- info: 'Solidity.Examples.TotalSpecs.LinkedList.not_total_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.LinkedList.not_total_true
/-- info: 'Solidity.Examples.TotalSpecs.LinkedList.insertAfter_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.LinkedList.insertAfter_box
/-- info: 'Solidity.Examples.TotalSpecs.LinkedList.remove_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.LinkedList.remove_box
