import Solidity.Examples.Benchmark.Tokens.ERC1155Supply
import Solidity.Examples.SumInvariants.Burnable
import Solidity.Examples.SumInvariants.PaymentSplitter
import Solidity.Examples.SumInvariants.WrappedEther
import Solidity.Semantics.RunFuel

/-!
# ERC1155Supply: the hook moves each supply by a filtered sum over the batch

Facts about the returning runs (`Prog.run`) of `_beforeTokenTransfer(holder, to, ids, amounts)` of
`Benchmark/Tokens/ERC1155Supply.lean`, unchanged. `batch ids amounts t i` is the sum of
`amounts[j]` over the indices `j < i` with `ids[j] = t`, on the words the run's memory holds
(`words`); `batch_succ` extends it by one index.

* `hook_effect`: the supply of every id `t` gains `batch` at `ids.length` if `holder` is zero and
  loses it if `to` is zero. `mint_adds` and `burn_subtracts` are the cases with one of them zero.
  The proof is by induction on the turns of each loop (`turns`, `At.mint`, `At.burn`).
* `transfer_keeps`, `absent_keeps`, `both_zero_keeps`: the runs and ids whose supply stays.
* `repeated_id`: for `ids = [1, 1]` the per-index reading of a mint is false.
* `hook_obligation_valid`: the formula of the port's `hook_obligation` is true in every state.

The port requires `ids.length == amounts.length`. No theorem here needs it: a run that enters a
loop and returns has read `amounts[j]` for every `j < ids.length`, and one that enters none moves
no supply. Reverted runs are not covered. `hook_obligation_valid` is about `Fml.Valid`; it is not
a derivation `⊢ hook_obligation`, which stays unknown.
-/

namespace Solidity.Examples.SumInvariants.ERC1155Supply
open MappingSum
attribute [local semireducible] Path.append Path.index
open Burnable (requireGe declValue read_value assignSubW enter steps)
open Solidity.Examples.Benchmark.Tokens.ERC1155Supply (ERC1155Supply hook_obligation)

/-! ## The filtered sum over two memory arrays -/
section Memory
variable {C : Contract} {Γ Γ₁ : Ctx} {σ : State C Γ}
/-- `uint[] memory`. -/
abbrev WordsTy : LTy := .mem (.array (.prim .uint))
/-- The words of an array in memory; none for an unset pointer. -/
def wordsAt {H : HTy} (heap : Heap H) : Option (HRef H (.array (.prim .uint))) → List Word
  | some r => MObj.elems .dyn (heap.get r)
  | none => []
/-- The words of the array a memory local points to. -/
def words (σ : State C Γ) (x : Idx Γ WordsTy) : List Word := wordsAt σ.heap (TEnv.get x σ.env)
/-- The whole memory. -/
abbrev memory (σ : State C Γ) : (H : HTy) × Heap H := ⟨σ.H, σ.heap⟩
/-- `amounts[j]` if `ids[j] = t`, else 0. -/
def term (ids amounts : List Word) (t : Word) (j : Nat) : Int :=
  if ids[j]? = some t then (amounts[j]?.map (·.val)).getD 0 else 0
/-- The sum of `amounts[j]` over the indices `j < i` with `ids[j] = t`. -/
def batch (ids amounts : List Word) (t : Word) (i : Nat) : Int := bsum (term ids amounts t) i
/-- Extension by one index. -/
theorem batch_succ {ids amounts : List Word} {i : Nat} {k a : Word} (hk : ids[i]? = some k)
    (ha : amounts[i]? = some a) (t : Word) :
    batch ids amounts t (i + 1) = batch ids amounts t i + if k = t then a.val else 0 := by
  unfold batch; rw [bsum_step]; unfold term; rw [hk, ha]; simp only [Option.some.injEq]; rfl
/-- An id that is not among the first `i` has the sum 0. -/
theorem batch_absent {ids amounts : List Word} {t : Word} {i : Nat}
    (h : ∀ j, j < i → ids[j]? ≠ some t) : batch ids amounts t i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold batch at ih ⊢; rw [bsum_step, ih fun j hj => h j (by omega)]; unfold term
    rw [if_neg (h i (by omega))]; rfl
variable {x : Idx Γ WordsTy} {i : Simple C Γ .uint}
/-- An array in memory has fewer than `2 ^ 256` words. -/
theorem words_lt : (words σ x).length < 2 ^ 256 := by
  unfold words wordsAt; split
  · exact Heap.len_dyn_lt _ _
  · decide
/-- A pointer that is read is set. -/
theorem pointer {R : RefTy} {y : Idx Γ (.mem R)} {hy : (Ty.ref R).mapFree = true} {r : HRef σ.H R}
    (h : (MPath.var y hy).mvalT σ = .ok r) : (some r : Option (HRef σ.H R)) = TEnv.get y σ.env := by
  unfold MPath.mvalT at h; split at h <;> cases h; rename_i h; exact h.symm
/-- A read `x[i]` that does not revert. -/
theorem word_read {hx : (Ty.ref (.array (.prim .uint))).mapFree = true} {v : Word}
    (h : (Val.readMem (.index .dyn (.var x hx) (.simple i))).evalT σ = .ok v) :
    (words σ x)[(i.evalT σ).val.toNat]? = some v := by
  obtain ⟨a, ha, h⟩ := tbind_ok_inv h; obtain ⟨r, hr, ha⟩ := tbind_ok_inv ha
  obtain ⟨n, hn, ha⟩ := tbind_ok_inv ha; cases hn; cases ha
  unfold words; rw [← pointer hr]; exact TRes.ofOpt_ok h
/-- The test `i < x.length`. -/
theorem below {b : Bool} {ha : BinOp.lt.accepts .uint = true} {hq : BinOp.lt.ret .uint = .bool}
    (h : (Val.binop .lt ha hq (.simple i) (.mlen (.var x rfl) rfl)).evalT σ = .ok b) :
    b = decide ((i.evalT σ).val < (words σ x).length) := by
  obtain ⟨n, hn, h⟩ := tbind_ok_inv h; cases hn; obtain ⟨m, hm, h⟩ := tbind_ok_inv h
  obtain ⟨r, hr, hm⟩ := tbind_ok_inv hm; cases hm; unfold words; rw [← pointer hr]; exact (Except.ok.inj h).symm
/-- The element `x[i]` in range, and the test `i < x.length`, as terms. -/
theorem element {v : Word}
    (h : (words σ x)[(i.evalT σ).val.toNat]? = some v) :
    (Val.readMem (.index .dyn (.var x rfl) (.simple i))).evalT σ = .ok v ∧
    (Val.binop .lt rfl rfl (.simple i) (.mlen (.var x rfl) rfl)).evalT σ = .ok true := by
  unfold words at h; cases hp : (TEnv.get x σ.env : Option (HRef σ.H (.array (.prim .uint)))) with
  | none => rw [hp] at h; cases h
  | some r =>
    rw [hp] at h
    have e : (MPath.var x rfl).mvalT σ = .ok r := by unfold MPath.mvalT; rw [hp]
    have hl := (List.getElem?_eq_some_iff.mp h).1; have h0 := (word_bounds (i.evalT σ)).1
    have h : σ.heap.readAddr (.index r .dyn (i.evalT σ)) = some v := h
    constructor
    · unfold Val.evalT MLoc.addrT; rw [e]
      change TRes.ofOpt (σ.heap.readAddr (.index r .dyn (i.evalT σ))) = _; rw [h]; rfl
    · unfold Val.evalT; change (Except.bind (Val.evalT σ (.mlen (.var x rfl) rfl)) _ : TRes _) = _
      unfold Val.evalT; rw [e]
      exact congrArg Except.ok (decide_eq_true (p := (i.evalT σ).val < ((MObj.elems .dyn (σ.heap.get r)).length : Int))
        (by change _ < (List.length (MObj.elems .dyn (σ.heap.get r)) : Nat) at hl; omega))
/-- Induction on the turns of a loop, for a predicate of the whole state. -/
theorem turns {c : Val C Γ .bool} {ext : Ext Γ Γ₁} {body : TStep C Γ Γ₁} {I : State C Γ → Prop}
    (hi : I σ) (h : ∀ t, I t → c.evalT t = .ok true → After t body fun u => I (u.drop ext)) :
    After σ (TRun.loop c ext body) fun u => I u ∧ c.evalT u = .ok false := by
  intro o hr; unfold TRun.loop at hr
  refine TLoop.run_induct (P := fun o : Out C σ.H Γ => I o.st)
    (Q := fun r => ∀ o, r = .ok o → I o.st ∧ c.evalT o.st = .ok false)
    hi (fun t ht => ?_) (fun _ h => nomatch h) o hr
  simp only [TLoop.step]
  cases hc : c.evalT t.st with
  | error => exact fun _ h => nomatch h
  | ok b =>
    cases b
    · exact fun _ h => by cases h; exact ⟨ht, hc⟩
    · dsimp only
      cases hb : body t.st with
      | error => exact fun _ h => nomatch h
      | ok u => exact h t.st ht hc u hb
end Memory

/-! ## The two loops -/
/-- `_totalSupply`. -/
abbrev supplies : MapSlot ERC1155Supply := ⟨"_totalSupply", rfl⟩
/-- The hook's frame: `amounts`, `ids`, `to` and `holder`, last parameter first. -/
abbrev Frame : Ctx := [WordsTy, WordsTy, .val .uint, .val .uint]
/-- A loop at counter `i`: memory and `to` as at entry, and each supply is `F` at `i`. -/
structure At (M : (H : HTy) × Heap H) (ids amounts : List Word) (to : Word) (F : Word → Nat → Int)
    (σ : State ERC1155Supply (.val .uint :: Frame)) : Prop where
  mem : memory σ = M
  hids : words σ (.there (.there .here)) = ids
  hamounts : words σ (.there .here) = amounts
  hto : TEnv.get (.there (.there (.there .here))) σ.env = to
  le : (TEnv.get .here σ.env : Word).val.toNat ≤ ids.length
  sum : ∀ t, readWord σ.storage (supplies.cell t) = F t (TEnv.get .here σ.env : Word).val.toNat
/-- One write at the supply of `k`. -/
theorem supply_save {s u : Storage ERC1155Supply} {k v : Word} (hs : s.save (supplies.cell k) (.prim v) = some u)
    (t : Word) : readWord u (supplies.cell t) = if k = t then v.val else readWord s (supplies.cell t) := by
  split
  · rename_i e; subst e; exact read_save hs
  · rename_i ne; apply read_frame _ hs
    unfold SRef.labels
    change Theory.diverges [.root "_totalSupply", .key ⟨.uint, k⟩] [.root "_totalSupply", .key ⟨.uint, t⟩] = true
    simp [Theory.diverges, ne]
/-- `++i` on a local word. -/
theorem increment {C : Contract} {Γ : Ctx} {σ : State C Γ} {R : State C Γ → Prop} {i : Idx Γ (.val .uint)}
    (h : ∀ v : Word, v.val = (TEnv.get i σ.env : Word).val + 1 → R (σ.setLocal i v)) :
    After σ (TRun.incDec .preInc (.local i)) R := by
  intro o hr; obtain ⟨x, hx, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨v, hv, he⟩ := tbind_ok_inv hx; cases he
  exact h v (Accounting.checked (TRes.ofOpt_ok hv))
/-- The next turn: the supply of `ids[i]` moved as `F` does from `i` to `i + 1`. -/
theorem At.next {M : (H : HTy) × Heap H} {ids amounts : List Word} {to : Word} {F : Word → Nat → Int}
    {σ : State ERC1155Supply (.val .uint :: Frame)} (h : At M ids amounts to F σ) {k v n : Word}
    {u : Storage ERC1155Supply} (hk : ids[(TEnv.get .here σ.env : Word).val.toNat]? = some k)
    (hF : ∀ t, F t ((TEnv.get .here σ.env : Word).val.toNat + 1) =
      if k = t then v.val else F t (TEnv.get .here σ.env : Word).val.toNat)
    (hs : σ.storage.save (supplies.cell k) (.prim v) = some u)
    (hn : n.val = (TEnv.get .here σ.env : Word).val + 1) :
    At M ids amounts to F ((σ.withStorage u).setLocal .here n) := by
  have h0 := (word_bounds (TEnv.get .here σ.env)).1
  have e : n.val.toNat = (TEnv.get .here σ.env : Word).val.toNat + 1 := by omega
  refine ⟨h.mem, h.hids, h.hamounts, h.hto, ?_, fun t => ?_⟩
  · change n.val.toNat ≤ _; rw [e]; exact (List.getElem?_eq_some_iff.mp hk).1
  · change readWord u _ = F t n.val.toNat; rw [e, hF, supply_save hs, h.sum]

/-- The counter as an index. -/
abbrev index (σ : State ERC1155Supply (.val .uint :: Frame)) : Nat := (TEnv.get .here σ.env : Word).val.toNat
section
variable {M : (H : HTy) × Heap H} {l m : List Word} {a : Word} {G : Word → Int}
  {σ : State ERC1155Supply (.val .uint :: Frame)} {k x v n : Word} {u : Storage ERC1155Supply}
/-- One turn of the mint loop: `_totalSupply[ids[i]] += amounts[i]; ++i`. -/
theorem At.mint (h : At M l m a (fun t i => G t + batch l m t i) σ) (hk : l[index σ]? = some k)
    (hx : m[index σ]? = some x) (hv : v.val = readWord σ.storage (supplies.cell k) + x.val)
    (hs : σ.storage.save (supplies.cell k) (.prim v) = some u)
    (hn : n.val = (TEnv.get .here σ.env : Word).val + 1) :
    At M l m a (fun t i => G t + batch l m t i) ((σ.withStorage u).setLocal .here n) := by
  refine h.next hk (fun t => ?_) hs hn; unfold index at hk hx
  have := h.sum k; rw [batch_succ hk hx]
  split
  · rename_i e; subst e; omega
  · omega
/-- One turn of the burn loop: the guard makes the unchecked subtraction exact. -/
theorem At.burn (h : At M l m a (fun t i => G t - batch l m t i) σ) (hk : l[index σ]? = some k)
    (hx : m[index σ]? = some x) (hg : x.val ≤ readWord σ.storage (supplies.cell k))
    (hv : v.val = (readWord σ.storage (supplies.cell k) - x.val) % Semantics.uintBound)
    (hs : σ.storage.save (supplies.cell k) (.prim v) = some u)
    (hn : n.val = (TEnv.get .here σ.env : Word).val + 1) :
    At M l m a (fun t i => G t - batch l m t i) ((σ.withStorage u).setLocal .here n) := by
  refine h.next hk (fun t => ?_) hs hn; unfold index at hk hx
  have := h.sum k; have := bounds σ.storage (supplies.cell k); have := (word_bounds x).1
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hv; rw [batch_succ hk hx]
  split
  · rename_i e; subst e; omega
  · omega
end

/-! ## The hook -/
/-- The program of `_beforeTokenTransfer(holder, to, ids, amounts)`, called from its
specification's context. -/
abbrev hook := sumCall[ERC1155Supply]{ _beforeTokenTransfer }
/-- The caller's locals: the snapshot `old`, then the parameters, last one first. -/
abbrev Args : Ctx := [.old, WordsTy, WordsTy, .val .uint, .val .uint]
section
variable (σ : State ERC1155Supply Args)
/-- The words of `amounts`. -/
abbrev amounts : List Word := words σ (.there .here)
/-- The words of `ids`. -/
abbrev ids : List Word := words σ (.there (.there .here))
/-- The recipient. -/
abbrev to : Word := TEnv.get (.there (.there (.there .here))) σ.env
/-- The parameter `holder` (`from` in the source). -/
abbrev holder : Word := TEnv.get (.there (.there (.there (.there .here)))) σ.env
/-- The supply of `t`. -/
abbrev supply (s : Storage ERC1155Supply) (t : Word) : Int := readWord s (supplies.cell t)
end
/-- The test `x == 0`. -/
theorem isZero {C : Contract} {Γ : Ctx} {σ : State C Γ} {i : Simple C Γ .uint} {b : Bool}
    {ha : BinOp.eqB.accepts .uint = true} {hq : BinOp.eqB.ret .uint = .bool} {h0 : PrimTy.uint.inRange 0 = true}
    (h : (Val.binop .eqB ha hq (.simple i) (.simple (.lit 0 h0))).evalT σ = .ok b) :
    b = decide ((i.evalT σ).val = 0) := (Except.ok.inj h).symm
/-- `if` with the value of its test. -/
theorem tested {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ} {R : State C Γ → Prop} {c : Val C Γ .bool}
    {a : Ext Γ Δ} {b : Ext Γ Ξ} {P : TStep C Γ Δ} {other : TStep C Γ Ξ}
    (yes : c.evalT σ = .ok true → After σ P (fun t => R (t.drop a)))
    (no : c.evalT σ = .ok false → After σ other (fun t => R (t.drop b))) :
    After σ (TRun.ite c a P b other) R := by
  intro o hr; obtain ⟨v, hv, h⟩ := tbind_ok_inv hr
  split at h <;> obtain ⟨x, hx, rfl⟩ := tmap_ok_inv h
  · rename_i e; exact yes (by rw [hv]; exact congrArg _ e) x hx
  · rename_i e; exact no (by rw [hv]; exact congrArg _ (Bool.eq_false_iff.mpr e)) x hx

/-- A memory local bound to the array another one points to. -/
theorem declAlias {C : Contract} {Γ : Ctx} {σ : State C Γ} {R : RefTy} {i : Idx Γ (.mem R)} {hx hm}
    {Q : State C (.mem R :: Γ) → Prop} (h : Q (σ.push (t := .mem R) (TEnv.get i σ.env))) :
    After σ (TRun.declMem R (some (.alias (.var i hx))) hm) Q := by
  intro o hr; obtain ⟨g, hg, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨r, hp, he⟩ := tbind_ok_inv hg; cases he; rw [← pointer hp] at h; exact h
/-- `m[k] += e` on a word mapping. -/
theorem credit {C : Contract} {Γ : Ctx} {σ : State C Γ} {R : State C Γ → Prop} {name : Name}
    {hm : C.rootType name = some MapTy} {k : Simple C Γ .uint} {e : Val C Γ .uint}
    (h : ∀ (a v : Word) u, e.evalT σ = .ok a →
      v.val = readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) + a.val →
      σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) (.prim v) = some u → R (σ.withStorage u)) :
    After σ (TRun.opAssign .add (.index .map (.loc (.root name hm)) k) e) R := by
  intro o hr; obtain ⟨a, ha, hr⟩ := tbind_ok_inv hr
  exact Operations.store (op := .add) (x := a) (fun v t hc hs => h a v t ha
    (Accounting.checked (x := readWord σ.storage _ + a.val) hc) hs) o hr

/-- Memory and `to` as at entry, and each supply is `G`. -/
structure Mid (M : (H : HTy) × Heap H) (ids amounts : List Word) (to : Word) (G : Word → Int)
    (σ : State ERC1155Supply Frame) : Prop where
  mem : memory σ = M
  hids : words σ (.there .here) = ids
  hamounts : words σ .here = amounts
  hto : TEnv.get (.there (.there .here)) σ.env = to
  sum : ∀ t, supply σ.storage t = G t
/-- A loop entered at counter 0. -/
theorem Mid.enter {M : (H : HTy) × Heap H} {l m : List Word} {a : Word} {G : Word → Int} {F : Word → Nat → Int}
    {σ : State ERC1155Supply Frame} (h : Mid M l m a G σ) (h0 : ∀ t, G t = F t 0) {z : Word} (hz : z.val = 0) :
    At M l m a F (σ.push (t := .val .uint) z) := by
  have e : z.val.toNat = 0 := by rw [hz]; rfl
  refine ⟨h.mem, h.hids, h.hamounts, h.hto, ?_, fun t => ?_⟩
  · change z.val.toNat ≤ _; omega
  · change _ = F t z.val.toNat; rw [e, ← h0]; exact h.sum t
/-- A loop left when its test fails, at counter `ids.length`. -/
theorem At.leave {M : (H : HTy) × Heap H} {l m : List Word} {a : Word} {F : Word → Nat → Int}
    {σ : State ERC1155Supply (.val .uint :: Frame)} (h : At M l m a F σ)
    (hc : false = decide ((TEnv.get .here σ.env : Word).val < (words σ (.there (.there .here))).length)) :
    Mid M l m a (fun t => F t l.length) (σ.drop (Ext.push .refl)) := by
  have h0 := (word_bounds (TEnv.get .here σ.env)).1
  have hc := of_decide_eq_false hc.symm; rw [h.hids] at hc; have := h.le
  have e : (TEnv.get .here σ.env : Word).val.toNat = l.length := by omega
  exact ⟨h.mem, h.hids, h.hamounts, h.hto, fun t => (h.sum t).trans (by rw [e])⟩

/-- What a returning run of the hook leaves: the supplies moved by the filtered sums over the
whole batch, and the snapshot, the words of `ids`, `to` and `holder` as they were. -/
structure Ran (σ : State ERC1155Supply Args) (u : State ERC1155Supply (Frame ++ Args)) : Prop where
  sum : ∀ t, supply u.storage t = supply σ.storage t
      + (if (holder σ).val = 0 then batch (ids σ) (amounts σ) t (ids σ).length else 0)
      - (if (to σ).val = 0 then batch (ids σ) (amounts σ) t (ids σ).length else 0)
  old : u.env.2.2.2.2.1 = σ.env.1
  ids : words u (.there (.there (.there (.there (.there (.there .here)))))) = ids σ
  to : u.env.2.2.2.2.2.2.2.1 = to σ
  holder : u.env.2.2.2.2.2.2.2.2.1 = holder σ
/-- A pointer is the same pointer after a step that leaves the memory. -/
theorem wordsAt_wk {H H' : HTy} {h : Heap H} {h' : Heap H'} (g : H <+: H')
    (e : (⟨H', h'⟩ : (H : HTy) × Heap H) = ⟨H, h⟩) (r : Option (HRef H (.array (.prim .uint)))) :
    wordsAt h' (LTy.TDenote.wk (C := ERC1155Supply) g WordsTy r) = wordsAt h r := by
  cases e; cases r <;> rfl

/-- The run of the hook, by one induction for each loop. -/
theorem hook_ran {σ : State ERC1155Supply Args} {o} (hr : Prog.run σ hook = .ok o) : Ran σ o.st := by
  refine steps (Q := Ran σ) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine declValue fun a ha => ?_; cases ha
  apply seq; refine declValue fun a ha => ?_; cases ha
  apply seq; apply declAlias; apply seq; apply declAlias
  apply seq; refine PaymentSplitter.weaken (Q := Ran σ) ?_ fun _ h => MappingSum.done h
  refine enter fun e he τ hτ => ?_
  obtain ⟨e₁, h₁, he⟩ := tbind_ok_inv he; obtain ⟨r, hr₁, he⟩ := tbind_ok_inv he; cases he
  obtain ⟨e₂, h₂, h₁⟩ := tbind_ok_inv h₁; obtain ⟨r', hr₂, h₁⟩ := tbind_ok_inv h₁; cases h₁; cases h₂
  rw [pointer hr₁, pointer hr₂] at hτ
  have start : Mid (memory σ) (ids σ) (amounts σ) (to σ) (supply σ.storage) τ := by
    subst hτ; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have hh : TEnv.get (.there (.there (.there .here))) τ.env = holder σ := by subst hτ; rfl
  refine PaymentSplitter.weaken (Q := Mid (memory σ) (ids σ) (amounts σ) (to σ) fun t => supply σ.storage t
      + (if (holder σ).val = 0 then batch (ids σ) (amounts σ) t (ids σ).length else 0)
      - (if (to σ).val = 0 then batch (ids σ) (amounts σ) t (ids σ).length else 0)) ?_
    fun u h g => ⟨h.sum, rfl, wordsAt_wk g h.mem _, rfl, rfl⟩
  generalize ids σ = l at start ⊢; generalize amounts σ = m at start ⊢
  generalize to σ = a at start ⊢; generalize holder σ = b at hh ⊢
  generalize supply σ.storage = G at start ⊢; generalize memory σ = M at start ⊢
  clear hτ
  apply seq
  refine PaymentSplitter.weaken (Q := Mid M l m a (fun t => G t + if b.val = 0 then batch l m t l.length else 0))
    (tested (fun hc => ?_) fun hc => ?_) fun τ start => ?_
  · have hb : (TEnv.get (.there (.there (.there .here))) τ.env : Word).val = 0 := of_decide_eq_true (isZero hc).symm
    rw [hh] at hb; simp only [hb, if_true]
    apply seq; refine declValue fun z hz => ?_; cases hz; apply seq
    refine PaymentSplitter.weaken (turns (I := At M l m a fun t i => G t + batch l m t i)
      (start.enter (fun t => (Int.add_zero _).symm) rfl) fun s hs hc => ?_)
      fun s h => MappingSum.done (h.1.leave (below h.2))
    apply seq; refine declValue fun k hk => ?_; have hk := word_read hk
    apply seq; refine credit fun x v u hx hv hu => ?_; have hx := word_read hx
    apply seq; refine increment fun n hn => MappingSum.done ?_
    exact hs.mint (hs.hids ▸ hk) (hs.hamounts ▸ hx) hv hu hn
  · have hb : ¬(TEnv.get (.there (.there (.there .here))) τ.env : Word).val = 0 := of_decide_eq_false (isZero hc).symm
    rw [hh] at hb; simp only [hb, if_false, Int.add_zero]; exact MappingSum.done start
  · generalize hG : (fun t => G t + if b.val = 0 then batch l m t l.length else 0) = G' at start
    simp only [congrFun hG]; clear hG hh
    apply seq; refine PaymentSplitter.weaken (tested (fun hc => ?_) fun hc => ?_) fun _ h => MappingSum.done h
    · have hb : (TEnv.get (.there (.there .here)) τ.env : Word).val = 0 := of_decide_eq_true (isZero hc).symm
      rw [start.hto] at hb; simp only [hb, if_true]
      apply seq; refine declValue fun z hz => ?_; cases hz; apply seq
      refine PaymentSplitter.weaken (turns (I := At M l m a fun t i => G' t - batch l m t i)
        (start.enter (fun t => (Int.sub_zero _).symm) rfl) fun s hs hc => ?_)
        fun s h => MappingSum.done (h.1.leave (below h.2))
      apply seq; refine declValue fun k hk => ?_; have hk := word_read hk
      apply seq; refine declValue fun x hx => ?_; have hx := word_read hx
      apply seq; refine declValue fun w hw => ?_; have hw := read_value Operations.resolve hw
      apply seq; refine requireGe fun hg => ?_
      apply seq; refine assignSubW Operations.resolve fun v u hv hu => ?_
      apply seq; refine increment fun n hn => MappingSum.done ?_
      exact hs.burn (hs.hids ▸ hk) (hs.hamounts ▸ hx) (hw ▸ hg) (hw ▸ hv) hu hn
    · have hb : ¬(TEnv.get (.there (.there .here)) τ.env : Word).val = 0 := of_decide_eq_false (isZero hc).symm
      rw [start.hto] at hb; simp only [hb, if_false, Int.sub_zero]; exact MappingSum.done start
/-- **The hook.** A returning run adds the filtered sum over the whole batch to the supply of
every id if `holder` is zero, and subtracts it if `to` is zero. -/
theorem hook_effect {σ : State ERC1155Supply Args} {o} (hr : Prog.run σ hook = .ok o) (t : Word) :
    supply o.st.storage t = supply σ.storage t
      + (if (holder σ).val = 0 then batch (ids σ) (amounts σ) t (ids σ).length else 0)
      - (if (to σ).val = 0 then batch (ids σ) (amounts σ) t (ids σ).length else 0) := (hook_ran hr).sum t

/-! ## Consequences for a returning run -/
section
variable {σ : State ERC1155Supply Args} {o : Out ERC1155Supply σ.H _} (hr : Prog.run σ hook = .ok o) (t : Word)
include hr
/-- A mint adds the filtered sum over the whole batch. -/
theorem mint_adds (hh : (holder σ).val = 0) (ht : (to σ).val ≠ 0) :
    supply o.st.storage t = supply σ.storage t + batch (ids σ) (amounts σ) t (ids σ).length := by
  rw [hook_effect hr, if_pos hh, if_neg ht, Int.sub_zero]
/-- A burn subtracts it. -/
theorem burn_subtracts (hh : (holder σ).val ≠ 0) (ht : (to σ).val = 0) :
    supply o.st.storage t = supply σ.storage t - batch (ids σ) (amounts σ) t (ids σ).length := by
  rw [hook_effect hr, if_neg hh, if_pos ht, Int.add_zero]
/-- A plain transfer keeps every supply. -/
theorem transfer_keeps (hh : (holder σ).val ≠ 0) (ht : (to σ).val ≠ 0) :
    supply o.st.storage t = supply σ.storage t := by
  rw [hook_effect hr, if_neg hh, if_neg ht, Int.add_zero, Int.sub_zero]
/-- An id that is not in `ids` keeps its supply. -/
theorem absent_keeps (h : t ∉ ids σ) : supply o.st.storage t = supply σ.storage t := by
  rw [hook_effect hr, batch_absent fun j _ e => h (List.mem_of_getElem? e)]
  simp only [ite_self, Int.add_zero, Int.sub_zero]
/-- With `holder` and `to` both zero the two loops cancel. -/
theorem both_zero_keeps (hh : (holder σ).val = 0) (ht : (to σ).val = 0) :
    supply o.st.storage t = supply σ.storage t := by
  rw [hook_effect hr, if_pos hh, if_pos ht, Int.add_sub_cancel]
end

/-! ## Control: a repeated id -/
private def word (n : Nat) : Word := uintOfNat n
private def arr (H : HTy) (l : List Word) (h : l.length < 2 ^ 256) : MObj H (.array (.prim .uint)) := ⟨l, h⟩
/-- Mint to 5 of `ids = [1, 1]`, `amounts = [2, 3]`, from the initial storage. -/
private def repeated : State ERC1155Supply Args :=
  let H : HTy := [.array (.prim .uint), .array (.prim .uint)]
  { storage := Storage.init _, H := H
    heap := (arr H [word 1, word 1] (by decide), arr H [word 2, word 3] (by decide), ())
    env := (Storage.init _, some ⟨1, rfl⟩, some ⟨0, rfl⟩, word 5, word 0, ()) }
/-- The per-index reading of a mint: `ids[j]` gains `amounts[j]`. -/
def PerIndex (σ : State ERC1155Supply Args) (s : Storage ERC1155Supply) : Prop :=
  ∀ (j : Nat) (k a : Word), (ids σ)[j]? = some k → (amounts σ)[j]? = some a →
    supply s k = supply σ.storage k + a.val
/-- With the repeated id 1 the per-index reading is false; the filtered sum is the change. -/
theorem repeated_id : ∃ (σ : State ERC1155Supply Args) (o : _), Prog.run σ hook = .ok o ∧
    (ids σ).map (·.val) = [1, 1] ∧ (amounts σ).map (·.val) = [2, 3] ∧
    (ids σ).length = (amounts σ).length ∧ (holder σ).val = 0 ∧ (to σ).val ≠ 0 ∧ ¬ PerIndex σ o.st.storage ∧
    ∀ t, supply o.st.storage t = supply σ.storage t + batch (ids σ) (amounts σ) t (ids σ).length := by
  have h : (Prog.runF 3 hook repeated).toBool = true := by decide +kernel
  have hr : Prog.run repeated hook = Prog.runF 3 hook repeated :=
    ((Prog.runF_approx 3 hook repeated).eq fun e => by rw [e] at h; cases h).symm
  cases e : Prog.runF 3 hook repeated with
  | error => rw [e] at h; cases h
  | ok o =>
    rw [e] at hr
    have add := fun t => mint_adds hr t (by decide +kernel) (by decide +kernel)
    refine ⟨repeated, o, hr, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun hp => ?_, add⟩
    have h1 := hp 0 (word 1) (word 2) (by decide +kernel) (by decide +kernel)
    rw [add, show batch (ids repeated) (amounts repeated) (word 1) (ids repeated).length = 5 by decide +kernel,
      show (word 2).val = 2 by decide +kernel] at h1
    omega

/-! ## The port's obligation -/
/-- The formula of `hook_obligation`, clause for clause, is true in every state: its box is about
returning runs, `transfer_keeps` gives the first clause and `absent_keeps` the second. -/
theorem hook_obligation_valid : Fml.Valid hook_obligation := by
  intro σ₀
  unfold hook_obligation
  intro a b c d _
  show Upd.afterT _ _ _ _
  unfold Upd.afterT
  split
  · exact .inl trivial
  intro τ hL
  rename_i g hg
  have hold : some (State.storage _) = some τ.env.1 := hL.2.2 .here
  cases hg
  have hs : τ.storage = _ := congrArg (fun s : State ERC1155Supply [] => s.storage) hL.2.1
  have hold : τ.env.1 = τ.storage := (Option.some.inj hold).symm.trans hs.symm
  refine Solidity.MappingSum.Runs.box_of_runs rfl fun o hr => ?_
  have h := hook_ran hr
  have same (t : Word) (e : supply o.st.storage t = supply τ.storage t) :
      holds (o.st.push (t := .val .uint) t) (.eq
        (.app2 .find (.app0 .storage) (.app2 (.at .map) (.app0 (.root "_totalSupply" rfl)) (.pvV .here)))
        (.app2 .find (.pvS (.there (.there (.there (.there (.there .here))))))
          (.app2 (.at .map) (.app0 (.root "_totalSupply" rfl)) (.pvV .here)))) := by
    obtain ⟨u, hu, eu⟩ := Runs.eval_find (σ := o.st.push (t := .val .uint) t) (st := .app0 .storage)
      (l := .app2 (.at .map) (.app0 (.root "_totalSupply" rfl)) (.pvV .here)) (p := supplies.cell t)
      rfl rfl (supplies.total _ t)
    obtain ⟨w, hw, ew⟩ := Runs.eval_find (σ := o.st.push (t := .val .uint) t)
      (st := .pvS (.there (.there (.there (.there (.there .here))))))
      (l := .app2 (.at .map) (.app0 (.root "_totalSupply" rfl)) (.pvV .here)) (p := supplies.cell t)
      (congrArg some (h.old.trans hold)) rfl (supplies.total _ t)
    exact (holds_eq_of_eval hu hw).mpr (Subtype.ext (eu.trans (e.trans ew.symm)))
  refine ⟨fun hc t => same t ?_, fun t hc => same t ?_⟩
  · exact transfer_keeps hr t
      (fun e => hc.1 ((holds_eq_pvV_lit _ _ _).mpr (h.holder.trans (Subtype.ext e))))
      (fun e => hc.2 ((holds_eq_pvV_lit _ _ _).mpr (h.to.trans (Subtype.ext e))))
  · refine absent_keeps hr t fun ht => ?_
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem ht
    have hb : j < 2 ^ 256 := Nat.lt_trans hj words_lt
    have e : (words o.st (.there (.there (.there (.there (.there (.there .here)))))))[j]? = some t := by
      rw [h.ids]; exact List.getElem?_eq_some_iff.mpr ⟨hj, e⟩
    obtain ⟨h1, h2⟩ := element (σ := (o.st.push (t := .val .uint) t).push (t := .val .uint) (lenU j hb))
      (x := .there (.there (.there (.there (.there (.there (.there (.there .here)))))))) (i := .local .here) e
    exact hc (lenU j hb) (holds_isBool_lower _ _ h2) ((holds_eq_of_eval (Val.lower_eval_ok _ _ h1) rfl).mpr rfl)

/-- info: 'Solidity.Examples.SumInvariants.ERC1155Supply.batch_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms batch_succ
/-- info: 'Solidity.Examples.SumInvariants.ERC1155Supply.hook_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hook_effect
/-- info: 'Solidity.Examples.SumInvariants.ERC1155Supply.mint_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_adds
/-- info: 'Solidity.Examples.SumInvariants.ERC1155Supply.burn_subtracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms burn_subtracts
/-- info: 'Solidity.Examples.SumInvariants.ERC1155Supply.transfer_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer_keeps
/-- info: 'Solidity.Examples.SumInvariants.ERC1155Supply.absent_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms absent_keeps
/-- info: 'Solidity.Examples.SumInvariants.ERC1155Supply.both_zero_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms both_zero_keeps
/-- info: 'Solidity.Examples.SumInvariants.ERC1155Supply.repeated_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms repeated_id
/-- info: 'Solidity.Examples.SumInvariants.ERC1155Supply.hook_obligation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hook_obligation_valid
end Solidity.Examples.SumInvariants.ERC1155Supply
