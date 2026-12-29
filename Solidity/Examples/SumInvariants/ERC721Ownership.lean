import Solidity.Calculus.Sum.Syntax
import Solidity.Examples.Benchmark.Tokens.ERC721
import Solidity.Examples.SumInvariants.Accounting

/-!
# ERC721: a holder's balance is the number of token ids it owns

The ERC721 port leaves the agreement of `_balanceOf` with the number of owned ids as an
unknown aggregate invariant, for want of a count term. `count` is that term: the bounded
sum `bsum` of `Calculus/Sum/Spec.lean` over every word key, of 1 where the cell holds the
address and 0 elsewhere. The model types an address as `uint`, so `_ownerOf` and
`_balanceOf` are both a `MapSlot` as they stand (`owners`, `balances`).

`count_save` is the update law, for any contract; `count_old`, `count_new`, `count_same`
and `count_other` are its four cases. `Owned` is the invariant. It leaves out address 0,
which is the owner recorded for an unowned id: at deployment its count is `2^256`
(`initial_zero`), which no balance can hold. `initial` proves the invariant of the initial
storage; `transferFrom`, `mint`, `burn`, `approve` and `setApprovalForAll` prove that
every committed call keeps it, also where `holder` is `to`.

Under the invariant an owner other than 0 has a positive balance (`owner_pos`), and an
address other than 0 with balance 0 owns nothing (`owns_none`). The next theorems are about
calls whose guards pass. For `_burn` the id has an owner other than 0. For `_mint` the id is
unowned and `to` is not 0. For `transferFrom` the holder is the recorded owner, `to` is not 0
and the sender is `allowed`: the holder itself, an operator of the holder, or approved for the
id. For such a call, `burn_ends`, `mint_ends` and `transfer_ends` give both outcomes without
the invariant: it commits, or it reverts because a balance is 0 before the debit or `2^256 - 1`
before the credit. With the invariant `burn_commits` excludes the revert, and so does
`transfer_commits` for the debit if the holder is not 0. That premise is needed: `zero_control`
is a call at deployment for an unowned id with holder 0, sent by address 0, which passes the
guards and reverts at the debit. The invariant does not exclude the overflow of the credit.
For an address other than 0 that does not hold the id, it happens exactly when the address
holds every other id (`overflow`), so `mint_commits` and `transfer_commits` are equivalences.
`mint_control` is a store with the invariant on which `_mint` reverts, and `burn_control` is a
store without it on which `_burn` of an existing id reverts.

`Keeps` speaks of committed runs only. A reachable overflow is not claimed. The bound `2^256` stays symbolic.
-/
namespace Solidity.Examples.SumInvariants.ERC721Ownership
open MappingSum Operations Accounting
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
variable {C : Contract} {s t : Storage C}

/-- 1 when the two words are equal, 0 otherwise. -/
def one (x y : Word) : Int := if x = y then 1 else 0
/-- The word a cell holds. -/
def word (s : Storage C) (p : SRef C (.prim .uint)) : Word := ⟨readWord s p, decide_eq_true (bounds s p)⟩
/-- The number of keys whose cell holds `a`. -/
def count (m : MapSlot C) (s : Storage C) (a : Word) : Int :=
  bsum (extend fun k => one (word s (m.cell k)) a) (2^256)
/-- `address(0)`. -/
abbrev zero : Word := PrimTy.dflt .uint

section
variable (m : MapSlot C) {k v : Word}
/-- A write at one key leaves the others. -/
theorem read_key {j : Word} {m : MapSlot C} (ne : k ≠ j) (h : s.save (m.cell k) (.prim v) = some t) :
    readWord t (m.cell j) = readWord s (m.cell j) := by
  apply read_frame _ h; unfold SRef.labels
  change Theory.diverges [.root m.name, .key ⟨.uint, k⟩] [.root m.name, .key ⟨.uint, j⟩] = true
  simp [Theory.diverges, ne]
/-- The update law: the overwritten word loses one key and the new word gains one. -/
theorem count_save (h : s.save (m.cell k) (.prim v) = some t) (a : Word) :
    count m t a = count m s a - one (word s (m.cell k)) a + one v a := by
  have e := bsum_replace (f := extend fun j => one (word s (m.cell j)) a)
    (g := extend fun j => one (word t (m.cell j)) a) (k := k.val.toNat) (fun i hi => by
      unfold extend; split
      · rename_i hlt
        have ne : k ≠ ⟨i, PrimTy.inRange_uint_of_lt hlt⟩ := by
          intro e; apply hi; rw [e]; exact (Int.toNat_natCast i).symm
        exact congrArg (one · a) (Subtype.ext (read_key ne h))
      · rfl) (2^256)
  have hk := word_bounds k; unfold Semantics.uintBound at hk
  rw [if_pos (by omega), extend_word, extend_word] at e
  rw [show word t (m.cell k) = v from Subtype.ext (read_save h)] at e
  exact e
theorem one_self (x : Word) : one x x = 1 := if_pos rfl
theorem one_ne {x y : Word} (h : x ≠ y) : one x y = 0 := if_neg h
/-- The old owner loses one id if the word written is another address. -/
theorem count_old (h : s.save (m.cell k) (.prim v) = some t) (ne : v ≠ word s (m.cell k)) :
    count m t (word s (m.cell k)) = count m s (word s (m.cell k)) - 1 := by
  rw [count_save m h, one_self, one_ne ne, Int.add_zero]
/-- The new owner gains one id if it was not the owner already. -/
theorem count_new (h : s.save (m.cell k) (.prim v) = some t) (ne : v ≠ word s (m.cell k)) :
    count m t v = count m s v + 1 := by
  rw [count_save m h, one_self, one_ne ne.symm, Int.sub_zero]
/-- Writing the owner already there changes no count. -/
theorem count_same (h : s.save (m.cell k) (.prim v) = some t) (e : v = word s (m.cell k)) (a : Word) :
    count m t a = count m s a := by rw [count_save m h, ← e]; omega
/-- Any other address keeps its count. -/
theorem count_other (h : s.save (m.cell k) (.prim v) = some t) {a : Word} (old : word s (m.cell k) ≠ a)
    (new : v ≠ a) : count m t a = count m s a := by
  rw [count_save m h, one_ne old, one_ne new, Int.sub_zero, Int.add_zero]
/-- A write under one root leaves the words under another. -/
theorem read_root {p : SRef C (.prim .uint)} {T : Ty} {r : SRef C T} {x : SVal T} (ne : r.root ≠ p.root)
    (hs : s.save r x = some t) : readWord t p = readWord s p := by
  apply read_frame _ hs; rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact ne
/-- A write under another root leaves every count. -/
theorem count_frame {T : Ty} {r : SRef C T} {x : SVal T} (ne : r.root ≠ m.name)
    (hs : s.save r x = some t) (a : Word) : count m t a = count m s a := by
  unfold count; congr 2; funext j; exact congrArg (one · a) (Subtype.ext (read_root ne hs))
theorem read_init (k : Word) : readWord (Storage.init C) (m.cell k) = 0 := by
  unfold readWord Storage.find Storage.init; dsimp only [MapSlot.cell]
  have hd : SVal.dflt MapTy = .map .nil (.prim (PrimTy.dflt .uint)) := rfl
  rw [SFields.dflt_get m.typed, hd, SVal.find_key, SMap.toList_nil]; rfl
theorem word_init (k : Word) : word (Storage.init C) (m.cell k) = zero := Subtype.ext (read_init m k)
end
theorem bsum_mono {f g : Nat → Int} (n : Nat) (h : ∀ i, i < n → f i ≤ g i) : bsum f n ≤ bsum g n := by
  induction n with
  | zero => rw [bsum_empty, bsum_empty]; exact Int.le_refl _
  | succ n ih =>
    rw [bsum_step, bsum_step]; exact Int.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))
theorem bsum_one (n : Nat) : bsum (fun _ => 1) n = n := by
  induction n with | zero => exact bsum_empty _ | succ n ih => rw [bsum_step, ih]; rfl
/-- No key holds `a`. -/
theorem count_none (m : MapSlot C) {a : Word} (h : ∀ k, word s (m.cell k) ≠ a) : count m s a = 0 := by
  unfold count; refine Eq.trans ?_ (bsum_zero (2^256)); congr 1
  funext i; unfold extend; split; exact one_ne (h _); rfl
/-- Every key holds `a`. -/
theorem count_all (m : MapSlot C) {a : Word} (h : ∀ k, word s (m.cell k) = a) :
    count m s a = ((2^256 : Nat) : Int) := by
  have e : ∀ i, i < 2^256 → extend (fun k => one (word s (m.cell k)) a) i = 1 := by
    intro i hi; unfold extend; rw [dif_pos hi]; exact (congrArg (one · a) (h _)).trans (one_self a)
  exact Int.le_antisymm
    (Int.le_trans (bsum_mono _ fun i hi => Int.le_of_eq (e i hi)) (Int.le_of_eq (bsum_one _)))
    (Int.le_trans (Int.le_of_eq (bsum_one _).symm) (bsum_mono _ fun i hi => Int.le_of_eq (e i hi).symm))

variable {Γ : Ctx} {σ : State C Γ} {R : State C Γ → Prop}
/-! ## Committed steps, continued from `Calculus/Sum/Rules.lean` -/

/-- `require(c)`. -/
theorem guard {c : Val C Γ .bool} (h : c.evalT σ = .ok (true : Bool) → R σ) : After σ (TRun.require c) R := by
  intro o hr; obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr
  split at hr
  · rename_i e; cases hr; apply h; rw [hv]; exact congrArg _ e
  · cases hr
/-- `m[k]++`. -/
theorem bump {name : Name} {hm : C.rootType name = some MapTy} {k : Simple C Γ .uint}
    (h : ∀ (v : Word) t, v.val = readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) + 1 →
      σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.incDec .postInc (.index .map (.loc (.root name hm)) k)) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr; cases hr
  change bumpStoreT σ .postInc ((MapSlot.mk name hm).cell (k.evalT σ)) = _ at hx
  obtain ⟨old, ho, hx⟩ := tbind_ok_inv hx; obtain ⟨v, hv, hx⟩ := tbind_ok_inv hx
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hx; cases he
  apply h v t _ (TRes.ofOpt_ok ht); unfold readWord; rw [TRes.ofOpt_ok ho]
  cases old; exact checked (TRes.ofOpt_ok hv)
/-- `l = e` at a word. -/
theorem assign {p : PrimTy} {l : Loc C Γ (.prim p)} {e : Val C Γ p}
    (h : ∀ r v t, l.resolveT σ = .ok r → e.evalT σ = .ok v →
      σ.storage.save r (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l (.val e)) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr; obtain ⟨r, hr', hr⟩ := tbind_ok_inv hr
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he; obtain ⟨v, hv, he⟩ := tbind_ok_inv hx; cases he
  exact h r v t hr' hv (TRes.ofOpt_ok ht)
/-- `delete l` at a word. -/
theorem erase {p : PrimTy} {l : Loc C Γ (.prim p)}
    (h : ∀ r t, l.resolveT σ = .ok r → σ.storage.save r (.prim (PrimTy.dflt p)) = some t →
      R (σ.withStorage t)) :
    After σ (TRun.delete l) R := by
  intro o hr; obtain ⟨r, hr', hr⟩ := tbind_ok_inv hr
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨old, _, hs⟩ := Option.bind_eq_some_iff.1 (TRes.ofOpt_ok ht); cases old
  exact h r t hr' (by simpa only [SVal.defaultOf_prim] using hs)
/-- The root of `m[k]`. -/
theorem root {name : Name} {V : Ty} {hm : C.rootType name = some (.ref (.mapping .uint V))} {k : Val C Γ .uint} {r}
    (h : (Loc.index .map (.loc (.root name hm)) k).resolveT σ = .ok r) : r.root = name := by
  obtain ⟨b, hb, h⟩ := tbind_ok_inv h; obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h; cases h; cases hb; rfl
/-- The root of `m[j][k]`. -/
theorem root₂ {name : Name} {V : Ty} {hm : C.rootType name = some (.ref (.mapping .uint (.ref (.mapping .uint V))))}
    {j k : Val C Γ .uint} {r}
    (h : (Loc.index .map (.loc (.index .map (.loc (.root name hm)) j)) k).resolveT σ = .ok r) : r.root = name := by
  obtain ⟨b, hb, h⟩ := tbind_ok_inv h; obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h; cases h; exact root (hm := hm) (k := j) hb
/-- A call whose body leaves the storage: the caller's locals survive it. -/
theorem helper {Δ ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} {Q : State C Δ → Prop}
    (h : ∀ t, After t body (fun u => u.storage = t.storage))
    (rest : ∀ (u : State C Γf) (e : σ.H <+: u.H) v, u.storage = σ.storage →
      Q (u.withEnv (ret.leaveT (TEnv.wk e Γ σ.env) v))) :
    After σ (TRun.call args ret ext body) Q := by
  intro o hr; obtain ⟨a, _, ha⟩ := tbind_ok_inv hr
  obtain ⟨x, hx, he⟩ := tbind_ok_inv ha; cases he
  exact rest _ _ _ ((h _ x hx).trans (CallRet.enterT_storage ..))

/-! ## The invariant, for an owner mapping and a balance mapping of any contract -/

/-- Every address but 0 has as balance the number of ids it owns. -/
def Owned (own bal : MapSlot C) (s : Storage C) : Prop :=
  ∀ a, a ≠ zero → readWord s (bal.cell a) = count own s a
/-- The invariant between two writes: each balance but that of address 0 is off by `d`. -/
def Gap (own bal : MapSlot C) (s : Storage C) (d : Word → Int) : Prop :=
  ∀ a, a ≠ zero → readWord s (bal.cell a) = count own s a + d a

section
variable {own bal : MapSlot C} {d : Word → Int} {k v : Word}
theorem gapBalance {e : Int} (ne : bal.name ≠ own.name) (h : Gap own bal s d)
    (hv : v.val = readWord s (bal.cell k) + e) (hs : s.save (bal.cell k) (.prim v) = some t) :
    Gap own bal t (fun a => d a + e * one k a) := by
  intro a ha; rw [count_frame own ne hs]
  by_cases eq : k = a
  · subst eq; rw [read_save hs, hv, h k ha]; simp only [one, if_true]; omega
  · rw [read_key eq hs, h a ha]; simp only [one, if_neg eq]; omega
theorem gapOwner (ne : bal.name ≠ own.name) (h : Gap own bal s d) (hs : s.save (own.cell k) (.prim v) = some t) :
    Gap own bal t (fun a => d a + one (word s (own.cell k)) a - one v a) := by
  intro a ha; rw [count_save own hs, read_root ne.symm hs, h a ha]; simp only []; omega
theorem owned_frame {T : Ty} {r : SRef C T} {x : SVal T} (ho : r.root ≠ own.name) (hb : r.root ≠ bal.name)
    (h : Owned own bal s) (hs : s.save r x = some t) : Owned own bal t := by
  intro a ha; rw [count_frame own ho hs, read_root hb hs, h a ha]
end

/-- The word an evaluated `m[k]` gives. -/
theorem read_eq {name : Name} {hm : C.rootType name = some MapTy} {k : Simple C Γ .uint} {v : Word}
    (h : (Val.read (.index .map (.loc (.root name hm)) (.simple k))).evalT σ = .ok v) :
    word σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) = v := by
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h; cases hr; obtain ⟨x, hx, h⟩ := tbind_ok_inv h; cases h
  apply Subtype.ext; change readWord _ _ = _; unfold readWord
  rw [show σ.storage.find ((MapSlot.mk name hm).cell (k.evalT σ)) = _ from TRes.ofOpt_ok hx]; cases x; rfl
/-- A local bound to the value of `e`. -/
theorem declare {p : PrimTy} {e : Val C Γ p} {Q : State C (.val p :: Γ) → Prop}
    (h : ∀ v : p.Denote, e.evalT σ = .ok v → Q (σ.push (t := .val p) v)) :
    After σ (TRun.declLocal p (some e)) Q := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv
theorem equal {ha : BinOp.eqB.accepts .uint = true} {hq : BinOp.eqB.ret .uint = .bool} {a b : Val C Γ .uint}
    (h : (Val.binop .eqB ha hq a b).evalT σ = .ok (true : Bool)) :
    ∃ x, a.evalT σ = .ok x ∧ b.evalT σ = .ok x := by
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h; obtain ⟨y, hy, h⟩ := tbind_ok_inv h
  have e : decide (x.val = y.val) = true := Except.ok.inj h
  exact ⟨x, hx, Subtype.ext (of_decide_eq_true e) ▸ hy⟩
theorem settle {own bal : MapSlot C} {d : Word → Int} (h : Gap own bal s d) (hd : ∀ a, a ≠ zero → d a = 0) :
    Owned own bal s := by intro a ha; rw [h a ha, hd a ha, Int.add_zero]
theorem start {own bal : MapSlot C} (h : Owned own bal s) : Gap own bal s (fun _ => 0) := by
  intro a ha; rw [h a ha, Int.add_zero]
section
variable {own bal : MapSlot C} {u w : Storage C} {o to id v v' : Word}
  (ne : bal.name ≠ own.name) (h : Owned own bal s)
include ne h
/-- `_mint`: credit, then record the owner. -/
theorem gain (ho : word s (own.cell id) = zero) (hv : v.val = readWord s (bal.cell to) + 1)
    (hs : s.save (bal.cell to) (.prim v) = some t) (hu : t.save (own.cell id) (.prim to) = some u) :
    Owned own bal u := by
  refine settle (gapOwner ne (gapBalance ne (start h) hv hs) hu) fun a ha => ?_
  have e : word t (own.cell id) = zero := (Subtype.ext (read_root ne hs)).trans ho
  rw [e, one_ne ha.symm]; omega
/-- `_burn`: debit, then clear the owner. -/
theorem lose (ho : word s (own.cell id) = o) (hv : v.val = readWord s (bal.cell o) - 1)
    (hs : s.save (bal.cell o) (.prim v) = some t) (hu : t.save (own.cell id) (.prim zero) = some u) :
    Owned own bal u := by
  refine settle (gapOwner ne (gapBalance (e := -1) ne (start h) hv hs) hu) fun a ha => ?_
  have e : word t (own.cell id) = o := (Subtype.ext (read_root ne hs)).trans ho
  rw [e, one_ne ha.symm]; omega
/-- `transferFrom`: debit `o`, credit `to`, record the owner; `o` may be `to`. -/
theorem move (ho : word s (own.cell id) = o) (hv : v.val = readWord s (bal.cell o) - 1)
    (hs : s.save (bal.cell o) (.prim v) = some t) (hv' : v'.val = readWord t (bal.cell to) + 1)
    (hu : t.save (bal.cell to) (.prim v') = some u) (hw : u.save (own.cell id) (.prim to) = some w) :
    Owned own bal w := by
  refine settle (gapOwner ne (gapBalance ne (gapBalance (e := -1) ne (start h) hv hs) hv' hu) hw) fun a ha => ?_
  have e : word u (own.cell id) = o := ((Subtype.ext ((read_root ne hu).trans (read_root ne hs))).trans ho)
  rw [e]; omega
end
/-! ## The port -/

open Solidity.Examples.Benchmark.Tokens.ERC721
abbrev owners : MapSlot ERC721 := ⟨"_ownerOf", rfl⟩
abbrev balances : MapSlot ERC721 := ⟨"_balanceOf", rfl⟩
/-- The invariant of the port. -/
abbrev Inv := Owned owners balances
theorem names : balances.name ≠ owners.name := by decide
/-- The approval mappings are neither of the two. -/
theorem apart {T : Ty} {r : SRef ERC721 T} {x : SVal T} {t s : Storage ERC721} (h : Inv s)
    (hr : r.root = "_approvals" ∨ r.root = "isApprovedForAll") (hs : s.save r x = some t) : Inv t :=
  owned_frame (by rcases hr with e | e <;> rw [e] <;> decide) (by rcases hr with e | e <;> rw [e] <;> decide) h hs

/-- The invariant holds at deployment. -/
theorem initial : Inv (Storage.init ERC721) := by
  intro a ha; rw [read_init, count_none]; intro k; rw [word_init]; exact ha.symm
/-- Address 0 owns all `2^256` ids at deployment, so no balance equals its count. -/
theorem initial_zero : count owners (Storage.init ERC721) zero = ((2^256 : Nat) : Int) :=
  count_all _ fun k => word_init _ k
local macro "entry" h:ident : tactic => `(tactic|
  (apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]; apply seq
   refine invoke (I := Inv) hi ?_ (fun _ h => MappingSum.done h); intro s $h))
/-- `_mint`. -/
theorem mint : Keeps Inv sumCall[ERC721]{ _mint } := by
  entry h; apply seq; apply guard; intro _; apply seq; apply guard; intro h1
  obtain ⟨_, h1, e⟩ := equal h1; cases e
  apply seq; apply bump; intro v t hv hs
  apply seq; apply assign; intro r w u hr hw hu; cases hr; cases hw; apply MappingSum.done
  exact gain names h (read_eq h1) hv hs hu
/-- `_burn`. -/
theorem burn : Keeps Inv sumCall[ERC721]{ _burn } := by
  entry h; apply seq; apply declare; intro o ho; apply seq; apply guard; intro _
  apply seq; apply mapOp; intro v t hc hs
  apply seq; apply erase; intro r u hr hu; cases hr
  apply seq; apply erase; intro r w hr hw; apply MappingSum.done
  exact apart (lose names h (read_eq ho) (checked hc) hs hu) (.inl (root hr)) hw
/-- `transferFrom`, also to the holder itself. -/
theorem transferFrom : Keeps Inv sumCall[ERC721]{ transferFrom } := by
  entry h; apply seq; apply guard; intro h1; obtain ⟨_, e, h1⟩ := equal h1; cases e; have h1 := read_eq h1
  apply seq; apply guard; intro _
  apply seq; apply decl; intro _; apply seq; apply decl; intro _
  apply seq; apply helper
  · intro t; apply seq; apply localWrite; intro _; apply MappingSum.done; rfl
  intro x e y hx; have h : Inv x.storage := hx ▸ h
  replace h1 := (congrArg (fun s => word s _) hx).trans h1
  apply seq; apply guard; intro _
  apply seq; apply mapOp; intro v t hc hs; apply seq; apply bump; intro v' u hv' hu
  apply seq; apply assign; intro r z w hr hz hw; cases hr; cases hz
  apply seq; apply erase; intro r q hr hq; apply MappingSum.done
  exact apart (move names h h1 (checked hc) hs hv' hu hw) (.inl (root hr)) hq
/-- `approve` writes `_approvals` only. -/
theorem approve : Keeps Inv sumCall[ERC721]{ approve } := by
  entry h; apply seq; apply decl; intro _; apply seq; apply guard; intro _
  apply seq; apply assign; intro r v t hr _ hs; apply MappingSum.done
  have := root hr
  exact apart h (by simp [this]) hs
/-- `setApprovalForAll` writes `isApprovedForAll` only. -/
theorem setApprovalForAll : Keeps Inv sumCall[ERC721]{ setApprovalForAll } := by
  entry h; apply seq; apply assign; intro r v t hr _ hs; apply MappingSum.done
  have := root₂ hr
  exact apart h (by simp [this]) hs

/-! ## Consequences -/

section
variable {own bal : MapSlot C} {a id : Word}
theorem one_nonneg (x y : Word) : 0 ≤ one x y := by unfold one; split <;> decide
theorem one_le (x y : Word) : one x y ≤ 1 := by unfold one; split <;> decide
/-- The owner of an id has a count of at least one. -/
theorem count_pos (m : MapSlot C) (h : word s (m.cell id) = a) : 1 ≤ count m s a := by
  let f := extend fun k => one (word s (m.cell k)) a
  let g := fun i => if i = id.val.toNat then 0 else f i
  have hg : 0 ≤ bsum g (2^256) := by
    refine Int.le_trans (Int.le_of_eq (bsum_zero _).symm) (bsum_mono _ fun i _ => ?_)
    simp only [g, f, extend]; split
    · exact Int.le_refl _
    · exact one_nonneg _ _
  have hk := word_bounds id; unfold Semantics.uintBound at hk
  have e := bsum_replace (f := f) (g := g) (k := id.val.toNat) (fun i hi => if_neg hi) (2^256)
  have fk : f id.val.toNat = 1 := (extend_word _ _).trans ((congrArg (one · a) h).trans (one_self a))
  rw [if_pos (by omega), fk, show g id.val.toNat = 0 from if_pos rfl] at e
  change 1 ≤ bsum f (2^256); omega
/-- With `id` not held by `a`, the count of `a` is `2^256 - 1` exactly when `a` holds every other id. -/
theorem count_full (m : MapSlot C) (h : word s (m.cell id) ≠ a) :
    count m s a = ((2^256 : Nat) : Int) - 1 ↔ ∀ j, j ≠ id → word s (m.cell j) = a := by
  let f := extend fun k => one (word s (m.cell k)) a
  let g := fun i => if i = id.val.toNat then 1 else f i
  have hw : ∀ k : Word, k.val.toNat < 2^256 := by
    intro k; have := word_bounds k; unfold Semantics.uintBound at this; omega
  have g1 : ∀ i, g i ≤ 1 := by
    intro i; simp only [g, f, extend]; split
    · exact Int.le_refl _
    · split; exact one_le _ _; decide
  have e := bsum_replace (f := f) (g := g) (k := id.val.toNat) (fun i hi => if_neg hi) (2^256)
  have fk : f id.val.toNat = 0 := (extend_word _ _).trans (one_ne h)
  rw [if_pos (hw id), fk, show g id.val.toNat = 1 from if_pos rfl] at e
  change bsum f (2^256) = _ ↔ _; constructor
  · intro full j ne; apply Classical.byContradiction; intro hj
    have nj : j.val.toNat ≠ id.val.toNat := by
      intro eq; apply ne; apply Subtype.ext; have := word_bounds j; have := word_bounds id; omega
    have gj : g j.val.toNat = 0 := (if_neg nj).trans ((extend_word _ _).trans (one_ne hj))
    have e' := bsum_replace (f := g) (g := fun i => if i = j.val.toNat then 1 else g i) (k := j.val.toNat)
      (fun i hi => if_neg hi) (2^256)
    rw [if_pos (hw j), gj, if_pos rfl] at e'
    have := bsum_mono (f := fun i => if i = j.val.toNat then 1 else g i) (g := fun _ => 1) (2^256)
      (fun i _ => by dsimp only; split; exact Int.le_refl _; exact g1 i)
    rw [bsum_one] at this; omega
  · intro all
    have : bsum (fun _ => 1) (2^256) ≤ bsum g (2^256) := bsum_mono _ fun i hi => by
      simp only [g, f, extend]; split
      · exact Int.le_refl _
      · rename_i ne; rw [all _ (by intro eq; apply ne; rw [← eq]; rfl), one_self]; exact Int.le_refl _
    have := bsum_mono (g := fun _ => 1) (2^256) fun i _ => g1 i
    rw [bsum_one] at *; omega
/-- Under the invariant an owner of an id, other than address 0, has a balance of at least one. -/
theorem owner_pos (h : Owned own bal s) (ho : word s (own.cell id) = a) (ha : a ≠ zero) :
    1 ≤ readWord s (bal.cell a) := by rw [h a ha]; exact count_pos own ho
/-- Under the invariant an address other than 0 with balance 0 owns no token. -/
theorem owns_none (h : Owned own bal s) (ha : a ≠ zero) (hb : readWord s (bal.cell a) = 0) (id : Word) :
    word s (own.cell id) ≠ a := by intro ho; have := owner_pos h ho ha; omega
end

/-! ## Both outcomes of a call -/

/-- The step commits in a state with `Q`, or reverts and `F` holds. `RefundEscrow.lean` has an `Ends`
that takes one Boolean; here the outcomes need a postcondition and a reason for the revert. -/
def Ends {Γ Δ : Ctx} (σ : State C Γ) (P : TStep C Γ Δ) (Q : State C Δ → Prop) (F : Prop) : Prop :=
  (∃ o, P σ = .ok o ∧ Q o.st) ∨ (P σ = .error .revert ∧ F)
namespace Ends
variable {Δ Ξ : Ctx} {F : Prop} {P : TStep C Γ Δ}
theorem commits {Q : State C Δ → Prop} (h : Ends σ P Q F) (hf : ¬F) : ∃ o, P σ = .ok o := by
  rcases h with ⟨o, h, _⟩ | ⟨_, f⟩; exact ⟨o, h⟩; exact absurd f hf
theorem reverts {Q : State C Δ → Prop} (h : Ends σ P Q F) (hq : ∀ t, ¬Q t) : P σ = .error .revert := by
  rcases h with ⟨_, _, q⟩ | ⟨h, _⟩; exact absurd q (hq _); exact h
theorem done (h : R σ) : Ends σ TRun.nil R F := .inl ⟨_, rfl, h⟩
theorem seq {next : TStep C Δ Ξ} {Q : State C Ξ → Prop} (h : Ends σ P (fun t => Ends t next Q F) F) :
    Ends σ (TRun.seq P next) Q F := by
  rcases h with ⟨a, ha, ⟨b, hb, q⟩ | ⟨hb, f⟩⟩ | ⟨ha, f⟩
  · exact .inl ⟨_, by unfold TRun.seq; rw [ha]; dsimp only; rw [hb]; rfl, q⟩
  · exact .inr ⟨by unfold TRun.seq; rw [ha]; dsimp only; rw [hb]; rfl, f⟩
  · exact .inr ⟨by unfold TRun.seq; rw [ha], f⟩
theorem mono {Q Q' : State C Δ → Prop} (h : Ends σ P Q F) (q : ∀ t, Q t → Q' t) : Ends σ P Q' F := by
  rcases h with ⟨o, h, h'⟩ | h; exact .inl ⟨o, h, q _ h'⟩; exact .inr h
theorem call {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ} {ext : Ext (rs ++ ps) Γf}
    {body : TStep C (rs ++ ps) Γf} {Q : State C Δ → Prop} {a} (ha : args.evalT σ = .ok a)
    (h : Ends (ret.enterT (σ.withEnv a)).st body (fun u => ∀ e : σ.H <+: u.H,
      Q (u.withEnv (ret.leaveT (TEnv.wk e Γ σ.env) (TEnv.take rs (TEnv.drop ext u.env))))) F) :
    Ends σ (TRun.call args ret ext body) Q F := by
  rcases h with ⟨o, ho, q⟩ | ⟨ho, f⟩
  · let e : σ.H <+: o.st.H := (ret.enterT (σ.withEnv a)).ext.trans o.ext
    refine .inl ⟨⟨o.st.withEnv (ret.leaveT (TEnv.wk e Γ σ.env) (TEnv.take rs (TEnv.drop ext o.st.env))), e⟩, ?_, q e⟩
    unfold TRun.call; rw [ha]; simp only [Bind.bind, Except.bind]; rw [ho]; rfl
  · refine .inr ⟨?_, f⟩
    unfold TRun.call; rw [ha]; simp only [Bind.bind, Except.bind]; rw [ho]
theorem guard {c : Val C Γ .bool} (hc : c.evalT σ = .ok (true : Bool)) (h : R σ) : Ends σ (TRun.require c) R F :=
  .inl ⟨⟨σ, List.prefix_refl _⟩, by unfold TRun.require; rw [hc]; rfl, h⟩
theorem declare {p : PrimTy} {e : Val C Γ p} {v} {Q : State C (.val p :: Γ) → Prop} (he : e.evalT σ = .ok v)
    (h : Q (σ.push (t := .val p) v)) : Ends σ (TRun.declLocal p (some e)) Q F :=
  .inl ⟨⟨σ.push (t := .val p) v, List.prefix_refl _⟩, by unfold TRun.declLocal; simp only [he]; rfl, h⟩
theorem unset {p : PrimTy} {Q : State C (.val p :: Γ) → Prop} (h : Q (σ.push (t := .val p) (PrimTy.dflt p))) :
    Ends σ (TRun.declLocal p none) Q F := .inl ⟨⟨_, List.prefix_refl _⟩, rfl, h⟩
theorem set {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p} {v} (he : e.evalT σ = .ok v) (h : R (σ.setLocal i v)) :
    Ends σ (TRun.assignLocal i e) R F :=
  .inl ⟨⟨σ.setLocal i v, List.prefix_refl _⟩, by unfold TRun.assignLocal; rw [he]; rfl, h⟩
/-- A save into a mapping always succeeds. -/
theorem saves (m : MapSlot C) (s : Storage C) (k v : Word) : ∃ t, s.save (m.cell k) (.prim v) = some t :=
  Option.isSome_iff_exists.1 ((Decide.Storage.save_isSome ..).trans (m.total s k))
theorem reads (m : MapSlot C) (s : Storage C) (k : Word) :
    s.find (m.cell k) = some (.prim (word s (m.cell k))) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (m.total s k); cases x with | prim v => ?_
  rw [hx]; congr 2; apply Subtype.ext; change _ = readWord _ _; unfold readWord; rw [hx]
theorem inside {x : Int} (h : 0 ≤ x ∧ x < Semantics.uintBound) :
    ∃ v : Word, PrimTy.uint.ofInt? x = some v ∧ v.val = x :=
  ⟨⟨x, decide_eq_true h⟩, dif_pos (decide_eq_true h), rfl⟩
variable {name : Name} {hm : C.rootType name = some MapTy} {k : Simple C Γ .uint}
/-- A checked new value of `m[k]` is a word that can be saved, or it has no value. -/
theorem update (d : Int)
    (ok : ∀ (v : Word) t, 0 ≤ v.val → v.val < Semantics.uintBound →
      v.val = readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) + d →
      σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) (.prim v) = some t → R (σ.withStorage t))
    (bad : ∀ x, x = readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) + d →
      ¬(0 ≤ x ∧ x < Semantics.uintBound) → F) :
    (∃ v t, PrimTy.uint.ofInt? (readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) + d) = some v ∧
      σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) (.prim v) = some t ∧ R (σ.withStorage t)) ∨
      (PrimTy.uint.ofInt? (readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) + d) = none ∧ F) := by
  by_cases h : 0 ≤ readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) + d ∧
      readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) + d < Semantics.uintBound
  · obtain ⟨v, hv, e⟩ := inside h; obtain ⟨t, ht⟩ := saves (.mk name hm) σ.storage (k.evalT σ) v
    exact .inl ⟨v, t, hv, ht, ok v t (word_bounds v).1 (word_bounds v).2 e ht⟩
  · exact .inr ⟨dif_neg fun e => h (of_decide_eq_true e), bad _ rfl h⟩
/-- `m[k] -= 1` reverts exactly at 0. -/
theorem debit {h1} (ok : ∀ (v : Word) t, 1 ≤ readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) →
      v.val = readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) - 1 →
      σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) (.prim v) = some t → R (σ.withStorage t))
    (bad : readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) = 0 → F) :
    Ends σ (TRun.opAssign .sub (.index .map (.loc (.root name hm)) k) (.simple (.lit 1 h1))) R F := by
  have hf := reads (.mk name hm) σ.storage (k.evalT σ)
  have hb := bounds σ.storage ((MapSlot.mk name hm).cell (k.evalT σ))
  rcases update (-1) (fun v t _ _ e => ok v t (by omega) e) fun _ _ _ => bad (by omega)
    with ⟨v, t, hv, ht, q⟩ | ⟨hv, f⟩
  · replace hv : compoundT .sub .uint (word σ.storage ((MapSlot.mk name hm).cell (k.evalT σ))).val 1 = some v := hv
    refine .inl ⟨⟨σ.withStorage t, List.prefix_refl _⟩, ?_, q⟩
    change opStoreT σ .sub ((MapSlot.mk name hm).cell (k.evalT σ)) (PrimTy.ofLit .uint 1 h1) = _
    unfold opStoreT; rw [hf]; dsimp only [TRes.ofOpt, Bind.bind, Except.bind, PrimTy.key, SVal.view]
    erw [hv]; dsimp only; rw [ht]; rfl
  · replace hv : compoundT .sub .uint (word σ.storage ((MapSlot.mk name hm).cell (k.evalT σ))).val 1 = none := hv
    refine .inr ⟨?_, f⟩
    change opStoreT σ .sub ((MapSlot.mk name hm).cell (k.evalT σ)) (PrimTy.ofLit .uint 1 h1) = _
    unfold opStoreT; rw [hf]; dsimp only [TRes.ofOpt, Bind.bind, Except.bind, PrimTy.key, SVal.view]
    erw [hv]
/-- `m[k]++` reverts exactly at `2^256 - 1`. -/
theorem credit (ok : ∀ (v : Word) t,
      readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) + 1 < Semantics.uintBound →
      v.val = readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) + 1 →
      σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) (.prim v) = some t → R (σ.withStorage t))
    (bad : readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)) + 1 = Semantics.uintBound → F) :
    Ends σ (TRun.incDec .postInc (.index .map (.loc (.root name hm)) k)) R F := by
  have hf := reads (.mk name hm) σ.storage (k.evalT σ)
  have hb := bounds σ.storage ((MapSlot.mk name hm).cell (k.evalT σ))
  rcases update 1 (fun v t _ _ e => ok v t (by omega) e) fun _ _ _ => bad (by omega)
    with ⟨v, t, hv, ht, q⟩ | ⟨hv, f⟩
  · replace hv : bumpT .postInc .uint (word σ.storage ((MapSlot.mk name hm).cell (k.evalT σ))).val = some v := hv
    refine .inl ⟨⟨σ.withStorage t, List.prefix_refl _⟩, ?_, q⟩
    change (bumpStoreT σ .postInc ((MapSlot.mk name hm).cell (k.evalT σ)) >>= fun r => pure r.1) = _
    unfold bumpStoreT; rw [hf]; dsimp only [TRes.ofOpt, Bind.bind, Except.bind, PrimTy.key, SVal.view]
    erw [hv]; dsimp only; rw [ht]; rfl
  · replace hv : bumpT .postInc .uint (word σ.storage ((MapSlot.mk name hm).cell (k.evalT σ))).val = none := hv
    refine .inr ⟨?_, f⟩
    change (bumpStoreT σ .postInc ((MapSlot.mk name hm).cell (k.evalT σ)) >>= fun r => pure r.1) = _
    unfold bumpStoreT; rw [hf]; dsimp only [TRes.ofOpt, Bind.bind, Except.bind, PrimTy.key, SVal.view]
    erw [hv]
theorem assign {e : Simple C Γ .uint}
    (h : ∀ t, σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) (.prim (e.evalT σ)) = some t →
        R (σ.withStorage t)) :
    Ends σ (TRun.assign (.index .map (.loc (.root name hm)) (.simple k)) (.val (.simple e))) R F := by
  obtain ⟨t, ht⟩ := saves (.mk name hm) σ.storage (k.evalT σ) (e.evalT σ)
  refine .inl ⟨⟨σ.withStorage t, List.prefix_refl _⟩, ?_, h t ht⟩
  exact congrArg (TRes.ofOpt · >>= fun st => pure (⟨σ.withStorage st, List.prefix_refl _⟩ : Out C σ.H Γ)) ht
theorem erase
    (h : ∀ t, σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) (.prim zero) = some t → R (σ.withStorage t)) :
    Ends σ (TRun.delete (.index .map (.loc (.root name hm)) (.simple k))) R F := by
  obtain ⟨t, ht⟩ := saves (.mk name hm) σ.storage (k.evalT σ) zero
  refine .inl ⟨⟨σ.withStorage t, List.prefix_refl _⟩, ?_, h t ht⟩
  have hd : σ.storage.delete ((MapSlot.mk name hm).cell (k.evalT σ)) = some t := by
    unfold Storage.delete; rw [reads]
    simp only [Option.bind_eq_bind, Option.bind_some, SVal.defaultOf_prim]; exact ht
  exact congrArg (TRes.ofOpt · >>= fun st => pure (⟨σ.withStorage st, List.prefix_refl _⟩ : Out C σ.H Γ)) hd
theorem read : (Val.read (.index .map (.loc (.root name hm)) (.simple k))).evalT σ =
    .ok (word σ.storage ((MapSlot.mk name hm).cell (k.evalT σ))) := by
  change (TRes.ofOpt (σ.storage.find ((MapSlot.mk name hm).cell (k.evalT σ))) >>= fun v => pure v.view) = _
  rw [reads]; rfl
theorem eqB {ha : BinOp.eqB.accepts .uint = true} {hq : BinOp.eqB.ret .uint = .bool} {a b : Val C Γ .uint} {x y : Word}
    (h1 : a.evalT σ = .ok x) (h2 : b.evalT σ = .ok y) :
    (Val.binop .eqB ha hq a b).evalT σ = .ok (decide (x.val = y.val) : Bool) := by
  unfold Val.evalT; rw [h1]; simp only [Bind.bind, Except.bind, BinOp.shortT]; rw [h2]; rfl
theorem neB {ha : BinOp.neB.accepts .uint = true} {hq : BinOp.neB.ret .uint = .bool} {a b : Val C Γ .uint} {x y : Word}
    (h1 : a.evalT σ = .ok x) (h2 : b.evalT σ = .ok y) (h : x ≠ y) :
    (Val.binop .neB ha hq a b).evalT σ = .ok (true : Bool) := by
  have e : (.ok (!decide (x.val = y.val)) : TRes Bool) = .ok true := by
    rw [decide_eq_false fun e => h (Subtype.ext e)]; rfl
  unfold Val.evalT; rw [h1]; simp only [Bind.bind, Except.bind, BinOp.shortT]; rw [h2]; exact e
theorem or {ha : BinOp.or.accepts .bool = true} {hq : BinOp.or.ret .bool = .bool} {a b : Val C Γ .bool} {x y : Bool}
    (h1 : a.evalT σ = .ok x) (h2 : b.evalT σ = .ok y) : (Val.binop .or ha hq a b).evalT σ = .ok (x || y : Bool) := by
  unfold Val.evalT; rw [h1]; cases x
  · change (b.evalT σ >>= _) = _; rw [h2]; rfl
  · rfl
end Ends
/-! ## Both outcomes of the port's calls -/

/-- `isApprovedForAll[o][p]`. -/
def operator (s : Storage ERC721) (o p : Word) : Bool :=
  match s.find (⟨"isApprovedForAll", rfl, .key o (.key p .nil)⟩ : SRef ERC721 (.prim .bool)) with
  | some (.prim b) => b | none => false
theorem operator_find (s : Storage ERC721) (o p : Word) :
    s.find (⟨"isApprovedForAll", rfl, .key o (.key p .nil)⟩ : SRef ERC721 (.prim .bool)) =
        some (.prim (operator s o p)) := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total s
    (⟨"isApprovedForAll", rfl, .key o (.key p .nil)⟩ : SRef ERC721 (.prim .bool)) rfl)
  unfold operator; rw [hx]; cases x; rfl
theorem operator_read {Γ : Ctx} (σ : State ERC721 Γ) (o p : Simple ERC721 Γ .uint) :
    (Val.read (.index .map (.loc (.index .map (.loc (.root "isApprovedForAll" rfl)) (.simple o))) (.simple p))
      : Val ERC721 Γ .bool).evalT σ = .ok (operator σ.storage (o.evalT σ) (p.evalT σ)) := by
  let r : SRef ERC721 (.ref (.mapping .uint (.prim .bool))) := ⟨"isApprovedForAll", rfl, .key (o.evalT σ) .nil⟩
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total σ.storage r rfl)
  have hr : (Loc.index .map (.loc (.index .map (.loc (.root "isApprovedForAll" rfl)) (.simple o)))
      (.simple p)).resolveT σ =
      .ok (r.index .map (p.evalT σ)) := by
    change (TRes.ofOpt (σ.storage.find r >>= _) >>= _) = _
    rw [hx]; rfl
  unfold Val.evalT; rw [hr]
  change (TRes.ofOpt (σ.storage.find ⟨"isApprovedForAll", rfl, .key (o.evalT σ) (.key (p.evalT σ) .nil)⟩) >>= _) = _
  rw [operator_find]; rfl
/-- What the helper `_isApprovedOrOwner(o, p, id)` returns: `p` is `o`, an operator of `o`, or approved for `id`. -/
def allowed (s : Storage ERC721) (o p id : Word) : Bool :=
  decide (p.val = o.val) || (operator s o p ||
    decide (p.val = (word s ((MapSlot.mk (C := ERC721) "_approvals" rfl).cell id)).val))
theorem allowed_eval {Γ : Ctx} {σ : State ERC721 Γ} {o p id : Simple ERC721 Γ .uint}
    {h1 h5 : BinOp.or.accepts .bool = true} {h2 h6 : BinOp.or.ret .bool = .bool}
    {h3 h7 : BinOp.eqB.accepts .uint = true} {h4 h8 : BinOp.eqB.ret .uint = .bool} :
    (Val.binop .or h1 h2 (.binop .eqB h3 h4 (.simple p) (.simple o)) (.binop .or h5 h6
      (.read (.index .map (.loc (.index .map (.loc (.root "isApprovedForAll" rfl)) (.simple o))) (.simple p)))
      (.binop .eqB h7 h8 (.simple p) (.read (.index .map (.loc (.root "_approvals" rfl)) (.simple id))))) :
      Val ERC721 Γ .bool).evalT σ = .ok (allowed σ.storage (o.evalT σ) (p.evalT σ) (id.evalT σ)) :=
  Ends.or (Ends.eqB rfl rfl) (Ends.or (operator_read _ _ _) (Ends.eqB rfl Ends.read))
/-- On any store, `_burn` of an id with an owner other than 0 commits if that owner has a positive
balance, and reverts if the balance is 0. -/
theorem burn_ends (σ : State ERC721 [.old, .val .uint])
    (ho : word σ.storage (owners.cell σ.env.2.1) ≠ zero) :
    Ends σ (Prog.runC sumCall[ERC721]{ _burn })
      (fun _ => 1 ≤ readWord σ.storage (balances.cell (word σ.storage (owners.cell σ.env.2.1))))
      (readWord σ.storage (balances.cell (word σ.storage (owners.cell σ.env.2.1))) = 0) := by
  simp only [Prog.runC, Stmt.runC]
  apply Ends.seq; apply Ends.call rfl; apply Ends.seq; apply Ends.declare Ends.read
  apply Ends.seq; apply Ends.guard (Ends.neB rfl rfl ho)
  apply Ends.seq; apply Ends.debit
  case bad => exact id
  intro v t h1 _ _
  apply Ends.seq; apply Ends.erase; intro _ _; apply Ends.seq; apply Ends.erase; intro _ _; apply Ends.done
  intro _; apply Ends.done; exact h1
/-- On any store, `_mint` of an unowned id to an address `to` other than 0 commits if the balance of
`to` plus 1 is a word, and reverts if it is `2^256`. -/
theorem mint_ends (σ : State ERC721 [.old, .val .uint, .val .uint]) (ht : σ.env.2.2.1 ≠ zero)
    (ho : word σ.storage (owners.cell σ.env.2.1) = zero) :
    Ends σ (Prog.runC sumCall[ERC721]{ _mint })
      (fun _ => readWord σ.storage (balances.cell σ.env.2.2.1) + 1 < Semantics.uintBound)
      (readWord σ.storage (balances.cell σ.env.2.2.1) + 1 = Semantics.uintBound) := by
  simp only [Prog.runC, Stmt.runC]
  apply Ends.seq; apply Ends.call rfl; apply Ends.seq; apply Ends.guard (Ends.neB rfl rfl ht)
  apply Ends.seq; apply Ends.guard ((Ends.eqB Ends.read rfl).trans (congrArg _ (decide_eq_true (congrArg _ ho))))
  apply Ends.seq; apply Ends.credit
  case bad => exact id
  intro v t h1 _ _
  apply Ends.seq; apply Ends.assign; intro _ _; apply Ends.done
  intro _; apply Ends.done; exact h1
/-- `transferFrom` after its authorization, from the helper's result on. -/
theorem transfer_tail (τ : State ERC721 [.val .bool, .val .uint, .val .uint, .val .uint, .val .uint])
    (hb : τ.env.1 = true) {S : Storage ERC721} {holder to : Word}
    (h0 : τ.storage = S) (h1 : τ.env.2.2.2.2.1 = holder) (h2 : τ.env.2.2.2.1 = to) :
    Ends τ (TRun.seq (TRun.require (.simple (.local .here)))
      (TRun.seq (TRun.opAssign .sub (.index .map (.loc (.root "_balanceOf" rfl))
        (.local (.there (.there (.there (.there .here))))))
        (.simple (.lit 1 rfl)))
      (TRun.seq (TRun.incDec .postInc (.index .map (.loc (.root "_balanceOf" rfl))
        (.local (.there (.there (.there .here))))))
      (TRun.seq (TRun.assign (.index .map (.loc (.root "_ownerOf" rfl)) (.simple (.local (.there (.there .here)))))
        (.val (.simple (.local (.there (.there (.there .here)))))))
      (TRun.seq (TRun.delete (.index .map (.loc (.root "_approvals" rfl)) (.simple (.local (.there (.there .here))))))
        TRun.nil)))))
      (fun _ => 1 ≤ readWord S (balances.cell holder) ∧
        (to ≠ holder → readWord S (balances.cell to) + 1 < Semantics.uintBound))
      (readWord S (balances.cell holder) = 0 ∨
        (to ≠ holder ∧ readWord S (balances.cell to) + 1 = Semantics.uintBound)) := by
  subst h0 h1 h2
  apply Ends.seq; apply Ends.guard (show Val.evalT τ (.simple (.local .here)) = _ from congrArg Except.ok hb)
  apply Ends.seq; apply Ends.debit
  case bad => exact Or.inl
  intro v t h1 hv hs
  have hr : τ.env.2.2.2.1 ≠ τ.env.2.2.2.2.1 → readWord t (balances.cell τ.env.2.2.2.1) =
      readWord τ.storage (balances.cell τ.env.2.2.2.1) := fun ne => read_key (m := balances) ne.symm hs
  have hq : τ.env.2.2.2.1 = τ.env.2.2.2.2.1 → readWord t (balances.cell τ.env.2.2.2.1) + 1 < Semantics.uintBound := by
    intro e; rw [e]; have b := bounds τ.storage (balances.cell τ.env.2.2.2.2.1)
    have r : readWord t (balances.cell τ.env.2.2.2.2.1) = readWord τ.storage (balances.cell τ.env.2.2.2.2.1) - 1 :=
      (read_save hs).trans hv
    rw [r]; omega
  apply Ends.seq; apply Ends.credit
  case bad =>
    intro full
    have ne : τ.env.2.2.2.1 ≠ τ.env.2.2.2.2.1 :=
        fun e => Int.lt_irrefl _ (Int.lt_of_le_of_lt (Int.le_of_eq full.symm) (hq e))
    exact .inr ⟨ne, (hr ne) ▸ full⟩
  intro v' u h2 _ _
  apply Ends.seq; apply Ends.assign; intro _ _; apply Ends.seq; apply Ends.erase; intro _ _; apply Ends.done
  exact ⟨h1, fun ne => (hr ne) ▸ h2⟩
/-- On any store, `transferFrom` with the recorded owner as holder (0 for an unowned id), `to` other than
0 and an `allowed` sender reverts if the holder's balance is 0, or if `to` is another address with
balance `2^256 - 1`. Otherwise it commits. -/
theorem transfer_ends (σ : State ERC721 [.old, .val .uint, .val .uint, .val .uint])
    (ho : word σ.storage (owners.cell σ.env.2.1) = σ.env.2.2.2.1) (ht : σ.env.2.2.1 ≠ zero)
    (hs : allowed σ.storage σ.env.2.2.2.1 (σ.envVal .msgSender) σ.env.2.1 = true) :
    Ends σ (Prog.runC sumCall[ERC721]{ transferFrom })
      (fun _ => 1 ≤ readWord σ.storage (balances.cell σ.env.2.2.2.1) ∧ (σ.env.2.2.1 ≠ σ.env.2.2.2.1 →
        readWord σ.storage (balances.cell σ.env.2.2.1) + 1 < Semantics.uintBound))
      (readWord σ.storage (balances.cell σ.env.2.2.2.1) = 0 ∨ (σ.env.2.2.1 ≠ σ.env.2.2.2.1 ∧
        readWord σ.storage (balances.cell σ.env.2.2.1) + 1 = Semantics.uintBound)) := by
  simp only [Prog.runC, Stmt.runC]
  apply Ends.seq; apply Ends.call rfl
  apply Ends.seq; apply Ends.guard ((Ends.eqB rfl Ends.read).trans (congrArg _ (decide_eq_true (congrArg _ ho.symm))))
  apply Ends.seq; apply Ends.guard (Ends.neB rfl rfl ht)
  apply Ends.seq; apply Ends.declare rfl; apply Ends.seq; apply Ends.unset
  apply Ends.seq; apply Ends.call rfl; apply Ends.seq
  apply Ends.set allowed_eval
  apply Ends.done; intro e
  refine Ends.mono (transfer_tail _ ?_ rfl rfl rfl) fun _ q _ => Ends.done q
  exact hs

/-! ## The calls under the invariant -/

/-- Under the invariant the burn of an id with an owner other than 0 commits: its checked decrement
does not fail. -/
theorem burn_commits (σ : State ERC721 [.old, .val .uint]) (h : Inv σ.storage)
    (ho : word σ.storage (owners.cell σ.env.2.1) ≠ zero) : ∃ o, Prog.run σ sumCall[ERC721]{ _burn } = .ok o := by
  rw [Prog.run, Prog.runR_eq]; exact (burn_ends σ ho).commits (by have := owner_pos h rfl ho; omega)
/-- Under the invariant the credit of an address `a` other than 0 that does not hold `id` overflows
exactly when `a` holds every other id. -/
theorem overflow {own bal : MapSlot C} {a id : Word} (h : Owned own bal s) (ha : a ≠ zero)
    (hi : word s (own.cell id) ≠ a) :
    readWord s (bal.cell a) + 1 = Semantics.uintBound ↔ ∀ j, j ≠ id → word s (own.cell j) = a := by
  rw [h a ha, ← count_full own hi]; unfold Semantics.uintBound; omega
/-- Under the invariant the mint of an unowned id to an address `to` other than 0 commits if and
only if `to` does not hold every other id. -/
theorem mint_commits (σ : State ERC721 [.old, .val .uint, .val .uint]) (h : Inv σ.storage) (ht : σ.env.2.2.1 ≠ zero)
    (ho : word σ.storage (owners.cell σ.env.2.1) = zero) :
    (∃ o, Prog.run σ sumCall[ERC721]{ _mint } = .ok o) ↔
      ¬∀ j, j ≠ σ.env.2.1 → word σ.storage (owners.cell j) = σ.env.2.2.1 := by
  rw [Prog.run, Prog.runR_eq, ← overflow h ht (ho ▸ ht.symm)]; constructor
  · rintro ⟨o, hr⟩ full; have := (mint_ends σ ht ho).reverts (fun _ => by omega); cases hr.symm.trans this
  · exact (mint_ends σ ht ho).commits
/-- Under the invariant `transferFrom`, with the recorded owner as holder, holder and `to` other than 0
and an `allowed` sender, commits if and only if `to` is the holder or does not hold every other id. So
for such a call the decrement does not fail, and a transfer to the holder itself does not overflow. -/
theorem transfer_commits (σ : State ERC721 [.old, .val .uint, .val .uint, .val .uint]) (h : Inv σ.storage)
    (ho : word σ.storage (owners.cell σ.env.2.1) = σ.env.2.2.2.1) (hh : σ.env.2.2.2.1 ≠ zero) (ht : σ.env.2.2.1 ≠ zero)
    (hs : allowed σ.storage σ.env.2.2.2.1 (σ.envVal .msgSender) σ.env.2.1 = true) :
    (∃ o, Prog.run σ sumCall[ERC721]{ transferFrom } = .ok o) ↔
      ¬(σ.env.2.2.1 ≠ σ.env.2.2.2.1 ∧ ∀ j, j ≠ σ.env.2.1 → word σ.storage (owners.cell j) = σ.env.2.2.1) := by
  have pos := owner_pos h ho hh
  rw [Prog.run, Prog.runR_eq]; constructor
  · rintro ⟨o, hr⟩ ⟨ne, full⟩; have full := (overflow h ht (ho ▸ ne.symm)).2 full
    have := (transfer_ends σ ho ht hs).reverts (fun _ q => by have := q.2 ne; omega); cases hr.symm.trans this
  · intro nf; refine (transfer_ends σ ho ht hs).commits ?_
    rintro (z | ⟨ne, full⟩)
    · omega
    · exact nf ⟨ne, (overflow h ht (ho ▸ ne.symm)).1 full⟩

/-! ## Controls -/

/-- `address(1)`. -/
abbrev alice : Word := ⟨1, rfl⟩
/-- The invariant is needed: on a store where `alice` owns id 0 with balance 0, `_burn(0)` passes its
guard (the owner is not 0) and reverts, as the checked `0 - 1` has no value. -/
theorem burn_control : ∃ σ : State ERC721 [.old, .val .uint], ¬Inv σ.storage ∧ σ.env.2.1 = zero ∧
    word σ.storage (owners.cell σ.env.2.1) = alice ∧ readWord σ.storage (balances.cell alice) = 0 ∧
    compoundT .sub .uint (readWord σ.storage (balances.cell alice)) 1 = none ∧
    Prog.run σ sumCall[ERC721]{ _burn } = .error .revert := by
  obtain ⟨t, ht⟩ := Ends.saves owners (Storage.init ERC721) zero alice
  have ho : word t (owners.cell zero) = alice := Subtype.ext (read_save ht)
  have hb : readWord t (balances.cell alice) = 0 := (read_root (by decide) ht).trans (read_init _ _)
  let σ : State ERC721 [.old, .val .uint] :=
    { storage := t, H := [], heap := Heap.empty, env := (Storage.init ERC721, zero, ()) }
  have hn : word σ.storage (owners.cell σ.env.2.1) ≠ zero := by rw [show word σ.storage _ = _ from ho]; decide
  refine ⟨σ, fun h => ?_, rfl, ho, hb, by rw [show readWord σ.storage _ = _ from hb]; rfl, ?_⟩
  · exact owns_none h (by decide) hb zero ho
  · rw [Prog.run, Prog.runR_eq]; refine (burn_ends σ hn).reverts fun _ q => ?_
    rw [show word σ.storage (owners.cell σ.env.2.1) = _ from ho, show readWord σ.storage _ = _ from hb] at q
    omega
/-- The invariant alone does not exclude the overflow: on a store where `alice` holds every id but 0,
`_mint(alice, 0)` reverts. No claim is made that a run of the contract reaches this store. -/
theorem mint_control : ∃ σ : State ERC721 [.old, .val .uint, .val .uint], Inv σ.storage ∧ σ.env.2.1 = zero ∧
    σ.env.2.2.1 = alice ∧ word σ.storage (owners.cell zero) = zero ∧
    (∀ j, j ≠ zero → word σ.storage (owners.cell j) = alice) ∧
    Prog.run σ sumCall[ERC721]{ _mint } = .error .revert := by
  let r : SRef ERC721 MapTy := ⟨"_ownerOf", rfl, .nil⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1
    ((Decide.Storage.save_isSome (Storage.init ERC721) r (.map .nil (.prim alice))).trans rfl)
  have hw : ∀ j, word s (owners.cell j) = alice := by
    intro j; apply Subtype.ext; change readWord s _ = _; unfold readWord
    have hf : s.get r.hroot = .map .nil (.prim alice) := Option.some.inj (Storage.find_save_same hs)
    change (match (s.get r.hroot).find (.key j .nil) with | some (.prim v) => v.val | none => 0) = _
    rw [hf, SVal.find_key, SMap.toList_nil]; rfl
  obtain ⟨t, ht⟩ := Ends.saves owners s zero zero
  obtain ⟨m, _, hm⟩ := Ends.inside (x := Semantics.uintBound - 1) (by have := word_bounds alice; omega)
  obtain ⟨u, hu⟩ := Ends.saves balances t alice m
  have wu : ∀ j, word u (owners.cell j) = word t (owners.cell j) := fun j => Subtype.ext (read_root
      (by exact (by decide : "_balanceOf" ≠ "_ownerOf")) hu)
  have w0 : word u (owners.cell zero) = zero := (wu _).trans (Subtype.ext (read_save ht))
  have w1 : ∀ j, j ≠ zero → word u (owners.cell j) = alice := fun j ne =>
    (wu j).trans ((Subtype.ext (read_key ne.symm ht)).trans (hw j))
  have hb : readWord u (balances.cell alice) = Semantics.uintBound - 1 := (read_save hu).trans hm
  let σ : State ERC721 [.old, .val .uint, .val .uint] :=
    { storage := u, H := [], heap := Heap.empty, env := (Storage.init ERC721, zero, alice, ()) }
  refine ⟨σ, fun a ha => ?_, rfl, rfl, w0, w1, ?_⟩
  · change readWord u _ = count _ u a
    by_cases e : a = alice
    · subst e; rw [hb, (count_full owners (id := zero) (by rw [w0]; decide)).2 w1]; rfl
    · rw [read_key (Ne.symm e) hu, read_root (by exact
        (by decide : "_ownerOf" ≠ "_balanceOf")) ht, read_root (by exact (by decide : "_ownerOf" ≠ "_balanceOf")) hs,
        read_init, count_none]
      intro j; by_cases z : j = zero
      · rw [z, w0]; exact ha.symm
      · rw [w1 j z]; exact Ne.symm e
  · rw [Prog.run, Prog.runR_eq]; refine (mint_ends σ (by exact (by decide : alice ≠ zero)) w0).reverts fun _ q => ?_
    rw [show readWord σ.storage (balances.cell σ.env.2.2.1) = _ from hb] at q; omega
/-- The holder must not be 0 in `transfer_commits`: at deployment id 0 is unowned, and
`transferFrom(0, alice, 0)` sent by address 0 passes the guards (the recorded owner is 0, `alice` is
not 0, the sender is the holder) and reverts, as `_balanceOf[0]` is 0. -/
theorem zero_control : ∃ σ : State ERC721 [.old, .val .uint, .val .uint, .val .uint],
    σ.storage = Storage.init ERC721 ∧ σ.env.2.1 = zero ∧ σ.env.2.2.1 = alice ∧ σ.env.2.2.2.1 = zero ∧
    word σ.storage (owners.cell zero) = zero ∧ allowed σ.storage zero (σ.envVal .msgSender) zero = true ∧
    σ.envVal .msgSender = zero ∧ readWord σ.storage (balances.cell zero) = 0 ∧
    Prog.run σ sumCall[ERC721]{ transferFrom } = .error .revert := by
  let σ : State ERC721 [.old, .val .uint, .val .uint, .val .uint] :=
    { storage := Storage.init ERC721, H := [], heap := Heap.empty
      env := (Storage.init ERC721, zero, alice, zero, ()), tx := { msgSender := zero } }
  have ha : allowed σ.storage zero (σ.envVal .msgSender) zero = true := by
    unfold allowed; rw [show σ.envVal .msgSender = zero from rfl, decide_eq_true rfl, Bool.true_or]
  have hb : readWord σ.storage (balances.cell zero) = 0 := read_init _ _
  refine ⟨σ, rfl, rfl, rfl, rfl, word_init _ _, ha, rfl, hb, ?_⟩
  rw [Prog.run, Prog.runR_eq]; refine (transfer_ends σ (word_init _ _) (by exact (by decide : alice ≠ zero)) ha).reverts fun _ q => ?_
  have := q.1; rw [show readWord σ.storage (balances.cell σ.env.2.2.2.1) = _ from hb] at this; omega

/-- info: 'Solidity.Examples.SumInvariants.ERC721Ownership.count_save' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_save
/-- info: 'Solidity.Examples.SumInvariants.ERC721Ownership.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms initial
/--
info: 'Solidity.Examples.SumInvariants.ERC721Ownership.transferFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms transferFrom
/--
info: 'Solidity.Examples.SumInvariants.ERC721Ownership.mint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms mint
/--
info: 'Solidity.Examples.SumInvariants.ERC721Ownership.burn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms burn
/--
info: 'Solidity.Examples.SumInvariants.ERC721Ownership.approve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms approve
/--
info: 'Solidity.Examples.SumInvariants.ERC721Ownership.setApprovalForAll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms setApprovalForAll
/-- info: 'Solidity.Examples.SumInvariants.ERC721Ownership.owns_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms owns_none
/--
info: 'Solidity.Examples.SumInvariants.ERC721Ownership.burn_commits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms burn_commits
/--
info: 'Solidity.Examples.SumInvariants.ERC721Ownership.mint_commits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms mint_commits
/--
info: 'Solidity.Examples.SumInvariants.ERC721Ownership.transfer_commits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms transfer_commits
/--
info: 'Solidity.Examples.SumInvariants.ERC721Ownership.burn_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms burn_control
/--
info: 'Solidity.Examples.SumInvariants.ERC721Ownership.mint_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms mint_control
/--
info: 'Solidity.Examples.SumInvariants.ERC721Ownership.zero_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms zero_control
end Solidity.Examples.SumInvariants.ERC721Ownership
