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
every committed call keeps it. No case is split on whether `holder` is `to`.

`Keeps` speaks of committed runs only. The bound `2^256` stays symbolic.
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
/-- The old owner loses one id. -/
theorem count_old (h : s.save (m.cell k) (.prim v) = some t) (ne : v ≠ word s (m.cell k)) :
    count m t (word s (m.cell k)) = count m s (word s (m.cell k)) - 1 := by
  rw [count_save m h, one_self, one_ne ne, Int.add_zero]
/-- The new owner gains one id. -/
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
/-- The invariant between two writes: each balance is off by `d`. -/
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
theorem differ {ha : BinOp.neB.accepts .uint = true} {hq : BinOp.neB.ret .uint = .bool} {a b : Simple C Γ .uint}
    (h : (Val.binop .neB ha hq (.simple a) (.simple b)).evalT σ = .ok (true : Bool)) : a.evalT σ ≠ b.evalT σ := by
  have e : (!decide ((a.evalT σ).val = (b.evalT σ).val)) = true := Except.ok.inj h
  intro e'; rw [e', decide_eq_true rfl] at e; cases e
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
end Solidity.Examples.SumInvariants.ERC721Ownership
