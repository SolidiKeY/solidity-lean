import Solidity.Examples.Stress.NftMarketplace.Books

/-!
# NftMarketplace: every function keeps the books, with callbacks

Each call may run any code of the callee, which may call the marketplace again as long as it hands
control back with the books in order (`books`, `ExecP`). `buy` and `makeOffer` start with
`msg.value` in the balance that nobody is owed yet.
-/

namespace Solidity.Examples.Stress.NftMarketplace
open MappingSum Lifetime Solidity.Examples.SumInvariants Operations
attribute [local irreducible] bsum escrow
attribute [local semireducible] Path.append Path.index

/-- The body of `_settle(seller, price)`, where the balance covers the price too. (A tactic, since
the inlined body's names differ from call to call.) -/
local macro "settled" : tactic => `(tactic| (
  intro τ h
  generalize hp : (TEnv.get (t := .val .uint) .here τ.env : Word) = p at h
  step decl; intro _
  step callVal; intro c hc; obtain ⟨_, hq, hc⟩ := tbind_ok_inv hc; cases hq; cases hc
  apply seq; apply declVal; intro b hb
  apply seq; apply Capped.localExact; intro f hf
  replace hf : f.val ≤ p.val := hp ▸ fee_le (by exact h) (by cases hb; rfl) hf
  apply done
  intro _
  step decl; intro _
  step Capped.localExact; intro d hd
  have hd : d.val = p.val - f.val := by
    have e := Accounting.checked (x := ((TEnv.get (t := .val .uint) .here τ.env : Word).val - f.val) % Semantics.uintBound) (TRes.ofOpt_ok hd)
    have hb := word_bounds p; have := word_bounds f
    rw [e, hp]; exact Int.emod_eq_of_lt (by omega) (by omega)
  step mapOp; intro v t hv hs
  replace h : Books (p.val - d.val) _ := Books.add (by exact h) hv hs
  step declVal; intro r hr
  step mapOp; intro v' t' hv' hs'
  replace h : Books (p.val - d.val - f.val) _ := Books.add (by exact h) hv' hs'
  exact AfterC.nil (h.weaken (by omega))))
/-- After `_settle`: the token call, which may re-enter, and `nonReentrant`'s exit. -/
local macro "delivered" : tactic => `(tactic| (
  repeat (step decl; intro _)
  apply AfterC.tryCall
  · assumption
  · intro st nt sb r h; apply AfterC.nil
    step assignVal; intro r v t hr _ hs; cases hr
    replace h : Books 0 _ := Books.other (by exact h) (by decide) hs
    exact AfterC.nil fun _ => AfterC.nil h
  · exact AfterC.reverts
  · exact fun _ => AfterC.reverts
  · exact AfterC.reverts))
/-- `_settle` for the surplus of the books, then the token call. -/
local macro "sold " hB:ident : tactic => `(tactic| (
  suffices key : ∀ τ : State M _, Books (TEnv.get (t := .val .uint) .here τ.env : Word).val τ → AfterC books τ _ (Books 0) from
    (key _ (by exact $hB)).mono fun t ht e => by
      replace ht : Books 0 (t.withEnv e) := ht
      delivered
  settled))
theorem accept_books (σ : State M _)
    (hB : Books 0 σ) : AfterC books σ sumCall[NftMarketplaceTry]{ acceptOffer } (Books 0) := by
  apply AfterC.call; intro a ha
  guarded
  step assignVal; intro r v t hr hv hs; cases hr
  replace hB : Books 0 (σ.withStorage t) := hB.other (by decide) hs
  guarded
  step declCopy; intro r sv hr hf
  guarded
  guarded
  step deletes; intro r₁ x t₁ hr₁ hx h₁; cases hr; cases hr₁
  replace hB := (hB.release h₁).weaken (Int.le_of_eq (amount_view hf).symm)
  step deletes; intro r₂ y t₂ hr₂ _ h₂
  obtain ⟨r₃, h₃, e₂⟩ := index_root hr₂; obtain ⟨r₄, h₄, e₃⟩ := index_root h₃; cases h₄
  replace hB := hB.other (e₂ ▸ e₃ ▸ (by decide : Other "listings")) h₂
  step decl; intro _
  apply AfterC.call; intro b hb
  obtain ⟨_, _, hb⟩ := tbind_ok_inv hb; obtain ⟨p, hp, hb⟩ := tbind_ok_inv hb; cases hb
  have hp : p = amountIn sv := (Except.ok.inj hp).symm.trans
    (SVal.copyStToM_field _ sv _ (f := "amount") (p := .uint) rfl)
  rw [← hp] at hB
  suffices key : ∀ τ : State M _, Books (TEnv.get (t := .val .uint) .here τ.env : Word).val τ →
  AfterC books τ _ (Books 0) from (key _ (by exact hB)).mono fun t ht e => by
    replace ht : Books 0 (t.withEnv e) := ht
    delivered
  settled
theorem make_books (σ : State M _) (hB : Books (σ.envVal .msgValue).val σ) :
    AfterC books σ sumCall[NftMarketplaceTry]{ makeOffer } (Books 0) := by
  step decl; intro _
  apply AfterC.call; intro a ha
  guarded
  guarded
  guarded
  step Capped.localExact; intro k hk
  step assignVal; intro r v t hr _ hs; cases hr
  replace hB : Books (σ.envVal .msgValue).val (σ.withStorage t) := hB.other (by decide) hs
  apply AfterC.det rfl; intro o ho; cases ho
  step memField; intro r _ hp₁ hr _ _
  step memField; intro r _ hp₂ hr _ _
  step memField; intro r _ hp₃ hr _ _
  step memField; intro r₁ v₁ hp₄ hr₁ hv₁ hw₁; cases hv₁
  step memField; intro r₂ v₂ hp₅ hr₂ hv₂ hw₂
  step fromMem; intro m q t' hm hq x hs'
  cases hr₁.symm.trans hr₂; cases hr₂.symm.trans hm
  have f := (Heap.readAddr_writeAddr_apart (bd := .field r₁ (f := "amount") (T := .prim .uint) rfl) hw₂ (show ("expiry" : Name) ≠ "amount" by decide)).trans
    (Heap.readAddr_writeAddr_same hw₁)
  have e := MVal.copyMToSt_field hp₅ r₁ (f := "amount") (p := .uint) rfl
  rw [show hp₅.field r₁ (f := "amount") (T := .prim .uint) rfl = _ from Option.some.inj f] at e
  cases hq
  have e := amount_of (Storage.find_save_same hs') (overlay_amount _ _ e)
  have hB := Books.offer (by exact hB) hs'
  rw [e] at hB
  refine AfterC.nil fun e => ?_
  step Capped.localExact; intro _ _
  exact AfterC.nil (hB.weaken (by
    show (0 : Int) ≤ (σ.envVal .msgValue).val + readWord t (amountAt k) - (σ.envVal .msgValue).val
    have := (bounds t (amountAt k)).1; omega))
theorem cancelOffer_books (σ : State M _) (hB : Books 0 σ) :
    AfterC books σ sumCall[NftMarketplaceTry]{ cancelOffer } (Books 0) := by
  apply AfterC.call; intro a ha
  apply AfterC.det rfl; intro o ho; cases ho
  guarded
  step declVal; intro n hn
  step deletes; intro r x t hr hx hs; cases hr
  replace hB := hB.release hs
  step mapOp; intro v t' hv hs'
  have hB := Books.add (by exact hB) hv hs'
  have e : n.val = _ := evalRead (p := amountAt _) rfl hn
  refine AfterC.nil fun _ => AfterC.nil (hB.weaken ?_)
  show (0 : Int) ≤ readWord σ.storage _ - n.val
  rw [e]; exact Int.le_of_eq (Int.sub_self _).symm
theorem withdraw_books (σ : State M _) (hB : Books 0 σ) :
    AfterC books σ sumCall[NftMarketplaceTry]{ withdraw } (Books 0) := by
  apply AfterC.call; intro a ha
  guarded
  step assignVal; intro r v t hr hv hs; cases hr
  replace hB : Books 0 (σ.withStorage t) := hB.other (by decide) hs
  step declVal; intro n hn
  guarded
  step assignVal; intro r v t' hr hv hs'; cases hr; cases hv
  have hB := Books.credit (by exact hB) hs'
  step decl; intro _
  apply AfterC.send
  · apply transferPaid; intro r amt _ ha hc; cases ha
    have e : n.val = _ := evalRead (p := pending.cell _) rfl hn
    exact Books.pay (hB.weaken (Int.le_of_eq (by
      show n.val = 0 + _ - (0 : Int); rw [Int.zero_add, Int.sub_zero]; exact e))) hc
  · intro s h
    guarded
    step assignVal; intro r v t hr _ hs; cases hr
    replace h : Books 0 _ := Books.other (by exact h) (by decide) hs
    exact AfterC.nil fun _ => AfterC.nil h
  · exact AfterC.guard AfterC.reverts fun hc => by cases hc
theorem updatePrice_books (σ : State M _) (hB : Books 0 σ) :
    AfterC books σ sumCall[NftMarketplaceTry]{ updatePrice } (Books 0) := by
  apply AfterC.call; intro a ha
  apply AfterC.det rfl; intro o ho; obtain ⟨q, hq, ho⟩ := tbind_ok_inv ho; cases ho
  obtain ⟨r, h₁, hq⟩ := tbind_ok_inv hq; cases hq
  guarded
  guarded
  step assignVal; intro r v t hr _ hs
  obtain ⟨r₃, h₃, e₂⟩ := index_root' h₁; obtain ⟨r₄, h₄, e₃⟩ := index_root h₃; cases h₄
  cases hr
  have ne : Other r.root := e₂ ▸ e₃ ▸ (by decide : Other "listings")
  replace h : Books 0 _ := Books.other (by exact hB) (by exact ne) hs
  exact AfterC.nil fun _ => AfterC.nil h
theorem setFee_books (σ : State M _) (hB : Books 0 σ) :
    AfterC books σ sumCall[NftMarketplaceTry]{ setFee } (Books 0) := by
  apply AfterC.call; intro a ha
  guarded
  guarded
  step declVal; intro c hc; cases hc
  refine AfterC.guard (by repeat (step decl; intro _)
                          exact AfterC.reverts) ?_
  intro hq
  step assignVal; intro r v t hr _ hs; cases hr
  replace h : Books 0 _ := Books.other (by exact hB) (by decide) hs
  step assignVal; intro r w t' hr hw hs'; cases hr
  have hv : w.val ≤ 1000 := by
    cases hw; exact Int.not_lt.1 (of_decide_eq_false (Option.some.inj (TRes.ofOpt_ok hq)))
  replace h : Books 0 _ := Books.setFee (by exact h) hv hs'
  exact AfterC.nil fun _ => AfterC.nil h
theorem buy_books (σ : State M _) (hB : Books (σ.envVal .msgValue).val σ) :
    AfterC books σ sumCall[NftMarketplaceTry]{ buy } (Books 0) := by
  apply AfterC.call; intro a ha
  guarded
  step assignVal; intro r v t hr hv hs; cases hr
  replace hB : Books (σ.envVal .msgValue).val (σ.withStorage t) := hB.other (by decide) hs
  guarded
  step declCopy; intro r sv hr hf
  guarded
  refine AfterC.guard (by repeat (step decl; intro _)
                          exact AfterC.reverts) ?_
  intro hq
  step deletes; intro r₂ y t₂ hr₂ _ h₂
  obtain ⟨r₃, h₃, e₂⟩ := index_root hr₂; obtain ⟨r₄, h₄, e₃⟩ := index_root h₃; cases h₄
  replace hB := hB.other (e₂ ▸ e₃ ▸ (by decide : Other "listings")) h₂
  step decl; intro _
  apply AfterC.call; intro b hb
  obtain ⟨_, _, hb⟩ := tbind_ok_inv hb; obtain ⟨p, hp, hb⟩ := tbind_ok_inv hb; cases hb
  obtain ⟨_, hm, hq⟩ := tbind_ok_inv hq; cases hm
  obtain ⟨y, hy, hq⟩ := tbind_ok_inv hq; cases hy.symm.trans hp
  have hq := TRes.ofOpt_ok hq
  have hq : (σ.envVal .msgValue : Word) = p :=
    Subtype.ext (of_decide_eq_true ((Bool.not_eq_false' _).mp (show (!decide _) = false from Option.some.inj hq)))
  rw [hq] at hB
  sold hB
theorem feeOf_books (σ : State M _) (hB : Books 0 σ) :
    AfterC books σ sumCall[NftMarketplaceTry]{ feeOf } (Books 0) := by
  step decl; intro _
  apply AfterC.call; intro a ha
  step decl; intro _
  step Capped.localExact; intro f hf
  refine AfterC.nil fun e => ?_
  step Capped.localExact; intro _ _
  exact AfterC.nil hB
theorem list_books (σ : State M _) (hB : Books 0 σ) :
    AfterC books σ sumCall[NftMarketplaceTry]{ list } (Books 0) := by
  apply AfterC.call; intro a ha
  guarded
  guarded
  apply AfterC.tryCall
  · exact hB
  · intro st nt sb r h
    guarded
    refine AfterC.nil ?_
    apply AfterC.det rfl; intro o ho; cases ho
    step memField; intro r _ hp₁ hr _ _
    step memField; intro r _ hp₂ hr _ _
    step fromMem; intro m q t hm hq x hs
    obtain ⟨r₃, h₃, e₂⟩ := index_root hq; obtain ⟨r₄, h₄, e₃⟩ := index_root h₃; cases h₄
    replace h : Books 0 _ := Books.other (by exact h) (e₂ ▸ e₃ ▸ (by decide : Other "listings")) hs
    exact AfterC.nil fun _ => AfterC.nil h
  · exact AfterC.reverts
  · exact fun _ => AfterC.reverts
  · exact AfterC.reverts
theorem cancelListing_books (σ : State M _) (hB : Books 0 σ) :
    AfterC books σ sumCall[NftMarketplaceTry]{ cancelListing } (Books 0) := by
  apply AfterC.call; intro a ha
  guarded
  step deletes; intro r₂ y t₂ hr₂ _ h₂
  obtain ⟨r₃, h₃, e₂⟩ := index_root hr₂; obtain ⟨r₄, h₄, e₃⟩ := index_root h₃; cases h₄
  replace h : Books 0 _ := Books.other (by exact hB) (e₂ ▸ e₃ ▸ (by decide : Other "listings")) h₂
  exact AfterC.nil fun _ => AfterC.nil h
theorem setPaused_books (σ : State M _) (hB : Books 0 σ) :
    AfterC books σ sumCall[NftMarketplaceTry]{ setPaused } (Books 0) := by
  apply AfterC.call; intro a ha
  guarded
  step assignVal; intro r v t hr _ hs; cases hr
  replace h : Books 0 _ := Books.other (by exact hB) (by decide) hs
  exact AfterC.nil fun _ => AfterC.nil h
theorem transferOwnership_books (σ : State M _) (hB : Books 0 σ) :
    AfterC books σ sumCall[NftMarketplaceTry]{ transferOwnership } (Books 0) := by
  apply AfterC.call; intro a ha
  guarded
  guarded
  repeat (step decl; intro _)
  step assignVal; intro r v t hr _ hs; cases hr
  replace h : Books 0 _ := Books.other (by exact hB) (by decide) hs
  exact AfterC.nil fun _ => AfterC.nil h

end Solidity.Examples.Stress.NftMarketplace
