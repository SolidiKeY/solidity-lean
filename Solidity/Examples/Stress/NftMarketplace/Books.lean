import Solidity.Examples.Stress.NftMarketplace.Contract
import Solidity.Examples.Stress.NftMarketplace.Rules

/-!
# NftMarketplace: the books

`Books e σ`: the balance covers every pending withdrawal, every escrowed offer and `e` more, and
the fee is within its cap. Below, what each kind of write does to them.
-/

namespace Solidity.Examples.Stress.NftMarketplace
open MappingSum Lifetime Solidity.Examples.SumInvariants Operations
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
/-- The marketplace, with the token call of `list` in `try` form. -/
abbrev M := NftMarketplaceTry
/-- The type of an offer. -/ abbrev offerS := "Offer{maker:address;collection:address;tokenId:uint;amount:uint;expiry:uint}"
/-- `pendingWithdrawals`. -/ abbrev pending : MapSlot M := ⟨"pendingWithdrawals", rfl⟩
/-- `feeBps`. -/ abbrev fee : SRef M (.prim .uint) := .ofRoot "feeBps" rfl
/-- `offers[k]`. -/
abbrev offerAt (k : Word) := (SRef.ofRoot (C := M) "offers" rfl).index .map k
/-- `offers[k].amount`. -/
abbrev amountAt (k : Word) : SRef M (.prim .uint) := (offerAt k).field (f := "amount") rfl
/-- The ether all offers hold in escrow. -/
def escrow (s : Storage M) : Int := bsum (extend fun k => readWord s (amountAt k)) (2^256)
/-- All that may be asked back: the pending withdrawals and the escrowed offers. -/
def liab (s : Storage M) : Int := pending.sum s + escrow s
variable {Γ : Ctx} {σ : State M Γ} {s t : Storage M} {e : Int}
/-- The books: the fee is within its cap, and the balance covers the liabilities and `e` more. -/
def Books (e : Int) (σ : State M Γ) : Prop :=
  readWord σ.storage fee ≤ 1000 ∧ liab σ.storage + e ≤ σ.selfBalance.val

theorem escrow_congr {k : Word} (h : ∀ j, j ≠ k → readWord t (amountAt j) = readWord s (amountAt j)) :
    escrow t = escrow s - readWord s (amountAt k) + readWord t (amountAt k) := by
  have e := bsum_replace (f := extend fun j => readWord s (amountAt j))
    (g := extend fun j => readWord t (amountAt j)) (k := k.val.toNat) (fun i hi => by
      unfold extend; split
      · exact h _ fun e => hi (e ▸ (Int.toNat_natCast i).symm)
      · rfl) (2^256)
  have hk := word_bounds k; unfold Semantics.uintBound at hk
  rw [if_pos (by omega), extend_word, extend_word] at e; exact e
/-- A write at `offers[k]`. -/
theorem escrow_save {k : Word} {v : SVal _} (h : s.save (offerAt k) v = some t) :
    escrow t = escrow s - readWord s (amountAt k) + readWord t (amountAt k) :=
  escrow_congr fun j ne => read_frame (by
    unfold SRef.labels
    show Theory.diverges [.root "offers", .key ⟨.uint, k⟩] [.root "offers", .key ⟨.uint, j⟩, .field "amount"] = true
    simp [Theory.diverges, ne.symm]) h
/-- A write below another root leaves a word alone. -/
theorem read_other {T : Ty} {r : SRef M T} {p : SRef M (.prim .uint)} {v : SVal T} (ne : r.root ≠ p.root)
    (h : s.save r v = some t) : readWord t p = readWord s p :=
  read_frame (by
    rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
    simp only [Semantics.Selector.root.injEq]; exact ne) h
theorem escrow_frame {T : Ty} {r : SRef M T} {v : SVal T} (ne : r.root ≠ "offers")
    (h : s.save r v = some t) : escrow t = escrow s := by
  unfold escrow; congr 2; funext k; exact read_other ne h
/-- The roots the books depend on. -/
abbrev Other (n : Name) : Prop := n ≠ "pendingWithdrawals" ∧ n ≠ "offers" ∧ n ≠ "feeBps"
theorem Books.other {T : Ty} {r : SRef M T} {v : SVal T} (h : Books e σ) (ne : Other r.root)
    (hs : σ.storage.save r v = some t) : Books e (σ.withStorage t) := by
  show readWord t fee ≤ 1000 ∧ pending.sum t + escrow t + e ≤ σ.selfBalance.val
  rw [read_other ne.2.2 hs, pending.frame ne.1 hs, escrow_frame ne.2.1 hs]; exact h
/-- Crediting `pendingWithdrawals[k]`. -/
theorem Books.credit {k v : Word} (h : Books e σ) (hs : σ.storage.save (pending.cell k) (.prim v) = some t) :
    Books (e + readWord σ.storage (pending.cell k) - v.val) (σ.withStorage t) := by
  show readWord t fee ≤ 1000 ∧ pending.sum t + escrow t + _ ≤ σ.selfBalance.val
  have hp := pending.sum_save _ _ _ _ hs
  rw [read_other (show "pendingWithdrawals" ≠ "feeBps" by decide) hs, hp,
    escrow_frame (show "pendingWithdrawals" ≠ "offers" by decide) hs]
  refine ⟨h.1, ?_⟩; have : pending.sum σ.storage + escrow σ.storage + e ≤ _ := h.2; omega
/-- Writing `offers[k]`. -/
theorem Books.offer {k : Word} {v : SVal _} (h : Books e σ) (hs : σ.storage.save (offerAt k) v = some t) :
    Books (e + readWord σ.storage (amountAt k) - readWord t (amountAt k)) (σ.withStorage t) := by
  show readWord t fee ≤ 1000 ∧ pending.sum t + escrow t + _ ≤ σ.selfBalance.val
  rw [read_other (show "offers" ≠ "feeBps" by decide) hs,
    pending.frame (show "offers" ≠ "pendingWithdrawals" by decide) hs, escrow_save hs]
  refine ⟨h.1, ?_⟩; have : pending.sum σ.storage + escrow σ.storage + e ≤ _ := h.2; omega
theorem Books.weaken {d : Int} (h : Books e σ) (hd : d ≤ e) : Books d σ :=
  ⟨h.1, Int.le_trans (Int.add_le_add_left hd _) h.2⟩
theorem escrow_initial : escrow (Storage.init M) = 0 := by
  unfold escrow; refine Eq.trans ?_ (bsum_zero (2^256)); apply congrArg (fun f => bsum f (2^256))
  funext i; unfold extend; split
  · unfold readWord Storage.find Storage.init; dsimp only [SRef.field, SRef.index, SRef.ofRoot]
    rw [SFields.dflt_get (show M.rootType "offers" = some _ from rfl)]
    have hd : ∀ T, SVal.dflt (.ref (.mapping .uint T)) = .map .nil (SVal.dflt T) := fun _ => rfl
    have h : ∀ k : Word, (SVal.dflt (.ref (.mapping .uint (.ref (.struct offerS))))).find
        (.key k (.field (f := "amount") (U := .prim .uint) (by rfl) .nil)) = some (.prim (PrimTy.dflt .uint)) := fun k => by
      rw [hd, SVal.find_key, SMap.toList_nil]; rfl
    exact congrArg (fun o : Option (SVal (.prim .uint)) => match o with | some (.prim v) => v.val | none => 0) (h _)
  · rfl
/-- What `offers[k].amount` reads, from the whole offer. -/
theorem amount_of {k : Word} {sv : SVal (.ref (.struct offerS))} (h : s.find (offerAt k) = some sv) {v : Word}
    (hv : sv.find (.field (f := "amount") (U := .prim .uint) rfl .nil) = some (.prim v)) : readWord s (amountAt k) = v.val := by
  have : s.find (amountAt k) = some (.prim v) :=
    (Storage.find_append s (offerAt k) (.field (f := "amount") (U := .prim .uint) rfl .nil)).trans (by rw [h]; exact hv)
  unfold readWord; rw [this]
/-- What foreign code finds and must hand back: the books in order. Payments may call back. -/
def books : StateInv M := { holds := Books 0, pay := true }
/-- `pendingWithdrawals[k] += a;`. -/
theorem Books.add {Γ : Ctx} {σ : State M Γ} {e : Int} {t : Storage M} {k a v : Word} (h : Books e σ)
    (hv : compoundT .add .uint (readWord σ.storage (pending.cell k)) a.val = some v)
    (hs : σ.storage.save (pending.cell k) (.prim v) = some t) : Books (e - a.val) (σ.withStorage t) :=
  (h.credit hs).weaken (by have := Accounting.checked (x := readWord σ.storage (pending.cell k) + a.val) hv; omega)
/-- The fee is at most the price. -/
theorem fee_le {Γ : Ctx} {σ : State M Γ} {e : Int} {p b : Simple M Γ .uint} {h₁ h₂ h₃ h₄} {f : Word} (h : Books e σ)
    (hb : (b.evalT σ : Word).val = 10000)
    (hf : (Val.binop (C := M) .div h₁ h₂ (.binop .mul h₃ h₄ (.simple p) (.read (.root "feeBps" rfl))) (.simple b)).evalT σ = .ok f) :
    f.val ≤ (p.evalT σ : Word).val := by
  obtain ⟨m, hm, hf⟩ := tbind_ok_inv hf
  obtain ⟨q, hq, hm⟩ := tbind_ok_inv hm; cases hq
  obtain ⟨r, hr, e₁⟩ := evalRoot (σ := σ) (name := "feeBps") rfl
  replace hm : (Val.evalT σ (.read (.root "feeBps" rfl)) >>= fun y => TRes.ofOpt (BinOp.mul.evalT h₃ (p.evalT σ) y)) = .ok m := hm
  replace hf : TRes.ofOpt (BinOp.div.evalT h₁ m (b.evalT σ)) = .ok f := hf
  rw [hr] at hm
  have hm := Accounting.checked (x := (p.evalT σ : Word).val * r.val) (TRes.ofOpt_ok hm)
  have hf := TRes.ofOpt_ok hf
  simp only [BinOp.evalT, BinOp.evalNum, BinOp.arithInt, hb] at hf
  have hf := Accounting.checked (x := m.val.tdiv 10000) hf
  have hr : r.val ≤ 1000 := e₁ ▸ h.1
  have hp := (word_bounds (p.evalT σ)).1
  have := Int.mul_le_mul_of_nonneg_left hr hp
  have h0 := Int.mul_nonneg hp (word_bounds r).1
  rw [hf, hm, Int.tdiv_eq_ediv_of_nonneg h0]; omega
theorem reset_amount (x : SVal (.ref (.struct offerS))) :
    x.defaultOf.find (.field (f := "amount") (U := .prim .uint) rfl .nil) = some (.prim (PrimTy.dflt .uint)) := by
  rw [SVal.find_defaultOf_field, SVal.defaultOf_prim']; rfl

/-- The `amount` of a whole offer. -/
abbrev amountIn (x : SVal (.ref (.struct offerS))) : Word :=
  ((SVal.view x : SFields _).get (f := "amount") (T := .prim .uint) rfl).view
theorem amount_view {k : Word} {x : SVal (.ref (.struct offerS))} (h : s.find (offerAt k) = some x) :
    readWord s (amountAt k) = (amountIn x).val := amount_of h (by
  cases x; rw [SVal.find_field]; unfold amountIn; rw [SVal.view_struct]
  rename_i fs; cases h : fs.get (f := "amount") (T := .prim .uint) rfl; rfl)
/-- `delete offers[k];`: its ether is owed to nobody yet. -/
theorem Books.release {k : Word} {x : SVal (.ref (.struct offerS))} (h : Books 0 σ)
    (hs : σ.storage.save (offerAt k) x.defaultOf = some t) :
    Books (readWord σ.storage (amountAt k)) (σ.withStorage t) := by
  have := h.offer hs; rw [amount_of (Storage.find_save_same hs) (reset_amount x)] at this
  exact this.weaken (by show _ ≤ 0 + _ - (0:Int); omega)

theorem overlay_amount (o n : SVal (.ref (.struct offerS))) {v : Word}
    (h : n.find (.field (f := "amount") (U := .prim .uint) rfl .nil) = some (.prim v)) :
    (o.overlay n).find (.field (f := "amount") (U := .prim .uint) rfl .nil) = some (.prim v) := by
  cases o; cases n; rw [SVal.overlay_struct, SVal.find_field, SFields.get_overlay]
  rw [SVal.find_field] at h; revert h
  generalize SFields.get _ _ = a, SFields.get _ _ = b; cases a; cases b; rw [SVal.overlay_prim]; exact id
/-- What a storage read evaluates to. -/
theorem evalRead {Γ : Ctx} {σ : State M Γ} {l : Loc M Γ (.prim .uint)} {p v} (hl : l.resolveT σ = .ok p)
    (h : (Val.read l).evalT σ = .ok v) : v.val = readWord σ.storage p := by
  obtain ⟨q, hq, h⟩ := tbind_ok_inv h; cases hl.symm.trans hq
  obtain ⟨w, hw, h⟩ := tbind_ok_inv h; cases h
  unfold readWord; rw [TRes.ofOpt_ok hw]; cases w; rfl
/-- A payment out of the surplus. -/
theorem Books.pay {Γ : Ctx} {σ : State M Γ} {r amt : Word} (h : Books amt.val σ) (hc : σ.canPay r amt = true) :
    Books 0 (σ.pay r amt.1) := by
  have hc : amt.val ≤ σ.selfBalance.val := of_decide_eq_true ((Bool.and_eq_true _ _ ▸ hc).1)
  refine ⟨h.1, ?_⟩; show liab σ.storage + 0 ≤ _
  have := h.2; have := (word_bounds amt).1; rw [pay_balance hc]; split <;> omega
/-- Another fee, within the cap. -/
theorem Books.setFee {Γ : Ctx} {σ : State M Γ} {e : Int} {t : Storage M} {v : Word} (h : Books e σ) (hv : v.val ≤ 1000)
    (hs : σ.storage.save fee (.prim v) = some t) : Books e (σ.withStorage t) := by
  show readWord t fee ≤ 1000 ∧ pending.sum t + escrow t + e ≤ σ.selfBalance.val
  rw [read_save hs, pending.frame (by decide) hs, escrow_frame (by decide) hs]; exact ⟨hv, h.2⟩

end Solidity.Examples.Stress.NftMarketplace
