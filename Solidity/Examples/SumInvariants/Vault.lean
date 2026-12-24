import Solidity.Examples.Benchmark.Defi.ERC4626.Shares
import Solidity.Examples.Benchmark.Defi.FixedRateVault
import Solidity.Calculus.PaymentConditions
import Solidity.Semantics.Lifetime

/-!
# FixedRateVault: the shares of all holders sum to the supply, and the managed assets cover them

Facts about `deposit` and `withdraw` of `Benchmark/Defi/FixedRateVault.lean`, unchanged.
The invariant `solvent` is `sum(shares) == totalSupply` and `totalAssets == totalSupply`.
It holds at deployment (`initial`) and every successful call keeps it (`deposit_keeps`,
`withdraw_keeps`). Under it no holder has more shares than `totalAssets` (`shares_le`), so of
the subtractions in `withdraw` only the first can fail (`later_subtractions`,
`withdraw_succeeds`); without it `totalAssets -= assets` can (`withdraw_needs_solvent`).

**The storage across the transfer**, which `withdraw` makes after its three writes. Two readings:
* `Prog.run`, which `⊢` and `Keeps` are about: a transfer changes the ledger and the balance
  (`State.pay`), never the storage (`TRun.transfer_storage`, `Theory/CallerModel/Static.lean`).
  `withdraw_keeps` and `withdraw_others` need no premise on the payee.
* `ExecP J` (`Semantics/Callback.lean`): the payee may call back. Control leaves only where `J`
  holds and comes back in *any* storage satisfying `J`. What the callee keeps is the hypothesis
  `callee : CalleeKeeps J _` (`J` is exactly that fact; for another `J` use `withdraw_runs`) of
  `withdraw_keeps_callback` and `withdraw_others_callback`.
  It is used at the transfer only.

**Not shown.** `totalAssets` counts managed deposits, so `solvent` says nothing about the
contract's real balance. What follows from the meaning of a payment is about one call, in the
reading without callbacks, from a premise on its entry state: `deposit_covered`,
`withdraw_covered`. No invariant over a sequence of transactions is stated.

The first section is not about this contract; its lemmas are here only because this step
adds one file.
-/

namespace Solidity.Examples.SumInvariants.Vault
open MappingSum Operations
open Accounting (checked)
open Benchmark.Defi.FixedRateVault (FixedRateVault)

/-! ## Any contract -/
section
variable {C : Contract} {Γ Δ Ξ : Ctx}

namespace AfterC
variable {J : StateInv C} {σ : State C Γ} {Q : State C Δ → Prop}
/-- An internal call entered with its evaluated arguments. Unlike `inline` it keeps
the contract's balance, not only the storage and the transaction. -/
theorem enter {ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Ξ}
    {body : Prog C (rs ++ ps) Γf} {P : Prog C Ξ Δ}
    (h : ∀ a, args.evalT σ = .ok a → AfterC J (ret.enterT (σ.withEnv a)).st body
      fun u => ∀ v : State C Ξ, v.glob = u.glob → AfterC J v P Q) :
    AfterC J σ (.cons (.call f args ret body) P) Q := by
  apply AfterC.cons; intro o he
  rcases he.call_cases with ⟨_, _, rfl⟩ | ⟨a, o', ha, hb, rfl⟩
  · trivial
  have := h a ha _ hb
  cases o' with
  | ok o => exact this _ rfl
  | halt => trivial
  | violated => exact this
/-- A transfer: `J` is owed once the payment is booked, and is all that is known of the
storage, the ledger and the balance after it. If payments do not call back, the state after
it is the booked one, which is one of these. -/
theorem transfer {r a : Simple C Γ .uint} {P : Prog C Γ Δ}
    (h : σ.canPay (r.evalT σ) (a.evalT σ) = true →
      J.at (σ.pay (r.evalT σ) (a.evalT σ).1) ∧
      ∀ st nt sb, J.at ((σ.pay (r.evalT σ) (a.evalT σ).1).havoc st nt sb) →
        AfterC J ((σ.pay (r.evalT σ) (a.evalT σ).1).havoc st nt sb) P Q) :
    AfterC J σ (.cons (.transfer (.simple r) (.simple a)) P) Q := by
  have ok : ∀ o, TRun.transfer (.simple r) (.simple a) σ = .ok o →
      σ.canPay (r.evalT σ) (a.evalT σ) = true ∧ o.st = σ.pay (r.evalT σ) (a.evalT σ).1 := by
    intro o ho; rw [PaymentWitness.transfer_run] at ho
    split at ho
    · cases ho; exact ⟨by assumption, rfl⟩
    · cases ho
  apply AfterC.cons; intro o he
  cases he with
  | det hf =>
    change Commits _ (COut.ofRes (TRun.transfer (.simple r) (.simple a) σ))
    cases hr : TRun.transfer (.simple r) (.simple a) σ with
    | error => trivial
    | ok o =>
      obtain ⟨hc, e⟩ := ok o hr
      show AfterC J o.st P Q
      rw [e]; exact (h hc).2 _ _ _ (h hc).1
  | transferHalt => trivial
  | transferViolated _ ht hJ => obtain ⟨hc, e⟩ := ok _ ht; exact hJ (e ▸ (h hc).1)
  | @transferResume _ _ _ _ o₁ _ _ _ _ ht _ hk =>
    obtain ⟨hc, e⟩ := ok _ ht
    show AfterC J (o₁.st.havoc _ _ _) P Q
    rw [e] at hk ⊢; exact (h hc).2 _ _ _ hk
end AfterC

/-- With payments that do not call back, a run that is reached is the run. -/
theorem Reaches.run {J : StateInv C} {σ : State C Γ} {P : Prog C Γ Δ} {Q : State C Δ → Prop}
    (hf : P.callsBack J.pay = false) (h : Reaches J σ P Q) : ∃ o, Prog.run σ P = .ok o ∧ Q o.st := by
  obtain ⟨o, he, hq⟩ := h
  have e := Prog.eq_run J P hf he
  cases hr : Prog.run σ P with
  | error => change _ = COut.ofRes (Prog.run σ P) at e; rw [hr] at e; cases e
  | ok o' => change _ = COut.ofRes (Prog.run σ P) at e; rw [hr] at e; cases e; exact ⟨_, rfl, hq⟩

/-- Changes compose; `Moved.trans` is the case where they cancel. -/
theorem Moved.comp {m : MapSlot C} {p : SRef C (.prim .uint)} {k : Word} {d e : Int}
    {s t u : Storage C} (h : Moved m p k d s t) (g : Moved m p k e t u) :
    Moved m p k (d + e) s u :=
  ⟨fun j hj => (g.others j hj).trans (h.others j hj), by have := h.gap; have := g.gap; omega⟩
/-- A read below another state variable than the one written. -/
theorem read_off {T : Ty} {r : SRef C T} {x : SVal T} {q : SRef C (.prim .uint)}
    {s t : Storage C} (ne : r.root ≠ q.root) (hs : s.save r x = some t) :
    readWord t q = readWord s q := by
  apply read_frame _ hs; rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact ne
/-- Every declared word starts at zero. -/
theorem initial_read (p : SRef C (.prim .uint)) (h : p.path.total = true) :
    readWord (Storage.init C) p = 0 := by
  unfold readWord; rw [Storage.find_init_total p h]; rfl
/-- A checked subtraction is defined exactly when it takes at most the value read. -/
theorem sub_isSome {s : Storage C} {p : SRef C (.prim .uint)} {a : Word} :
    (compoundT .sub .uint (readWord s p) a.val).isSome ↔ a.val ≤ readWord s p := by
  constructor
  · intro h; obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
    have := checked (x := readWord s p - a.val) hv
    have := PrimTy.uint_nonneg v; omega
  · intro h
    have hb := bounds s p; have := PrimTy.uint_nonneg a
    unfold Semantics.uintBound at hb
    exact Option.isSome_iff_exists.2 ⟨_, dif_pos (decide_eq_true ⟨by omega, by omega⟩)⟩
/-- A checked `p -= a` with `a` at most the value read runs: its write succeeds too. -/
theorem sub_runs {σ : State C Γ} {p : SRef C (.prim .uint)} {a : Word}
    (ht : p.path.total = true) (h : a.val ≤ readWord σ.storage p) :
    ∃ v t, compoundT .sub .uint (readWord σ.storage p) a.val = some v ∧
      σ.storage.save p (.prim v) = some t ∧
      opStoreT σ .sub p a = .ok ⟨σ.withStorage t, List.prefix_refl _⟩ := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (sub_isSome.2 h)
  obtain ⟨t, hs⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total σ.storage p ht (.prim v))
  obtain ⟨w, hf⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total σ.storage p ht)
  refine ⟨v, t, hv, hs, ?_⟩
  cases w with
  | prim w =>
    have hw : compoundT .sub .uint (PrimTy.key w) (PrimTy.key a) = some v := by
      rw [← hv]; unfold readWord; rw [hf]; rfl
    unfold opStoreT; rw [hf]
    change (TRes.ofOpt (compoundT .sub .uint (PrimTy.key w) (PrimTy.key a)) >>= _) = _
    rw [hw]
    change (TRes.ofOpt (σ.storage.save p _) >>= _) = _
    rw [hs]; rfl
end

/-! ## The vault -/
attribute [local irreducible] bsum

/-- `shares`. -/ abbrev shares : MapSlot FixedRateVault := ⟨"shares", rfl⟩
/-- `totalSupply`. -/ abbrev supply : SRef FixedRateVault (.prim .uint) := .ofRoot "totalSupply" rfl
/-- `totalAssets`. -/ abbrev assets : SRef FixedRateVault (.prim .uint) := .ofRoot "totalAssets" rfl
/-- The invariant: `sum(shares) == totalSupply` (`equals`, of which `conserved` is the case
of a mapping called `balanceOf`) and `totalAssets == totalSupply`. -/
def solvent (s : Storage FixedRateVault) : Prop :=
  equals shares supply s ∧ readWord s assets = readWord s supply

/-- What `deposit` (`d` the value) and `withdraw` (`d` minus the amount) do to the storage. -/
structure Booked (k : Word) (d : Int) (s t : Storage FixedRateVault) : Prop where
  moved : Moved shares supply k 0 s t
  own : readWord t (shares.cell k) = readWord s (shares.cell k) + d
  assets : readWord t assets = readWord s assets + d
  supply : readWord t supply = readWord s supply + d
/-- Either function's writes keep the invariant. -/
theorem Booked.keeps {k : Word} {d : Int} {s t : Storage FixedRateVault} (h : Booked k d s t)
    (hi : solvent s) : solvent t :=
  ⟨h.moved.keeps hi.1, by have := h.assets; have := h.supply; have := hi.2; omega⟩
/-- The three writes, in the order of both functions. -/
theorem booked {k v₁ v₂ v₃ : Word} {d : Int} {s s₁ s₂ s₃ : Storage FixedRateVault}
    (c₁ : v₁.val = readWord s (shares.cell k) + d)
    (h₁ : s.save (shares.cell k) (.prim v₁) = some s₁)
    (c₂ : v₂.val = readWord s₁ assets + d) (h₂ : s₁.save assets (.prim v₂) = some s₂)
    (c₃ : v₃.val = readWord s₂ supply + d) (h₃ : s₂.save supply (.prim v₃) = some s₃) :
    Booked k d s s₃ where
  moved := (Moved.comp (.entry rfl (by decide) c₁ h₁) (.off (by decide) (by decide) h₂)).trans
    (.supply (by decide) c₃ h₃) (by omega)
  own := by
    rw [read_off (q := shares.cell k) (by exact (by decide : "totalSupply" ≠ "shares")) h₃,
      read_off (q := shares.cell k) (by exact (by decide : "totalAssets" ≠ "shares")) h₂,
      read_save h₁, c₁]
  assets := by
    rw [read_off (q := assets) (by exact (by decide : "totalSupply" ≠ "totalAssets")) h₃,
      read_save h₂, c₂, read_off (q := assets) (by exact (by decide : "shares" ≠ "totalAssets")) h₁]
  supply := by
    rw [read_save h₃, c₃,
      read_off (q := supply) (by exact (by decide : "totalAssets" ≠ "totalSupply")) h₂,
      read_off (q := supply) (by exact (by decide : "shares" ≠ "totalSupply")) h₁]

/-- One statement that calls nobody back, by its `After` rule. -/
local macro "step " rule:ident : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply $rule))
/-- The states `withdraw`'s specified call is entered in: a snapshot and the argument. -/
abbrev Entry := State FixedRateVault [.old, .val .uint]
/-- The argument of `withdraw`. -/ abbrev amount (σ : Entry) : Word := σ.env.2.1

section
variable {J : StateInv FixedRateVault} {K : State FixedRateVault [] → Prop}
/-- Every callback run of `deposit`: it calls nobody, so nothing is asked of `J`. -/
theorem deposit_runs {σ : State FixedRateVault [.old]}
    (h : ∀ s, Booked σ.tx.msgSender σ.tx.msgValue.val σ.storage s → K (σ.glob.withStorage s)) :
    AfterC J σ sumCall[FixedRateVault]{ deposit } (K ·.glob) := by
  apply AfterC.enter; intro a _
  step mapOp; intro _ s₁ c₁ h₁
  step rootOp; intro _ s₂ c₂ h₂
  step rootOp; intro _ s₃ c₃ h₃
  apply AfterC.nil; intro v hv
  apply AfterC.nil; rw [hv]
  exact h s₃ (booked (checked c₁) h₁ (checked c₂) h₂ (checked c₃) h₃)
/-- The state in which `withdraw` hands over control: the three writes done, the payment booked. -/
abbrev paid (σ : Entry) (s : Storage FixedRateVault) : State FixedRateVault [] :=
  (σ.glob.withStorage s).pay σ.tx.msgSender (amount σ).val
/-- Every callback run of `withdraw`: `J` is owed at the transfer, after the three writes,
and is all that is known of the storage, the ledger and the balance when it returns. -/
theorem withdraw_runs {σ : Entry}
    (h : ∀ s, Booked σ.tx.msgSender (-(amount σ).val) σ.storage s →
      σ.canPay σ.tx.msgSender (amount σ) = true → J.holds (paid σ s) ∧
      ∀ st nt sb, J.holds ((paid σ s).havoc st nt sb) → K ((paid σ s).havoc st nt sb)) :
    AfterC J σ sumCall[FixedRateVault]{ withdraw } (K ·.glob) := by
  apply AfterC.enter; intro a ha; cases ha
  step mapOp; intro _ s₁ c₁ h₁
  step rootOp; intro _ s₂ c₂ h₂
  step rootOp; intro _ s₃ c₃ h₃
  have hb := booked ((checked c₁).trans Int.sub_eq_add_neg) h₁
    ((checked c₂).trans Int.sub_eq_add_neg) h₂
    ((checked c₃).trans Int.sub_eq_add_neg) h₃
  apply AfterC.transfer; intro hc
  have := h s₃ hb hc
  refine ⟨this.1, fun st nt sb hj => ?_⟩
  apply AfterC.nil; intro v hv
  apply AfterC.nil; rw [hv]
  exact this.2 st nt sb hj
end

/-- The invariant holds at deployment (the contract has no constructor). -/
theorem initial : solvent (Storage.init FixedRateVault) :=
  ⟨by unfold equals; rw [MapSlot.initial, initial_read _ rfl],
    by rw [initial_read _ rfl, initial_read _ rfl]⟩

/-- What a successful `deposit` did. -/
theorem deposit_ran {σ : State FixedRateVault [.old]} {o}
    (h : Prog.run σ sumCall[FixedRateVault]{ deposit } = .ok o) :
    Booked σ.tx.msgSender σ.tx.msgValue.val σ.storage o.st.storage ∧
      o.st.selfBalance = σ.selfBalance :=
  (deposit_runs (J := ⟨fun _ => True, false⟩) (K := fun g =>
    Booked σ.tx.msgSender σ.tx.msgValue.val σ.storage g.storage ∧ g.selfBalance = σ.selfBalance)
    fun _ hb => ⟨hb, rfl⟩).run o h
/-- What a successful `withdraw` did. -/
theorem withdraw_ran {σ : Entry} {o} (h : Prog.run σ sumCall[FixedRateVault]{ withdraw } = .ok o) :
    Booked σ.tx.msgSender (-(amount σ).val) σ.storage o.st.storage ∧
      σ.canPay σ.tx.msgSender (amount σ) = true ∧
      o.st.selfBalance = (σ.pay σ.tx.msgSender (amount σ).val).selfBalance :=
  let K : State FixedRateVault [] → Prop := fun g =>
    Booked σ.tx.msgSender (-(amount σ).val) σ.storage g.storage ∧
      σ.canPay σ.tx.msgSender (amount σ) = true ∧
      g.selfBalance = (σ.pay σ.tx.msgSender (amount σ).val).selfBalance
  (withdraw_runs (J := ⟨K, true⟩) (K := K) fun _ hb hc => ⟨⟨hb, hc, rfl⟩, fun _ _ _ hj => hj⟩).run o h

/-- A successful `deposit` keeps the invariant. -/
theorem deposit_keeps : Keeps solvent sumCall[FixedRateVault]{ deposit } :=
  fun _ _ hi h => (deposit_ran h).1.keeps hi
/-- A successful `withdraw` keeps the invariant. -/
theorem withdraw_keeps : Keeps solvent sumCall[FixedRateVault]{ withdraw } :=
  fun _ _ hi h => (withdraw_ran h).1.keeps hi

/-- **No holder has more shares than the managed assets.** -/
theorem shares_le {s : Storage FixedRateVault} (hi : solvent s) (k : Word) :
    readWord s (shares.cell k) ≤ readWord s assets := by
  have := shares.le_sum s k; have h : shares.sum s = readWord s supply := hi.1
  have := hi.2; omega

/-- Once `shares[k] -= a` has passed its check, so do `totalAssets -= a` and `totalSupply -= a`,
each in the storage where it runs. -/
theorem later_subtractions {s s₁ : Storage FixedRateVault} {k a v₁ : Word} (hi : solvent s)
    (c₁ : compoundT .sub .uint (readWord s (shares.cell k)) a.val = some v₁)
    (h₁ : s.save (shares.cell k) (.prim v₁) = some s₁) :
    (compoundT .sub .uint (readWord s₁ assets) a.val).isSome ∧
      ∀ v₂ s₂, s₁.save assets (.prim v₂) = some s₂ →
        (compoundT .sub .uint (readWord s₂ supply) a.val).isSome := by
  have e₁ : readWord s₁ assets = readWord s assets :=
    read_off (by exact (by decide : "shares" ≠ "totalAssets")) h₁
  have e₂ (v₂ s₂) (h₂ : s₁.save assets (.prim v₂) = some s₂) :
      readWord s₂ supply = readWord s supply :=
    (read_off (by exact (by decide : "totalAssets" ≠ "totalSupply")) h₂).trans
      (read_off (by exact (by decide : "shares" ≠ "totalSupply")) h₁)
  have := shares_le hi k; have := hi.2
  have hv := checked (x := readWord s (shares.cell k) - a.val) c₁
  have := PrimTy.uint_nonneg v₁
  exact ⟨sub_isSome.2 (by omega), fun v₂ s₂ h₂ => sub_isSome.2 (by have := e₂ v₂ s₂ h₂; omega)⟩

attribute [local semireducible] Path.append Path.index in
/-- Under the invariant `withdraw` succeeds exactly when the caller has the shares and the
payment is funded and accepted: no subtraction after the first can fail. -/
theorem withdraw_succeeds {σ : Entry} (hi : solvent σ.storage) :
    (∃ o, Prog.run σ sumCall[FixedRateVault]{ withdraw } = .ok o) ↔
      (amount σ).val ≤ readWord σ.storage (shares.cell σ.tx.msgSender) ∧
      σ.canPay σ.tx.msgSender (amount σ) = true := by
  constructor
  · rintro ⟨o, h⟩
    obtain ⟨hb, hc, -⟩ := withdraw_ran h
    have := hb.own; have := (bounds o.st.storage (shares.cell σ.tx.msgSender)).1
    exact ⟨by omega, hc⟩
  rintro ⟨hs, hp⟩
  let σ₀ : State FixedRateVault [.val .uint] := σ.withEnv (Δ := [.val .uint]) (amount σ, ())
  obtain ⟨v₁, s₁, c₁, h₁, r₁⟩ := sub_runs (σ := σ₀) (p := shares.cell σ.tx.msgSender) rfl hs
  have l := later_subtractions hi c₁ h₁
  obtain ⟨v₂, s₂, -, h₂, r₂⟩ := sub_runs (σ := σ₀.withStorage s₁) (p := assets)
    (a := amount σ) rfl (sub_isSome.1 l.1)
  obtain ⟨v₃, s₃, -, h₃, r₃⟩ := sub_runs (σ := σ₀.withStorage s₁ |>.withStorage s₂) (p := supply)
    (a := amount σ) rfl (sub_isSome.1 (l.2 _ _ h₂))
  have r₄ := (PaymentWitness.transfer_run (σ₀.withStorage s₃) (.env .msgSender rfl) (.local .here)).trans
    (if_pos hp)
  have r : Reaches ⟨fun _ => True, false⟩ σ sumCall[FixedRateVault]{ withdraw } fun _ => True := by
    refine .inline (a := (amount σ, ())) rfl ?_
    exact .det rfl r₁ (.det rfl r₂ (.det rfl r₃ (.det rfl r₄ (.nil fun _ _ => .nil trivial))))
  exact (Reaches.run rfl r).imp fun _ h => h.1

/-- A successful `deposit` leaves every holder's shares but the caller's. -/
theorem deposit_others {σ : State FixedRateVault [.old]} {o}
    (h : Prog.run σ sumCall[FixedRateVault]{ deposit } = .ok o) {holder : Word}
    (ne : holder ≠ σ.tx.msgSender) :
    readWord o.st.storage (shares.cell holder) = readWord σ.storage (shares.cell holder) :=
  (deposit_ran h).1.moved.others holder ne
/-- A successful `withdraw` leaves every holder's shares but the caller's. -/
theorem withdraw_others {σ : Entry} {o}
    (h : Prog.run σ sumCall[FixedRateVault]{ withdraw } = .ok o) {holder : Word}
    (ne : holder ≠ σ.tx.msgSender) :
    readWord o.st.storage (shares.cell holder) = readWord σ.storage (shares.cell holder) :=
  (withdraw_ran h).1.moved.others holder ne

section
variable {J : StateInv FixedRateVault}
/-- `withdraw` keeps the invariant if the callee does (`callee`: used at the transfer, for the
exit, where the three writes have kept it, and for the return). -/
theorem withdraw_keeps_callback (callee : CalleeKeeps J solvent) {σ : Entry} (hi : solvent σ.storage) :
    AfterC J σ sumCall[FixedRateVault]{ withdraw } (solvent ·.storage) :=
  withdraw_runs (K := (solvent ·.storage)) fun _ hb _ =>
    ⟨(callee _).2 (hb.keeps hi), fun _ _ _ hj => (callee _).1 hj⟩
/-- `withdraw` leaves `holder`'s shares if the callee does (`callee`: used at the transfer, for
the exit and for the return). -/
theorem withdraw_others_callback {holder v : Word}
    (callee : CalleeKeeps J fun s => readWord s (shares.cell holder) = v.val) {σ : Entry}
    (ne : holder ≠ σ.tx.msgSender) (h : readWord σ.storage (shares.cell holder) = v.val) :
    AfterC J σ sumCall[FixedRateVault]{ withdraw } fun t =>
      readWord t.storage (shares.cell holder) = v.val :=
  withdraw_runs (K := (readWord ·.storage (shares.cell holder) = v.val)) fun _ hb _ =>
    ⟨(callee _).2 ((hb.moved.others _ ne).trans h), fun _ _ _ hj => (callee _).1 hj⟩
end

/-- The managed assets are at most the contract's balance. -/
def covered {Γ : Ctx} (σ : State FixedRateVault Γ) : Prop :=
  readWord σ.storage assets ≤ σ.selfBalance.val
/-- After one `deposit` the balance covers the assets exactly when, on entry, it covered them
and the value: the value is credited before the body runs (`enter_covered`). -/
theorem deposit_covered {σ : State FixedRateVault [.old]} {o}
    (h : Prog.run σ sumCall[FixedRateVault]{ deposit } = .ok o) :
    covered o.st ↔ readWord σ.storage assets + σ.tx.msgValue.val ≤ σ.selfBalance.val := by
  obtain ⟨hb, e⟩ := deposit_ran h
  unfold covered; rw [hb.assets, e]
/-- One `withdraw` takes the amount from the balance, except when the caller is the contract. -/
theorem withdraw_balance {σ : Entry} {o}
    (h : Prog.run σ sumCall[FixedRateVault]{ withdraw } = .ok o) :
    o.st.selfBalance.val = if σ.tx.msgSender.val = σ.tx.selfAddress.val then σ.selfBalance.val
      else σ.selfBalance.val - (amount σ).val := by
  obtain ⟨-, hc, e⟩ := withdraw_ran h
  have hf := ((PaymentConditions.canPay_iff ..).1 hc).1
  have hu := word_bounds σ.selfBalance; have := PrimTy.uint_nonneg (amount σ)
  unfold Semantics.uintBound at hu
  rw [e]; unfold State.pay; dsimp only; split
  · rfl
  · show (uintOfNat (σ.selfBalance.val - (amount σ).val).toNat).1 = _
    rw [uintOfNat_val (by omega)]; omega
/-- One `withdraw` keeps the balance covering the assets. Beyond success, the only
premise is `covered` on entry. -/
theorem withdraw_covered {σ : Entry} {o}
    (h : Prog.run σ sumCall[FixedRateVault]{ withdraw } = .ok o) (hc : covered σ) : covered o.st := by
  have hb := (withdraw_ran h).1.assets; have hw := withdraw_balance h
  have := PrimTy.uint_nonneg (amount σ)
  unfold covered at *; split at hw <;> omega
/-- A transaction entered from a covered world gives the inequality of `deposit_covered`, for the
state before the specified call adds its snapshot local. -/
theorem enter_covered {w : Lifetime.World FixedRateVault} {tx : TTx} {σ : State FixedRateVault []}
    (h : w.enter tx = .ok σ) (hc : readWord w.storage assets ≤ w.balance.val) :
    readWord σ.storage assets + σ.tx.msgValue.val ≤ σ.selfBalance.val := by
  rw [Lifetime.World.enter_storage h, Storage.resetTransient_none _ rfl]
  obtain ⟨b, hb, e⟩ := tbind_ok_inv h; cases e
  have := checked (TRes.ofOpt_ok hb); show _ + tx.msgValue.val ≤ b.val
  change b.val = w.balance.val + tx.msgValue.val at this; omega

/-- `7` holds one share; `totalAssets` is `0` and `totalSupply` is `n`. -/
def short (n : Word) : Storage FixedRateVault :=
  (((Storage.init FixedRateVault).save (shares.cell ⟨7, rfl⟩) (.prim ⟨1, rfl⟩)).bind
    (·.save supply (.prim n))).getD (Storage.init FixedRateVault)
/-- `7` withdraws its one share, and the contract can pay it. -/
def leaving (s : Storage FixedRateVault) : Entry :=
  { storage := s, H := [], heap := Heap.empty, env := (s, (⟨1, rfl⟩, ())), selfBalance := ⟨1, rfl⟩,
    tx := { msgSender := ⟨7, rfl⟩, selfAddress := ⟨9, rfl⟩ } }
/-- The entries of `short 1` sum to one. -/
theorem short_sum : shares.sum (short ⟨1, rfl⟩) = 1 := by
  obtain ⟨s, h⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total
    (Storage.init FixedRateVault) (shares.cell ⟨7, rfl⟩) rfl (.prim ⟨1, rfl⟩))
  obtain ⟨t, g⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total
    s supply rfl (.prim ⟨1, rfl⟩))
  unfold short; rw [h, Option.bind_some, g, Option.getD_some,
    shares.frame (by exact (by decide : "totalSupply" ≠ "shares")) g,
    shares.sum_save _ _ _ _ h, MapSlot.initial, initial_read _ rfl]; rfl
/-- **The invariant is needed**, each half of it: with only one of them false, a holder with
enough shares, whose payment would be accepted, is refused: `totalAssets -= 1` is
undefined (the first write leaves `totalAssets` alone). -/
theorem withdraw_needs_solvent :
    (¬ equals shares supply (short ⟨0, rfl⟩) ∧
      readWord (short ⟨0, rfl⟩) assets = readWord (short ⟨0, rfl⟩) supply) ∧
    (equals shares supply (short ⟨1, rfl⟩) ∧
      readWord (short ⟨1, rfl⟩) assets ≠ readWord (short ⟨1, rfl⟩) supply) ∧
    ∀ n ∈ [(⟨0, rfl⟩ : Word), ⟨1, rfl⟩], let σ := leaving (short n)
      (amount σ).val ≤ readWord σ.storage (shares.cell σ.tx.msgSender) ∧
      σ.canPay σ.tx.msgSender (amount σ) = true ∧
      (compoundT .sub .uint (readWord σ.storage assets) (amount σ).val).isNone ∧
      Prog.run σ sumCall[FixedRateVault]{ withdraw } = .error .revert := by
  have reverts {α} {x : TRes α} (h : (match x with | .error .revert => true | _ => false) = true) :
      x = .error .revert := by split at h <;> first | rfl | cases h
  refine ⟨⟨fun h => ?_, by decide +kernel⟩, ⟨?_, by decide +kernel⟩, ?_⟩
  · have hl := shares.le_sum (short ⟨0, rfl⟩) ⟨7, rfl⟩; unfold equals at h; rw [h] at hl
    exact absurd hl (by decide +kernel)
  · unfold equals; rw [short_sum]; decide +kernel
  · intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;>
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, reverts (by decide +kernel)⟩

/-- info: 'Solidity.Examples.SumInvariants.Vault.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms initial
/-- info: 'Solidity.Examples.SumInvariants.Vault.deposit_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_keeps
/-- info: 'Solidity.Examples.SumInvariants.Vault.withdraw_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_keeps
/-- info: 'Solidity.Examples.SumInvariants.Vault.shares_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shares_le
/-- info: 'Solidity.Examples.SumInvariants.Vault.later_subtractions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms later_subtractions
/-- info: 'Solidity.Examples.SumInvariants.Vault.withdraw_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_succeeds
/-- info: 'Solidity.Examples.SumInvariants.Vault.deposit_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_others
/-- info: 'Solidity.Examples.SumInvariants.Vault.withdraw_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_others
/-- info: 'Solidity.Examples.SumInvariants.Vault.withdraw_keeps_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_keeps_callback
/-- info: 'Solidity.Examples.SumInvariants.Vault.withdraw_others_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_others_callback
/-- info: 'Solidity.Examples.SumInvariants.Vault.deposit_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_covered
/-- info: 'Solidity.Examples.SumInvariants.Vault.withdraw_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_balance
/-- info: 'Solidity.Examples.SumInvariants.Vault.withdraw_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_covered
/-- info: 'Solidity.Examples.SumInvariants.Vault.enter_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms enter_covered
/-- info: 'Solidity.Examples.SumInvariants.Vault.withdraw_needs_solvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_needs_solvent

end Solidity.Examples.SumInvariants.Vault
