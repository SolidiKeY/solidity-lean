import Solidity.Examples.SumInvariants.Burnable
import Solidity.Examples.Benchmark.Defi.FixedRateVault
import Solidity.Semantics.ContractWorld

/-!
# FixedRateVault: `sum(shares) == totalSupply == totalAssets`, covered by the vault's Ether

Facts about `deposit` and `withdraw` of `Benchmark/Defi/FixedRateVault.lean`, unchanged. The
preservation theorems speak of runs that succeed; `withdraw_succeeds` says when a withdrawal does.

* **Storage.** `inv`: `sum(shares) == totalSupply` and `totalAssets == totalSupply`.
* **Solvency.** `Solvent`: `totalAssets` is at most `address(this).balance`. It is an inequality,
  not an equation, because Ether can arrive without a deposit (a forced transfer, for example), and
  then no counter moves.
* **When `msg.value` is credited.** On entry, before the body: `ContractWorld.World.enter` builds
  the frame with the balance already raised (`enter_credit`), and the body never credits it
  (`deposit_run`). `deposit_solvent` has the credit as a hypothesis on the entered state;
  `deposit_enter` gets it from `World.enter`.
* **A caller equal to the vault.** `World.enter` moves no Ether on a self-call, but `msg.value` is
  still what the caller passed, so `deposit` would count assets that did not arrive
  (`self_deposit_insolvent`). Hence the premise `Credited` of `deposit_enter`: the caller is not the
  vault, or the value is zero. No function of this contract makes such a call. `withdraw_enter` has
  no such premise: in the model a payment to the vault itself (`State.pay`) leaves the balance.
* **Callbacks.** `Prog.run` lets no callee run during `transfer`. In the reading `ExecP J`
  (`Semantics/Callback.lean`) the recipient may change storage and balance; what it keeps is the
  hypothesis `callee : CalleeKeepsVault J` of `withdraw_callback`. It is assumed, not derived from
  the vault's entry points, and `callback_needs_premise` shows a callee without it.
-/
namespace Solidity.MappingSum
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ}

/-- Enter an internal call in a callback run; the caller goes on with the callee's storage and
balance. `AfterC.inline` forgets the balance. -/
theorem AfterC.enter {J : StateInv C} {Q : State C Δ → Prop} {ps rs Γf : Ctx} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Ξ} {body : Prog C (rs ++ ps) Γf} {P : Prog C Ξ Δ}
    (h : ∀ a, args.evalT σ = .ok a → AfterC J (ret.enterT (σ.withEnv a)).st body fun u =>
      ∀ v : State C Ξ, v.storage = u.storage → v.selfBalance = u.selfBalance → AfterC J v P Q) :
    AfterC J σ (.cons (.call f args ret body) P) Q := by
  apply cons; intro o he
  rcases he.call_cases with ⟨_, _, rfl⟩ | ⟨a, o', ha, hb, rfl⟩
  · trivial
  have := h a ha _ hb
  cases o' with
  | ok o => exact this _ rfl rfl
  | halt => trivial
  | violated => exact this

/-- A `transfer` whose recipient may call back: `J` is owed once the payment is booked, and is all
that the rule passes on when control returns. -/
theorem AfterC.pay {J : StateInv C} {Q : State C Δ → Prop} {r a : Simple C Γ .uint}
    {P : Prog C Γ Δ} (hp : J.pay = true)
    (exit : (a.evalT σ).val ≤ σ.selfBalance.val → J.at (σ.pay (r.evalT σ) (a.evalT σ).val))
    (resume : ∀ τ : State C Γ, J.at τ → AfterC J τ P Q) :
    AfterC J σ (.cons (.transfer (.simple r) (.simple a)) P) Q := by
  apply cons; intro o he
  cases he with
  | det h => simp only [Stmt.forksIn, hp, Bool.true_eq_false] at h
  | transferHalt => trivial
  | transferViolated _ h hn =>
    rw [PaymentWitness.transfer_run] at h; split at h
    · rename_i hc; cases h; exact hn (exit (of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1))
    · cases h
  | transferResume _ _ _ hj => exact resume _ hj

/-- The step succeeds, and `Q` holds of the state it leaves: `After` with success owed. -/
def Succeeds (σ : State C Γ) (step : TStep C Γ Δ) (Q : State C Δ → Prop) : Prop :=
  ∃ o, step σ = .ok o ∧ Q o.st

namespace Succeeds
theorem seq {P : TStep C Γ Δ} {next : TStep C Δ Ξ} {R : State C Ξ → Prop}
    (h : Succeeds σ P (fun t => Succeeds t next R)) : Succeeds σ (TRun.seq P next) R := by
  obtain ⟨o, ho, o', ho', hr⟩ := h
  exact ⟨⟨o'.st, o.ext.trans o'.ext⟩, by unfold TRun.seq; rw [ho]; dsimp only; rw [ho']; rfl, hr⟩
theorem nil {R : State C Γ → Prop} (h : R σ) : Succeeds σ TRun.nil R := ⟨_, rfl, h⟩
/-- A checked subtraction that does not go below zero, at a place that can be read and written. -/
theorem sub {p : SRef C (.prim .uint)} {a : Word} {R : State C Γ → Prop} {step : TStep C Γ Γ}
    (hs : step σ = opStoreT σ .sub p a)
    (hf : (σ.storage.find p).isSome = true) (hw : ∀ v, (σ.storage.save p (.prim v)).isSome = true)
    (ha : a.val ≤ readWord σ.storage p)
    (h : ∀ (v : Word) t, σ.storage.save p (.prim v) = some t → R (σ.withStorage t)) :
    Succeeds σ step R := by
  obtain ⟨⟨x⟩, ho⟩ := Option.isSome_iff_exists.mp hf
  have hx : readWord σ.storage p = x.val := by unfold readWord; rw [ho]
  rw [hx] at ha; have hb := word_bounds x; have := PrimTy.uint_nonneg a
  let v : Word := ⟨x.val - a.val, by
    unfold Semantics.uintBound at hb; exact decide_eq_true ⟨by omega, by omega⟩⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hw v)
  have hc : compoundT .sub .uint x.val a.val = some v := dif_pos v.property
  refine ⟨⟨σ.withStorage t, List.prefix_refl _⟩, ?_, h v t ht⟩
  rw [hs]; unfold opStoreT; simp only [ho, SVal.view, PrimTy.key, TRes.ofOpt, bind, Except.bind]
  rw [hc]; dsimp only; rw [ht]; rfl
/-- An internal call succeeds if its arguments evaluate and its body succeeds. The state it leaves
is not described: `h'` owes `Q` of every state. -/
theorem call {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} {e : TEnv C σ.H ps}
    {Q : State C Δ → Prop} (he : args.evalT σ = .ok e)
    (h : Succeeds (ret.enterT (σ.withEnv e)).st body fun _ => True) (h' : ∀ t, Q t) :
    Succeeds σ (TRun.call args ret ext body) Q := by
  obtain ⟨o, ho, _⟩ := h
  exact ⟨_, by unfold TRun.call; rw [he]; dsimp only [bind, Except.bind]; rw [ho]; rfl, h' _⟩
/-- A payment that is funded and accepted. -/
theorem pay {r a : Simple C Γ .uint} {R : State C Γ → Prop}
    (hc : σ.canPay (r.evalT σ) (a.evalT σ) = true)
    (h : R (σ.pay (r.evalT σ) (a.evalT σ).val)) :
    Succeeds σ (TRun.transfer (.simple r) (.simple a)) R :=
  ⟨_, (PaymentWitness.transfer_run _ _ _).trans (if_pos hc), h⟩
end Succeeds
end Solidity.MappingSum

namespace Solidity.Examples.SumInvariants.FixedRateVault
open Operations Accounting MappingSum Solidity.Examples.Benchmark.Defi.FixedRateVault
open Burnable (root_frame equals_init)
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index

/-- `shares`. -/
abbrev shares : MapSlot FixedRateVault := ⟨"shares", rfl⟩
/-- `totalAssets`. -/
abbrev assets : SRef FixedRateVault (.prim .uint) := .ofRoot "totalAssets" rfl
/-- `totalSupply`. -/
abbrev supply : SRef FixedRateVault (.prim .uint) := .ofRoot "totalSupply" rfl
/-- The parameter of `withdraw`; the compiled call reads it from the caller's locals. -/
abbrev amount {Γ : Ctx} (σ : State FixedRateVault (.old :: .val .uint :: Γ)) : Word :=
  TEnv.get (.there .here) σ.env

/-- The storage invariant: `sum(shares) == totalSupply` and `totalAssets == totalSupply`. -/
def inv (s : Storage FixedRateVault) : Prop :=
  equals shares supply s ∧ readWord s assets = readWord s supply
/-- The assets on the books are at most the vault's own balance. -/
def Solvent {Γ : Ctx} (σ : State FixedRateVault Γ) : Prop :=
  readWord σ.storage assets ≤ σ.selfBalance.val

/-! ## What a successful call does -/

private theorem ne₁ : (assets).root ≠ shares.name := (by decide : "totalAssets" ≠ "shares")
private theorem ne₂ : (supply).root ≠ shares.name := (by decide : "totalSupply" ≠ "shares")
private theorem ne₃ : (assets).root ≠ (supply).root := (by decide : "totalAssets" ≠ "totalSupply")

/-- The caller's shares, their sum and both counters moved by the same `d`. -/
structure Shifted (s t : Storage FixedRateVault) (k : Word) (d : Int) : Prop where
  share : readWord t (shares.cell k) = readWord s (shares.cell k) + d
  sum : shares.sum t = shares.sum s + d
  assets : readWord t assets = readWord s assets + d
  supply : readWord t supply = readWord s supply + d

/-- The three writes that both functions make, in their order. -/
theorem Shifted.of_writes {s t u w : Storage FixedRateVault} {k x y z : Word} {d : Int}
    (hx : x.val = readWord s (shares.cell k) + d) (h₁ : s.save (shares.cell k) (.prim x) = some t)
    (hy : y.val = readWord t FixedRateVault.assets + d)
    (h₂ : t.save FixedRateVault.assets (.prim y) = some u)
    (hz : z.val = readWord u FixedRateVault.supply + d)
    (h₃ : u.save FixedRateVault.supply (.prim z) = some w) : Shifted s w k d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [root_frame (p := shares.cell k) ne₂ h₃, root_frame (p := shares.cell k) ne₁ h₂,
      read_save h₁, hx]
  · rw [MapSlot.frame _ ne₂ h₃, MapSlot.frame _ ne₁ h₂, MapSlot.sum_save _ _ _ _ _ h₁, hx]; omega
  · rw [root_frame (p := FixedRateVault.assets) ne₃.symm h₃, read_save h₂, hy,
      root_frame (p := FixedRateVault.assets) ne₁.symm h₁]
  · rw [read_save h₃, hz, root_frame (p := FixedRateVault.supply) ne₃ h₂,
      root_frame (p := FixedRateVault.supply) ne₂.symm h₁]

/-- Such a move keeps the invariant. -/
theorem Shifted.keeps {s t : Storage FixedRateVault} {k : Word} {d : Int} (h : Shifted s t k d)
    (hi : inv s) : inv t := by
  obtain ⟨h₁, h₂⟩ := hi; unfold equals at h₁
  exact ⟨by unfold equals; rw [h.sum, h.supply, h₁], by rw [h.assets, h.supply, h₂]⟩

/-- Every successful `deposit` adds `msg.value` to the caller's shares and to both counters. It
does not change the balance: the entry has already credited `msg.value`. -/
theorem deposit_run {σ : State FixedRateVault [.old]} {o}
    (hr : Prog.run σ sumCall[FixedRateVault]{ deposit } = .ok o) :
    Shifted σ.storage o.st.storage σ.tx.msgSender σ.tx.msgValue.val ∧
      o.st.selfBalance = σ.selfBalance := by
  refine Burnable.steps (Q := fun u => Shifted σ.storage u.storage _ _ ∧ u.selfBalance = _) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine Burnable.enter fun e he τ hτ => ?_; cases he
  apply seq; apply mapOp; intro x t cx h₁
  apply seq; apply rootOp; intro y u cy h₂
  apply seq; apply rootOp; intro z w cz h₃
  apply MappingSum.done; intro g; apply MappingSum.done; subst hτ
  exact ⟨.of_writes (checked cx) h₁ (checked cy) h₂ (checked cz) h₃, rfl⟩

/-- A withdrawal of `a` from `σ`, just paid: storage `t` and balance `b`. A payment to the vault
itself leaves the balance as it was. -/
structure Paid {Γ : Ctx} (σ : State FixedRateVault Γ) (a : Word) (t : Storage FixedRateVault)
    (b : Word) : Prop where
  moved : Shifted σ.storage t σ.tx.msgSender (-a.val)
  funded : a.val ≤ σ.selfBalance.val
  balance : b.val = if σ.tx.msgSender.val = σ.tx.selfAddress.val then σ.selfBalance.val
    else σ.selfBalance.val - a.val

/-- `withdraw` when the recipient may call back. The payment is the last statement, so `J` is owed
of the paid state (`exit`), and is all that is known of the state the call ends in. -/
theorem withdraw_exits {J : StateInv FixedRateVault} (hp : J.pay = true)
    {σ : State FixedRateVault [.old, .val .uint]}
    (exit : ∀ g : State FixedRateVault [], Paid σ (amount σ) g.storage g.selfBalance → J.holds g) :
    AfterC J σ sumCall[FixedRateVault]{ withdraw } fun u =>
      ∃ g : State FixedRateVault [], J.holds g ∧ u.storage = g.storage ∧
        u.selfBalance = g.selfBalance := by
  refine AfterC.enter fun e he => ?_; cases he
  refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply mapOp; intro x t cx h₁
  refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply rootOp; intro y u cy h₂
  refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply rootOp; intro z w cz h₃
  refine AfterC.pay hp (fun hf => exit _ ⟨?_, hf, ?_⟩) fun τ hτ => ?_
  · exact .of_writes ((checked cx).trans Int.sub_eq_add_neg) h₁
      ((checked cy).trans Int.sub_eq_add_neg) h₂ ((checked cz).trans Int.sub_eq_add_neg) h₃
  · have hb := word_bounds σ.selfBalance; have ha := PrimTy.uint_nonneg (amount σ)
    unfold Semantics.uintBound at hb
    change (if σ.tx.msgSender.val = σ.tx.selfAddress.val then σ.selfBalance
      else uintOfNat (σ.selfBalance.val - (amount σ).val).toNat).val = _
    have hf : (amount σ).val ≤ σ.selfBalance.val := hf
    split; · rfl
    rw [uintOfNat_val (by omega)]; omega
  · exact AfterC.nil fun v hs hb => AfterC.nil ⟨_, hτ, hs, hb⟩

/-- Every successful `withdraw(amount)` takes `amount` from the caller's shares and from both
counters, and pays it out of the balance. -/
theorem withdraw_run {σ : State FixedRateVault [.old, .val .uint]} {o}
    (hr : Prog.run σ sumCall[FixedRateVault]{ withdraw } = .ok o) :
    Paid σ (amount σ) o.st.storage o.st.selfBalance := by
  obtain ⟨g, hg, hs, hb⟩ := (withdraw_exits
    (J := ⟨fun g => Paid σ (amount σ) g.storage g.selfBalance, true⟩) rfl fun _ h => h).run o hr
  rw [hs, hb]; exact hg

/-! ## The storage invariant -/
/-- The initial storage. -/
theorem initial : inv (Storage.init FixedRateVault) :=
  have h := equals_init shares (n := "totalAssets") rfl
  have h' := equals_init shares (n := "totalSupply") rfl
  ⟨h', h.symm.trans h'⟩
/-- `deposit`. -/
theorem deposit_keeps : Keeps inv sumCall[FixedRateVault]{ deposit } :=
  fun _ _ hi hr => (deposit_run hr).1.keeps hi
/-- `withdraw`. -/
theorem withdraw_keeps : Keeps inv sumCall[FixedRateVault]{ withdraw } :=
  fun _ _ hi hr => (withdraw_run hr).moved.keeps hi

/-! ## Solvency -/
/-- The new vault has no assets on the books, so it is solvent whatever its balance. -/
theorem initial_assets : readWord (Storage.init FixedRateVault) assets = 0 := by decide +kernel

/-- `deposit` with the entry's credit explicit: if the assets on the books were covered by a
balance `before`, and the entry raised it by `msg.value`, the vault is solvent afterwards. -/
theorem deposit_solvent {σ : State FixedRateVault [.old]} {o} {before : Word}
    (covered : readWord σ.storage assets ≤ before.val)
    (credit : σ.selfBalance.val = before.val + σ.tx.msgValue.val)
    (hr : Prog.run σ sumCall[FixedRateVault]{ deposit } = .ok o) : Solvent o.st := by
  have h := deposit_run hr
  unfold Solvent; rw [h.1.assets, h.2, credit]; omega

/-- A paid withdrawal is solvent if the state before it was, whoever is the caller. -/
theorem Paid.solvent {Γ Δ : Ctx} {σ : State FixedRateVault Γ} {τ : State FixedRateVault Δ}
    {a : Word} (h : Paid σ a τ.storage τ.selfBalance) (hs : Solvent σ) : Solvent τ := by
  have := PrimTy.uint_nonneg a
  unfold Solvent at *; rw [h.moved.assets, h.balance]; split <;> omega

/-- Every successful `withdraw` keeps the vault solvent, also when the caller is the vault. -/
theorem withdraw_solvent {σ : State FixedRateVault [.old, .val .uint]} {o} (hs : Solvent σ)
    (hr : Prog.run σ sumCall[FixedRateVault]{ withdraw } = .ok o) : Solvent o.st :=
  (withdraw_run hr).solvent hs

section Entry
open ContractWorld
variable {K : Type} {contracts : K → Contract}

/-- The premise under which an entry raises the balance by `msg.value`: the caller is not the
contract itself, or it sends nothing. -/
def Credited (ctx : Context) (self : Address) : Prop := ctx.sender ≠ self ∨ ctx.value.val = 0

/-- The credit on entry: `msg.value`, or nothing on a self-call. -/
theorem enter_credit {w : ContractWorld.World contracts} {k : K} {self : Address} {ctx : Context}
    {st : Storage (contracts k)} {payable : Bool} {σ : State (contracts k) []}
    (h : w.enter self ctx st payable = .ok σ) :
    σ.storage = st ∧ σ.tx = ctx.tx w self ∧
      σ.selfBalance.val = (w.funds self).val + if ctx.sender = self then 0 else ctx.value.val := by
  unfold ContractWorld.World.enter at h
  split at h; · cases h
  split at h; · cases h
  obtain ⟨b, hb, h⟩ := tbind_ok_inv h; cases h
  exact ⟨rfl, rfl, checked (TRes.ofOpt_ok hb)⟩

variable {w : ContractWorld.World fun _ : Unit => FixedRateVault} {self : Address} {ctx : Context}
  {st : Storage FixedRateVault} {σ : State FixedRateVault []}

/-- A `deposit` entered from a world in which the vault's funds cover its assets. `Credited` is
used for the credit alone, and it is needed: `self_deposit_insolvent`. -/
theorem deposit_enter (credited : Credited ctx self)
    (covered : readWord st assets ≤ (w.funds self).val)
    (he : w.enter (k := ()) self ctx st true = .ok σ) (env : TEnv FixedRateVault σ.H [.old]) {o}
    (hr : Prog.run (σ.withEnv env) sumCall[FixedRateVault]{ deposit } = .ok o) :
    Solvent o.st := by
  obtain ⟨hs, ht, hb⟩ := enter_credit he
  refine deposit_solvent (before := w.funds self) ?_ ?_ hr
  · change readWord σ.storage assets ≤ _; rw [hs]; exact covered
  · change σ.selfBalance.val = _ + σ.tx.msgValue.val
    rw [hb, ht]; change _ = _ + ctx.value.val
    rcases credited with h | h
    · rw [if_neg h]
    · rw [h]; split <;> rfl
/-- A `withdraw` entered from such a world, for any caller. -/
theorem withdraw_enter {payable : Bool} (covered : readWord st assets ≤ (w.funds self).val)
    (he : w.enter (k := ()) self ctx st payable = .ok σ)
    (env : TEnv FixedRateVault σ.H [.old, .val .uint]) {o}
    (hr : Prog.run (σ.withEnv env) sumCall[FixedRateVault]{ withdraw } = .ok o) :
    Solvent o.st := by
  obtain ⟨hs, _, hb⟩ := enter_credit he; have := PrimTy.uint_nonneg ctx.value
  refine withdraw_solvent ?_ hr; change readWord σ.storage assets ≤ σ.selfBalance.val
  rw [hs, hb]; split <;> omega
end Entry

/-! ## A holder can always be paid -/

/-- No holder has more shares than the vault has assets on the books. -/
theorem holder_le {s : Storage FixedRateVault} (hi : inv s) (k : Word) :
    readWord s (shares.cell k) ≤ readWord s assets := by
  rw [hi.2, ← hi.1]; exact shares.le_sum s k

/-- An amount within a holder's shares is within both counters and within the balance. -/
theorem covered {Γ : Ctx} {σ : State FixedRateVault Γ} {k a : Word} (hi : inv σ.storage)
    (hs : Solvent σ) (ha : a.val ≤ readWord σ.storage (shares.cell k)) :
    a.val ≤ readWord σ.storage assets ∧ a.val ≤ readWord σ.storage supply ∧
      a.val ≤ σ.selfBalance.val := by
  have := holder_le hi k; have := hi.2; unfold Solvent at hs; omega

/-- The recipient takes the payment: the part of `State.canPay` that is not about funds. -/
def Accepts {Γ : Ctx} (σ : State FixedRateVault Γ) (to a : Word) : Prop :=
  (match Semantics.lookupBy (sendKey to a) σ.tx.ext with
    | none | some (.ok _) => true
    | some _ => false) = true

/-- Under the invariant and solvency, a withdrawal within the caller's shares succeeds if the
recipient takes the payment: neither counter subtraction fails, and the balance covers it. -/
theorem withdraw_succeeds {σ : State FixedRateVault [.old, .val .uint]} (hi : inv σ.storage)
    (hs : Solvent σ) (ha : (amount σ).val ≤ readWord σ.storage (shares.cell σ.tx.msgSender))
    (accepts : Accepts σ σ.tx.msgSender (amount σ)) :
    ∃ o, Prog.run σ sumCall[FixedRateVault]{ withdraw } = .ok o := by
  obtain ⟨h₁, h₂, h₃⟩ := covered hi hs ha
  suffices h : Succeeds σ (Prog.runC sumCall[FixedRateVault]{ withdraw }) fun _ => True by
    obtain ⟨o, ho, _⟩ := h; exact ⟨o, by unfold Prog.run; rw [Prog.runR_eq]; exact ho⟩
  have cell (s : Storage FixedRateVault) (k v : Word) :
      (s.save (shares.cell k) (.prim v)).isSome = true := by
    change (((s.get shares.typed).save (.key k .nil) (.prim v)).bind _).isSome = true
    rw [SVal.save_eq_saveM]; cases s.get shares.typed; simp only [SVal.saveM]; split <;> rfl
  simp only [Prog.runC, Stmt.runC]
  refine .seq (Succeeds.call (σ := σ) (ps := [.val .uint]) (e := (amount σ, ())) rfl ?_
    fun _ => .nil trivial)
  change Succeeds (σ.withEnv (Δ := [.val .uint]) (amount σ, ())) _ _
  refine .seq (.sub (p := shares.cell σ.tx.msgSender) (a := amount σ) rfl (shares.total _ _)
    (cell _ _) ha fun _ t hx => ?_)
  refine .seq (.sub (p := assets) (a := amount σ) rfl rfl (fun _ => rfl) ?_ fun _ u hy => ?_)
  · change _ ≤ readWord t assets; rw [root_frame (p := assets) ne₁.symm hx]; exact h₁
  refine .seq (.sub (p := supply) (a := amount σ) rfl rfl (fun _ => rfl) ?_ fun _ _ _ => ?_)
  · change _ ≤ readWord u supply
    rw [root_frame (p := supply) ne₃ hy]; change _ ≤ readWord t supply
    rw [root_frame (p := supply) ne₂.symm hx]; exact h₂
  exact .seq (.pay (Bool.and_eq_true_iff.mpr ⟨decide_eq_true h₃, accepts⟩) (.nil trivial))

/-! ## Callbacks during the payment -/

/-- **The premise on the callback**: `J` is exactly the storage invariant and solvency. `→` is what
the recipient guarantees of storage and balance when it returns control; `←` makes the two owed
where control leaves. -/
def CalleeKeepsVault (J : StateInv FixedRateVault) : Prop :=
  ∀ g, J.holds g ↔ inv g.storage ∧ Solvent g

/-- Every callback run of `withdraw` that commits keeps the invariant and solvency, and none leaves
with them broken. The recipient may change storage and balance.
`callee` is used at the `transfer` only: `←` for the state in which control leaves, with the shares
burned and the payment booked, and `→` for the state in which it returns, where the call ends. -/
theorem withdraw_callback {J : StateInv FixedRateVault} (hp : J.pay = true)
    (callee : CalleeKeepsVault J) {σ : State FixedRateVault [.old, .val .uint]}
    (hi : inv σ.storage) (hs : Solvent σ) :
    AfterC J σ sumCall[FixedRateVault]{ withdraw } fun u => inv u.storage ∧ Solvent u := by
  intro o he
  have := withdraw_exits hp (fun g h => (callee g).2 ⟨h.moved.keeps hi, h.solvent hs⟩) o he
  cases o with
  | ok o =>
    obtain ⟨g, hg, h₁, h₂⟩ := this; have := (callee g).1 hg
    show inv o.st.storage ∧ readWord o.st.storage assets ≤ o.st.selfBalance.val
    rw [h₁, h₂]; exact this
  | halt => trivial
  | violated => exact this

/-- `deposit` hands control to nobody, so `Prog.run` is its only callback run (`ExecP.eq_run`). -/
example : Prog.callsBack true sumCall[FixedRateVault]{ deposit } = false := rfl

/-! ## Controls -/
private def one : Word := ⟨1, by decide⟩
private def two : Word := ⟨2, by decide⟩
private def zero : Word := ⟨0, by decide⟩
/-- `shares[1] == 1` with both counters zero. -/
private def uncounted : Storage FixedRateVault :=
  ((Storage.init FixedRateVault).save (shares.cell one) (.prim one)).getD (Storage.init _)
/-- `totalAssets == 1` and nothing else. -/
private def overstated : Storage FixedRateVault :=
  ((Storage.init FixedRateVault).save assets (.prim one)).getD (Storage.init _)

/-- Account 1 calls `withdraw(1)` on a vault at address 0 with a balance of 1. -/
private def holder : State FixedRateVault [.old, .val .uint] :=
  { State.init FixedRateVault with
    storage := uncounted, selfBalance := one, env := (uncounted, one, ())
    tx := { msgSender := one } }

/-- Without the invariant a holder can be locked out: the state is typed and solvent, the holder has
the shares, the balance covers the payment and the recipient takes it, but `withdraw(1)` fails,
because `totalAssets` is zero. By `withdraw_succeeds` it would not fail under the invariant. -/
theorem withdraw_needs_inv : ∃ σ : State FixedRateVault [.old, .val .uint],
    ¬ inv σ.storage ∧ Solvent σ ∧ (amount σ).val = 1 ∧
      readWord σ.storage (shares.cell σ.tx.msgSender) = 1 ∧ readWord σ.storage assets = 0 ∧
      σ.selfBalance.val = 1 ∧ Accepts σ σ.tx.msgSender (amount σ) ∧
      ∀ o, Prog.run σ sumCall[FixedRateVault]{ withdraw } ≠ .ok o := by
  have hc : readWord holder.storage (shares.cell one) = 1 := by decide +kernel
  have ha : readWord holder.storage assets = 0 := by decide +kernel
  refine ⟨holder, fun hi => ?_, ?_, rfl, hc, ha, rfl, rfl, fun o hr => ?_⟩
  · have := holder_le hi one; omega
  · unfold Solvent; rw [ha]; decide
  · have h := (withdraw_run hr).moved.assets; have := (bounds o.st.storage assets).1
    rw [ha] at h; change _ = 0 + -1 at h; omega

private def vault : ContractWorld.Address := ⟨two, by decide +kernel⟩
/-- Account 1 deposits 1 into the new vault; the entry has credited it. -/
private def first : State FixedRateVault [.old] :=
  { State.init FixedRateVault with
    selfBalance := one, env := (Storage.init _, ()), tx := { msgSender := one, msgValue := one } }
/-- The storage that deposit leaves. -/
private def deposited : Storage FixedRateVault :=
  match Prog.run first sumCall[FixedRateVault]{ deposit } with
  | .ok o => o.st.storage
  | .error _ => Storage.init _
/-- The vault, holding 1, calls its own `deposit` with value 1: the entry leaves the balance. -/
private def again : State FixedRateVault [.old] :=
  { State.init FixedRateVault with
    storage := deposited, selfBalance := one, env := (deposited, ())
    tx := { msgSender := two, selfAddress := two, msgValue := one } }

/-- `Credited` is needed in `deposit_enter`. After an ordinary deposit of 1 the vault holds 1 and is
solvent; a self-call of `deposit` with value 1 succeeds, moves no Ether, and puts 2 on the books. -/
theorem self_deposit_insolvent : ∃ (w : ContractWorld.World fun _ : Unit => FixedRateVault)
    (self : ContractWorld.Address) (ctx : ContractWorld.Context) (st : Storage FixedRateVault)
    (σ : State FixedRateVault []) (env : TEnv FixedRateVault σ.H [.old]) (o : _),
    ctx.sender = self ∧ inv st ∧ readWord st assets ≤ (w.funds self).val ∧
      w.enter (k := ()) self ctx st true = .ok σ ∧
      Prog.run (σ.withEnv env) sumCall[FixedRateVault]{ deposit } = .ok o ∧ ¬ Solvent o.st := by
  have ok₁ : (Prog.run first sumCall[FixedRateVault]{ deposit }).isOk = true := by decide +kernel
  have ok₂ : (Prog.run again sumCall[FixedRateVault]{ deposit }).isOk = true := by decide +kernel
  have hd : inv deposited ∧ readWord deposited assets = 1 := by
    unfold deposited
    cases h : Prog.run first sumCall[FixedRateVault]{ deposit } with
    | error => rw [h] at ok₁; cases ok₁
    | ok a => exact ⟨deposit_keeps _ _ initial h, by
      rw [(deposit_run h).1.assets]; exact congrArg (· + 1) initial_assets⟩
  cases h : Prog.run again sumCall[FixedRateVault]{ deposit } with
  | error => rw [h] at ok₂; cases ok₂
  | ok o =>
    refine ⟨.empty _ fun _ => one, vault, { sender := vault, mode := .ordinary one }, deposited,
      again.withEnv (), again.env, o, rfl, hd.1, ?_, rfl, h, ?_⟩
    · rw [hd.2]; decide
    · have hr := deposit_run h
      have ha : readWord again.storage assets = 1 := hd.2
      unfold Solvent; rw [hr.1.assets, hr.2, ha]; decide

/-- `callee` is needed in `withdraw_callback`: account 1 withdraws 0 from the new vault, and a
recipient free to change storage leaves one asset on the books and no supply. -/
theorem callback_needs_premise : ∃ (J : StateInv FixedRateVault)
    (σ : State FixedRateVault [.old, .val .uint]), J.pay = true ∧ inv σ.storage ∧ Solvent σ ∧
      Reaches J σ sumCall[FixedRateVault]{ withdraw } fun u => ¬ inv u.storage := by
  refine ⟨⟨fun _ => True, true⟩, { State.init FixedRateVault with
    env := (Storage.init _, zero, ()), tx := { msgSender := one } }, rfl, initial,
    Int.le_of_eq initial_assets, .inline rfl ?_⟩
  iterate 3
    refine .after (R := fun _ => True) rfl (fun _ _ => trivial) (by decide +kernel) fun _ => ?_
  refine .cons (.transferResume (st := overstated) (nt := []) (sb := zero) rfl
    ((PaymentWitness.transfer_run _ _ _).trans (if_pos (by decide +kernel))) trivial trivial)
    (.nil fun v hv => .nil fun hi => ?_)
  rw [hv] at hi; have h : readWord overstated assets = readWord overstated supply := hi.2
  exact absurd h (by decide +kernel)

/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms initial
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.deposit_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_keeps
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.withdraw_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_keeps
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.withdraw_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_enter
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.deposit_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_enter
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.withdraw_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_succeeds
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.withdraw_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_callback
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.withdraw_needs_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_needs_inv
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.self_deposit_insolvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms self_deposit_insolvent
/-- info: 'Solidity.Examples.SumInvariants.FixedRateVault.callback_needs_premise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callback_needs_premise
end Solidity.Examples.SumInvariants.FixedRateVault
