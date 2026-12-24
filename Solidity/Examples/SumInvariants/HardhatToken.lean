import Solidity.Calculus.DecideEval.Storages
import Solidity.Examples.Benchmark.Tokens.HardhatToken
import Solidity.Examples.SumInvariants.Burnable
import Solidity.Examples.SumInvariants.Capped

/-!
# Hardhat Token: `sum(balances) == totalSupply` from deployment on

The contract is `Benchmark/Tokens/HardhatToken.lean`, unchanged. `constructor_run` establishes the
invariant `inv` in the initial storage, and `transfer_keeps` and `balanceOf_keeps` keep it.
`transfer_run` gives the storage effect of every successful transfer from any typed store, and
`transfer_pair` the two-account corollary; neither assumes `inv`. `transfer_succeeds` says that
under `inv` the funds guard is the only way for a transfer to fail; `credit_reverts` is a store
without `inv` on which a funded transfer fails at the credit.

`MappingSum.conserved` and the steps of `Accounting.lean` are fixed to the names `balanceOf` and
`totalSupply`. The section `General` states the transfer steps for any mapping and any supply
reference at another root: `moves_of_writes` for its effect, `credit_fits` for the checked credit.
-/
namespace Solidity.Examples.SumInvariants.HardhatToken
open Operations Accounting Burnable MappingSum Solidity.Examples.Benchmark.Tokens.HardhatToken
open TokenSpec (Effect)
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index

section General
variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {m : MapSlot C} {p : SRef C (.prim .uint)}
  {s t u : Storage C} {a v w x y : Word}

/-- A checked debit of `m[x]` followed by a checked credit of `m[y]` moves `a` from `x` to `y`,
also when `x = y`. The sum of `m` and the word at `p` need not be related. -/
theorem moves_of_writes (ne : m.name ≠ p.root)
    (hc : compoundT .sub .uint (readWord s (m.cell x)) a.val = some v)
    (hs : s.save (m.cell x) (.prim v) = some t)
    (hd : compoundT .add .uint (readWord t (m.cell y)) a.val = some w)
    (hu : t.save (m.cell y) (.prim w) = some u) : Effect.Holds m p s u (.moves a x y) := by
  have hv : v.val = readWord s (m.cell x) - a.val := checked hc
  have hw : w.val = readWord t (m.cell y) + a.val := checked hd
  have h₁ := (Moved.entry (p := p) (d := -a.val) rfl (Ne.symm ne) (by omega) hs).others
  have h₂ := (Moved.entry (p := p) (d := a.val) rfl (Ne.symm ne) hw hu).others
  have hx := read_save hs
  have hy := read_save hu
  refine ⟨?_, fun hn => ⟨?_, ?_⟩, fun e => ?_, fun k hk => (h₂ k hk.2).trans (h₁ k hk.1), ?_⟩
  · change a.val ≤ readWord s (m.cell x); have := PrimTy.uint_nonneg v; omega
  · rw [TokenSpec.bal, h₂ x hn, hx, hv]
  · rw [TokenSpec.bal, hy, hw, h₁ y (Ne.symm hn)]
  · subst e; rw [hx] at hw; change readWord u (m.cell x) = readWord s (m.cell x); omega
  · rw [root_frame ne hu, root_frame ne hs]

/-- Two distinct entries together are at most the sum. -/
theorem pair_le_sum (m : MapSlot C) (s : Storage C) (ne : x ≠ y) :
    readWord s (m.cell x) + readWord s (m.cell y) ≤ m.sum s := by
  let z : Word := ⟨0, by decide⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
    ((Decide.Storage.save_isSome s (m.cell y) (.prim z)).trans (m.total s y))
  have hx : readWord t (m.cell x) = readWord s (m.cell x) := by
    apply read_frame _ ht; unfold SRef.labels
    change Theory.diverges [.root m.name, .key ⟨.uint, y⟩] [.root m.name, .key ⟨.uint, x⟩] = true
    simp [Theory.diverges, Ne.symm ne]
  have h₁ := m.le_sum t x
  have h₂ : m.sum t = m.sum s - readWord s (m.cell y) + 0 := m.sum_save s t y z ht
  omega

/-- A checked word operation succeeds when its result is in range. -/
theorem compound_fits {op : BinOp} {i j n : Int} (h : op.arithInt i j = some n) (h₀ : 0 ≤ n)
    (h₁ : n < Semantics.uintBound) : ∃ v : Word, compoundT op .uint i j = some v := by
  have hr : PrimTy.uint.inRange n = true := decide_eq_true ⟨h₀, h₁⟩
  exact ⟨⟨n, hr⟩, by rw [compoundT, h]; exact dif_pos hr⟩

/-- Under the sum invariant the checked credit after the debit does not overflow, whether or not
the two entries are the same. -/
theorem credit_fits (hi : equals m p s)
    (hc : compoundT .sub .uint (readWord s (m.cell x)) a.val = some v)
    (hs : s.save (m.cell x) (.prim v) = some t) (y : Word) :
    ∃ w : Word, compoundT .add .uint (readWord t (m.cell y)) a.val = some w := by
  have hv : v.val = readWord s (m.cell x) - a.val := checked hc
  have h₁ := m.sum_save _ _ _ _ hs; have h₂ := m.le_sum t y
  have h₃ := bounds s p; have h₄ := bounds t (m.cell y); have h₅ := PrimTy.uint_nonneg a
  unfold equals at hi
  exact compound_fits rfl (by omega) (by omega)

/-- The step succeeds and ends in `Q`: the total counterpart of `After`. -/
def Runs (σ : State C Γ) (step : TStep C Γ Δ) (Q : State C Δ → Prop) : Prop :=
  ∃ o, step σ = .ok o ∧ Q o.st

namespace Runs
theorem seq {Ξ : Ctx} {P : TStep C Γ Δ} {next : TStep C Δ Ξ} {Q : State C Ξ → Prop}
    (h : Runs σ P fun t => Runs t next Q) : Runs σ (TRun.seq P next) Q := by
  obtain ⟨o, ho, o', ho', hq⟩ := h
  exact ⟨⟨o'.st, o.ext.trans o'.ext⟩, by unfold TRun.seq; rw [ho]; dsimp only; rw [ho']; rfl, hq⟩
theorem nil {Q : State C Γ → Prop} (h : Q σ) : Runs σ TRun.nil Q := ⟨_, rfl, h⟩
/-- `require(l >= a)` on a word reference that holds enough. -/
theorem requireGe {l : Loc C Γ (.prim .uint)} {e : Simple C Γ .uint}
    {ha : BinOp.ge.accepts .uint = true} {hq : BinOp.ge.ret .uint = .bool} {Q : State C Γ → Prop}
    (hl : l.resolveT σ = .ok p) (hv : (σ.storage.find p).isSome = true)
    (hc : (e.evalT σ).val ≤ readWord σ.storage p) (h : Q σ) :
    Runs σ (TRun.require (.binop .ge ha hq (.read l) (.simple e))) Q := by
  obtain ⟨⟨old⟩, ho⟩ := Option.isSome_iff_exists.mp hv
  unfold readWord at hc; rw [ho] at hc
  have hx : (Val.read l).evalT σ = .ok old := by
    change (l.resolveT σ >>= _) = _; rw [hl]
    change (TRes.ofOpt (σ.storage.find p) >>= _) = _; rw [ho]; rfl
  have hb : (Val.binop .ge ha hq (.read l) (.simple e)).evalT σ = .ok true := by
    change ((Val.read l).evalT σ >>= _) = _; rw [hx]
    change Except.ok (decide ((e.evalT σ).val ≤ old.val)) = _; rw [decide_eq_true hc]
  exact ⟨⟨σ, List.prefix_refl _⟩, by unfold TRun.require; rw [hb]; rfl, h⟩
/-- `m[k] op= e`, given that the checked operation succeeds. -/
theorem mapOp {op : BinOp} {k e : Simple C Γ .uint} {name : Name}
    {hm : C.rootType name = some MapTy} {Q : State C Γ → Prop} (hc : compoundT op .uint
      (readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ))) (e.evalT σ).val = some v)
    (h : ∀ t, σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) (.prim v) = some t →
      Q (σ.withStorage t)) :
    Runs σ (TRun.opAssign op (.index .map (.loc (.root name hm)) k) (.simple e)) Q := by
  have ht := (MapSlot.mk name hm).total σ.storage (k.evalT σ)
  obtain ⟨⟨old⟩, ho⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨t, hs⟩ := Option.isSome_iff_exists.mp
    ((Decide.Storage.save_isSome σ.storage _ (.prim v)).trans ht)
  unfold readWord at hc; rw [ho] at hc
  refine ⟨⟨σ.withStorage t, List.prefix_refl _⟩, ?_, h t hs⟩
  change opStoreT σ op ((MapSlot.mk name hm).cell (k.evalT σ)) (e.evalT σ) = _
  unfold opStoreT; rw [ho]
  change (TRes.ofOpt (compoundT op .uint old.val (e.evalT σ).val) >>= _) = _
  rw [hc]; change (TRes.ofOpt (σ.storage.save _ (.prim v)) >>= _) = _
  rw [hs]; rfl
/-- Enter a call whose arguments evaluate; nothing is said of the state after it. -/
theorem enter {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} {Q : State C Δ → Prop}
    {e : TEnv C σ.H ps} (he : args.evalT σ = .ok e)
    (h : Runs (ret.enterT (σ.withEnv e)).st body fun _ => True) (hq : ∀ t, Q t) :
    Runs σ (TRun.call args ret ext body) Q := by
  obtain ⟨o, ho, _⟩ := h
  have hr : ∃ o', TRun.call args ret ext body σ = .ok o' := by
    unfold TRun.call; rw [he]; change ∃ o', (body _ >>= _) = _; rw [ho]; exact ⟨_, rfl⟩
  obtain ⟨o', ho'⟩ := hr; exact ⟨o', ho', hq _⟩
end Runs
end General

/-- `balances`. -/
abbrev bal : MapSlot HardhatToken := ⟨"balances", rfl⟩
/-- `totalSupply`. -/
abbrev sup : SRef HardhatToken (.prim .uint) := .ofRoot "totalSupply" rfl
/-- `sum(balances) == totalSupply`. -/
abbrev inv : Storage HardhatToken → Prop := equals bal sup

/-- The second parameter of `transfer`. As in `Burnable.lean`, the compiled call reads its
arguments from the caller's locals: the pre-state name `old`, then the parameters, last one
first. -/
abbrev amount (σ : State HardhatToken [.old, .val .uint, .val .uint]) : Word :=
  TEnv.get (.there .here) σ.env
/-- The first parameter of `transfer`. -/
abbrev recipient (σ : State HardhatToken [.old, .val .uint, .val .uint]) : Word :=
  TEnv.get (.there (.there .here)) σ.env

/-! ## Deployment -/

/-- A successful constructor run from the initial storage establishes the invariant, with a supply
of 1000000. -/
theorem constructor_run {σ : State HardhatToken []} {o} (h₀ : σ.storage = Storage.init HardhatToken)
    (hr : Prog.run σ sumCall[HardhatToken]{ constructor } = .ok o) :
    inv o.st.storage ∧ readWord o.st.storage sup = 1000000 := by
  refine steps (Q := fun u => inv u.storage ∧ readWord u.storage sup = 1000000) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; refine Capped.assignVal rfl fun v s hv hs => ?_; cases hv
  apply seq; refine Capped.assignVal resolve fun w t hw ht => ?_
  have hw := read_value rfl hw
  apply seq; refine Capped.assignVal rfl fun x u _ hu => ?_
  apply MappingSum.done; intro g; apply MappingSum.done
  have hτ : τ.storage = Storage.init HardhatToken := by subst hτ; exact h₀
  have h₁ : bal.sum s = 0 := by
    rw [bal.frame (by exact (by decide : "totalSupply" ≠ "balances")) hs, hτ]; exact bal.initial
  have h₂ : readWord s sup = 1000000 := read_save hs
  have h₃ := bal.sum_save _ _ _ _ ht
  have h₄ : readWord t sup = readWord s sup :=
    root_frame (by exact (by decide : "balances" ≠ "totalSupply")) ht
  have h₅ : Same bal sup t u := .save (by exact (by decide : "owner" ≠ "balances"))
    (by exact (by decide : "owner" ≠ "totalSupply")) hu
  have h₆ := bal.le_sum s τ.tx.msgSender; have h₇ := bounds s (bal.cell τ.tx.msgSender)
  change w.val = readWord s sup at hw
  change bal.sum t = bal.sum s - readWord s (bal.cell τ.tx.msgSender) + w.val at h₃
  change inv u ∧ readWord u sup = 1000000
  exact ⟨h₅.keeps (by unfold equals; omega), by rw [h₅.2.2]; omega⟩

/-- The constructor does run successfully from the initial state, so `constructor_run` applies. -/
theorem constructor_succeeds :
    ∃ o, Prog.run (State.init HardhatToken) sumCall[HardhatToken]{ constructor } = .ok o := by
  have h : (Prog.run (State.init HardhatToken)
      sumCall[HardhatToken]{ constructor }).toBool = true := by decide +kernel
  revert h; cases Prog.run (State.init HardhatToken) sumCall[HardhatToken]{ constructor } with
  | ok o => exact fun _ => ⟨o, rfl⟩
  | error => intro h; cases h

/-! ## Calls -/

/-- Every successful `transfer(to, amount)`, from any typed store, moves `amount` from the caller
to `to` and leaves the other balances and the supply alone; a self-transfer changes no balance. -/
theorem transfer_run {σ : State HardhatToken [.old, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[HardhatToken]{ transfer } = .ok o) :
    Effect.Holds bal sup σ.storage o.st.storage
      (.moves (amount σ) σ.tx.msgSender (recipient σ)) := by
  refine steps (Q := fun u => Effect.Holds bal sup σ.storage u.storage (.moves _ _ _)) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; apply MappingSum.require
  apply seq; apply mapOp; intro v s hc hs
  apply seq; apply mapOp; intro w t hd ht
  apply MappingSum.done; intro g; apply MappingSum.done
  have h := moves_of_writes (m := bal) (p := sup)
    (by exact (by decide : "balances" ≠ "totalSupply")) hc hs hd ht
  subst hτ; exact h

/-- `transfer` keeps the invariant, for a self-transfer as for two distinct accounts. -/
theorem transfer_keeps : Keeps inv sumCall[HardhatToken]{ transfer } :=
  fun _ _ hi hr => Effect.keeps (transfer_run hr) hi

/-- `balanceOf` keeps the invariant. -/
theorem balanceOf_keeps : Keeps inv sumCall[HardhatToken]{ balanceOf } := by
  apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
  apply seq; apply decl; intro _; apply seq; refine invoke (I := inv) hi ?_ ?_
  all_goals intro s h; apply seq; apply localWrite; intro _; exact MappingSum.done h

/-- For two distinct accounts, a successful transfer leaves `balances[msg.sender] + balances[to]`
as it was. The invariant is not assumed. -/
theorem transfer_pair {σ : State HardhatToken [.old, .val .uint, .val .uint]} {o}
    (ne : σ.tx.msgSender ≠ recipient σ)
    (hr : Prog.run σ sumCall[HardhatToken]{ transfer } = .ok o) :
    readWord o.st.storage (bal.cell σ.tx.msgSender) + readWord o.st.storage (bal.cell (recipient σ))
      = readWord σ.storage (bal.cell σ.tx.msgSender)
        + readWord σ.storage (bal.cell (recipient σ)) := by
  obtain ⟨_, h, _⟩ := transfer_run hr
  obtain ⟨h₁, h₂⟩ := h ne; unfold TokenSpec.bal at h₁ h₂; omega

/-! ## Consequences of the invariant -/

/-- Every balance is at most the supply. -/
theorem balance_le_supply {s : Storage HardhatToken} (hi : inv s) (k : Word) :
    readWord s (bal.cell k) ≤ readWord s sup := hi ▸ bal.le_sum s k

/-- Two distinct accounts together hold at most the supply. -/
theorem pair_le_supply {s : Storage HardhatToken} (hi : inv s) {j k : Word} (ne : j ≠ k) :
    readWord s (bal.cell j) + readWord s (bal.cell k) ≤ readWord s sup :=
  hi ▸ pair_le_sum bal s ne

/-- Under the invariant a transfer with enough funds succeeds, for a self-transfer as for two
distinct accounts: neither the debit nor the credit of `credit_fits` reverts. -/
theorem transfer_succeeds {σ : State HardhatToken [.old, .val .uint, .val .uint]}
    (hi : inv σ.storage)
    (funds : (amount σ).val ≤ readWord σ.storage (bal.cell σ.tx.msgSender)) :
    ∃ o, Prog.run σ sumCall[HardhatToken]{ transfer } = .ok o := by
  have hb := bounds σ.storage (bal.cell σ.tx.msgSender); have ha := PrimTy.uint_nonneg (amount σ)
  obtain ⟨v, hv⟩ := compound_fits (op := .sub) (i := readWord σ.storage (bal.cell σ.tx.msgSender))
    (j := (amount σ).val) rfl (by omega) (by omega)
  suffices h : Runs σ (Prog.runC sumCall[HardhatToken]{ transfer }) fun _ => True by
    obtain ⟨o, ho, _⟩ := h
    exact ⟨o, by unfold Prog.run; rw [Prog.runR_eq]; exact ho⟩
  simp only [Prog.runC, Stmt.runC]
  apply Runs.seq; refine Runs.enter rfl ?_ fun _ => Runs.nil trivial
  apply Runs.seq; refine Runs.requireGe (p := bal.cell σ.tx.msgSender) resolve
    (bal.total σ.storage _) funds ?_
  apply Runs.seq; refine Runs.mapOp hv fun t ht => ?_
  obtain ⟨w, hw⟩ := credit_fits hi hv ht (recipient σ)
  apply Runs.seq; exact Runs.mapOp hw fun _ _ => Runs.nil trivial

/-! ## Control: without the invariant the credit can overflow -/

private def one : Word := ⟨1, by decide⟩
private def two : Word := ⟨2, by decide⟩
private def top : Word := ⟨2 ^ 256 - 1, by decide +kernel⟩
/-- `balances[1] == 1`, `balances[2] == 2 ** 256 - 1` and `totalSupply == 0`. -/
private def overfull : Storage HardhatToken :=
  (((Storage.init HardhatToken).save (bal.cell one) (.prim one)).bind
    (·.save (bal.cell two) (.prim top))).getD (Storage.init HardhatToken)
/-- Account 1 calls `transfer(2, 1)`. -/
private def start : State HardhatToken [.old, .val .uint, .val .uint] :=
  { State.init HardhatToken with
    storage := overfull, env := (overfull, one, two, ())
    tx := { (State.init HardhatToken).tx with msgSender := one } }

/-- A typed store without the invariant on which a transfer with enough funds between distinct
accounts reverts at the credit: the checked debit succeeds and is stored, and the checked credit
of the store it leaves has no value. -/
theorem credit_reverts : ∃ σ : State HardhatToken [.old, .val .uint, .val .uint],
    ¬ inv σ.storage ∧ σ.tx.msgSender ≠ recipient σ ∧
    (amount σ).val ≤ readWord σ.storage (bal.cell σ.tx.msgSender) ∧
    (∃ v t, compoundT .sub .uint (readWord σ.storage (bal.cell σ.tx.msgSender)) (amount σ).val
        = some v ∧ σ.storage.save (bal.cell σ.tx.msgSender) (.prim v) = some t ∧
      compoundT .add .uint (readWord t (bal.cell (recipient σ))) (amount σ).val = none) ∧
    Prog.run σ sumCall[HardhatToken]{ transfer } = .error .revert := by
  have h₁ : readWord start.storage (bal.cell one) = 1 := by decide +kernel
  have h₂ : readWord start.storage (bal.cell two) = 2 ^ 256 - 1 := by decide +kernel
  have ne : one ≠ two := by decide
  have hc : compoundT .sub .uint (readWord start.storage (bal.cell one)) one.val
      = some ⟨0, by decide⟩ := by rw [h₁]; rfl
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
    ((Decide.Storage.save_isSome start.storage (bal.cell one)
      (.prim (⟨0, by decide⟩ : Word))).trans (bal.total _ _))
  have h₃ : readWord t (bal.cell two) = 2 ^ 256 - 1 :=
    ((Moved.entry (p := sup) (v := ⟨0, by decide⟩) (d := -1) rfl
      (by exact (by decide : "totalSupply" ≠ "balances")) (by rw [h₁]; rfl) ht).others two
        (Ne.symm ne)).trans h₂
  refine ⟨start, fun hi => ?_, ne, ?_, ⟨_, t, hc, ht, ?_⟩, ?_⟩
  · have := pair_le_supply hi ne; have := (bounds start.storage sup).2
    unfold Semantics.uintBound at this; omega
  · change (1 : Int) ≤ readWord start.storage (bal.cell one); omega
  · change compoundT .add .uint (readWord t (bal.cell two)) one.val = none; rw [h₃]; decide +kernel
  · have h : (match Prog.run start sumCall[HardhatToken]{ transfer } with
        | .error .revert => true | _ => false) = true := by decide +kernel
    revert h; cases Prog.run start sumCall[HardhatToken]{ transfer } with
    | ok => intro h; cases h
    | error e => cases e <;> intro h <;> first | rfl | cases h

/-- info: 'Solidity.Examples.SumInvariants.HardhatToken.moves_of_writes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms moves_of_writes
/-- info: 'Solidity.Examples.SumInvariants.HardhatToken.pair_le_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pair_le_sum
/-- info: 'Solidity.Examples.SumInvariants.HardhatToken.credit_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms credit_fits
/-- info: 'Solidity.Examples.SumInvariants.HardhatToken.constructor_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms constructor_run
/-- info: 'Solidity.Examples.SumInvariants.HardhatToken.constructor_succeeds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms constructor_succeeds
/-- info: 'Solidity.Examples.SumInvariants.HardhatToken.transfer_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transfer_run
/-- info: 'Solidity.Examples.SumInvariants.HardhatToken.transfer_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transfer_keeps
/-- info: 'Solidity.Examples.SumInvariants.HardhatToken.balanceOf_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms balanceOf_keeps
/-- info: 'Solidity.Examples.SumInvariants.HardhatToken.transfer_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transfer_pair
/-- info: 'Solidity.Examples.SumInvariants.HardhatToken.balance_le_supply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms balance_le_supply
/-- info: 'Solidity.Examples.SumInvariants.HardhatToken.pair_le_supply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pair_le_supply
/-- info: 'Solidity.Examples.SumInvariants.HardhatToken.transfer_succeeds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms transfer_succeeds
/-- info: 'Solidity.Examples.SumInvariants.HardhatToken.credit_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms credit_reverts
end Solidity.Examples.SumInvariants.HardhatToken
