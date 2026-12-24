import Solidity.Examples.SumInvariants.Burnable
import Solidity.Examples.SumInvariants.Capped
import Solidity.Examples.SumInvariants.FeeOnTransfer
import Solidity.Examples.Benchmark.TokenExtensions.CappedSupply

/-! # OpenZeppelin 5 `ERC20Capped`: `_update` keeps the balance sum equal to the supply

About committed (`.ok`) runs of the calls of `Benchmark/TokenExtensions/CappedSupply.lean`, where one
`_update` mints, burns and transfers, and tests the cap after its writes.

* `initial`, `constructorKeeps`: the invariant `Conserved` at deployment.
* `update_mint`, `update_burn`, `update_transfer`, `update_self`, `update_zero`: the exact effect of
  `_update` under `Conserved`, by case; `updateKeeps` joins them.
* `update_no_wrap`: neither the unchecked credit nor the unchecked supply decrease wraps.
* `mintKeeps`, `mint_belowCap`: `_mint` keeps `Conserved` and ends with the supply at most the cap.
* `updateKeepsCap`: under `Conserved`, `_update` also keeps the supply at most the cap. Alone the cap bound
  is not kept: `Control.cap_needs_conserved`.
* `Control.transfer_wraps`: without `Conserved` a transfer wraps the receiver's balance.

The port's obligations `update_obligation` and `mint_obligation` have no such hypothesis and are not proved
here. The section `General` is about any contract. -/
namespace Solidity.Examples.SumInvariants.CappedSupply
open MappingSum Operations Accounting TokenSpec
open Burnable (declValue read_value assignSubW enter steps)
open Capped (initialEquals readRoot localExact assignVal)
open Solidity.Examples.Benchmark.TokenExtensions.CappedSupply
attribute [local irreducible] bsum

/-! ## Any contract -/
section General
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ} {R : State C Γ → Prop}
/-- `if`, its condition known in each branch (`MappingSum.branch` forgets it). -/
theorem branchKnown {c : Val C Γ .bool} {P : TStep C Γ Δ} {N : TStep C Γ Ξ} {a : Ext Γ Δ} {b : Ext Γ Ξ}
    (yes : c.evalT σ = .ok (true : Bool) → After σ P fun t => R (t.drop a))
    (no : c.evalT σ = .ok (false : Bool) → After σ N fun t => R (t.drop b)) :
    After σ (TRun.ite c a P b N) R := by
  intro o hr; obtain ⟨v, hv, h⟩ := tbind_ok_inv hr
  cases v <;> obtain ⟨x, hx, rfl⟩ := tmap_ok_inv h
  · exact no hv x hx
  · exact yes hv x hx
/-- `if (c) { revert(); }`: the run goes on only where `c` is false. -/
theorem revertIf {c : Val C Γ .bool} {a b : Ext Γ Γ}
    (h : c.evalT σ = .ok (false : Bool) → R (σ.drop b)) :
    After σ (TRun.ite c a (TRun.seq (fun _ => .error .revert) TRun.nil) b TRun.nil) R :=
  branchKnown (fun _ => seq fun _ hr => nomatch hr) fun hc => done (h hc)
/-- The value of `x == 0`. -/
theorem isZero {x : Simple C Γ .uint} {h₁ h₃} {h₂ : BinOp.eqB.ret .uint = .bool} {b : Bool}
    (h : (Val.binop .eqB h₁ h₂ (.simple x) (.simple (.lit 0 h₃))).evalT σ = .ok b) :
    decide ((x.evalT σ).val = 0) = b := Except.ok.inj h
/-- The value of `x < y`. -/
theorem isLt {x y : Simple C Γ .uint} {h₁} {h₂ : BinOp.lt.ret .uint = .bool} {b : Bool}
    (h : (Val.binop .lt h₁ h₂ (.simple x) (.simple y)).evalT σ = .ok b) :
    decide ((x.evalT σ).val < (y.evalT σ).val) = b := Except.ok.inj h
/-- The value of `x > y`. -/
theorem isGt {x y : Simple C Γ .uint} {h₁} {h₂ : BinOp.gt.ret .uint = .bool} {b : Bool}
    (h : (Val.binop .gt h₁ h₂ (.simple x) (.simple y)).evalT σ = .ok b) :
    decide ((x.evalT σ).val > (y.evalT σ).val) = b := Except.ok.inj h
end General

/-! ## The contract -/
abbrev Store := Storage ERC20Capped
abbrev balances : MapSlot ERC20Capped := ⟨"_balances", rfl⟩
abbrev supply : SRef ERC20Capped (.prim .uint) := .ofRoot "_totalSupply" rfl
abbrev cap : SRef ERC20Capped (.prim .uint) := .ofRoot "_cap" rfl
/-- `_balances[k]`. -/ abbrev bal : Store → Word → Int := TokenSpec.bal balances
/-- `_totalSupply`. -/ abbrev sup (s : Store) : Int := readWord s supply
/-- `sum(_balances) == _totalSupply`, with the library's sum. -/
abbrev Conserved : Store → Prop := equals balances supply
/-- `_totalSupply <= _cap`. -/
abbrev BelowCap (s : Store) : Prop := sup s ≤ readWord s cap

/-! ### Deployment -/
/-- No balances and no supply before the constructor runs. -/
theorem initial : Conserved (Storage.init ERC20Capped) := initialEquals balances rfl
/-- The constructor writes `_cap` only. -/
theorem constructorOnly {I : Store → Prop} (h : ∀ s t (x : Word), I s → s.save cap (.prim x) = some t → I t) :
    Keeps I sumCall[ERC20Capped]{ «constructor» } := by
  apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
  apply seq; refine invoke (I := I) hi ?_ (fun _ h => MappingSum.done h)
  intro s hs; apply seq; refine revertIf fun _ => ?_
  apply seq; refine assignVal (l := .root "_cap" rfl) (p := cap) rfl fun x t _ ht => ?_
  exact MappingSum.done (h _ t x hs ht)
/-- **The constructor keeps `sum(_balances) == _totalSupply`.** -/
theorem constructorKeeps : Keeps Conserved sumCall[ERC20Capped]{ «constructor» } :=
  constructorOnly fun _ _ x h hs => (Moved.off (k := x) (by decide) (by decide) hs).keeps h
/-- A successful constructor run from the initial storage ends conserved and below the cap. -/
theorem deployed {σ} {o} (h₀ : σ.storage = Storage.init ERC20Capped)
    (hr : Prog.run σ sumCall[ERC20Capped]{ «constructor» } = .ok o) :
    Conserved o.st.storage ∧ BelowCap o.st.storage := by
  refine ⟨constructorKeeps σ o (h₀ ▸ initial) hr, ?_⟩
  have h : sup o.st.storage = 0 := constructorOnly (I := fun s => sup s = 0)
    (fun s t x h hs => (readRoot (p := supply) (by decide) hs).trans h) σ o (h₀ ▸ by decide +kernel) hr
  unfold BelowCap; rw [h]; exact (bounds _ _).1

/-! ### What a run of `_update` does, with no invariant -/
/-- The first `if`: a checked supply increase from `address(0)`, a guarded debit from an account. -/
def Debit (x a : Word) (s t : Store) : Prop :=
  if x.val = 0 then ∃ v : Word, v.val = sup s + a.val ∧ s.save supply (.prim v) = some t
  else a.val ≤ bal s x ∧ ∃ v : Word, v.val = (bal s x - a.val) % Semantics.uintBound ∧
    s.save (balances.cell x) (.prim v) = some t
/-- The second `if`: an unchecked supply decrease to `address(0)`, an unchecked credit to an account. -/
def Credit (y a : Word) (t u : Store) : Prop :=
  if y.val = 0 then ∃ v : Word, v.val = (sup t - a.val) % Semantics.uintBound ∧
    t.save supply (.prim v) = some u
  else ∃ v : Word, v.val = (bal t y + a.val) % Semantics.uintBound ∧
    t.save (balances.cell y) (.prim v) = some u
/-- `_update(x, y, a)` from `s` to `u`: the two steps, and the cap test where `x` is `address(0)`. -/
structure Updated (x y a : Word) (s u : Store) : Prop where
  writes : ∃ t, Debit x a s t ∧ Credit y a t u
  capped : x.val = 0 → BelowCap u

open FeeOnTransfer (zero)
section
variable {x y a v : Word} {s t u : Store}
theorem BelowCap.of_reads {n m : Word} (hn : n.val = sup u) (hm : m.val = readWord u cap)
    (h : n.val ≤ m.val) : BelowCap u := by unfold BelowCap; rw [← hn, ← hm]; exact h
theorem Debit.mint (h : x.val = 0) (hv : v.val = sup s + a.val) (hs : s.save supply (.prim v) = some t) :
    Debit x a s t := by unfold Debit; rw [if_pos h]; exact ⟨v, hv, hs⟩
theorem Debit.account {b : Word} (h : x.val ≠ 0) (hb : b.val = bal s x) (hc : a.val ≤ b.val)
    (hv : v.val = (b.val - a.val) % Semantics.uintBound)
    (hs : s.save (balances.cell x) (.prim v) = some t) : Debit x a s t := by
  unfold Debit; rw [if_neg h, ← hb]; exact ⟨hc, v, hv, hs⟩
theorem Credit.burn (h : y.val = 0) (hv : v.val = (sup t - a.val) % Semantics.uintBound)
    (hs : t.save supply (.prim v) = some u) : Credit y a t u := by
  unfold Credit; rw [if_pos h]; exact ⟨v, hv, hs⟩
theorem Credit.account (h : y.val ≠ 0) (hv : v.val = (bal t y + a.val) % Semantics.uintBound)
    (hs : t.save (balances.cell y) (.prim v) = some u) : Credit y a t u := by
  unfold Credit; rw [if_neg h]; exact ⟨v, hv, hs⟩
end

/-- The state of `_update(from_, to, value)`. -/
abbrev UpdateState := State ERC20Capped [.old, .val .uint, .val .uint, .val .uint]
abbrev sender (σ : UpdateState) : Word := TEnv.get (.there (.there (.there .here))) σ.env
/-- `to` of `_update` and `account` of `_mint`. -/
abbrev receiver {Γ} (σ : State ERC20Capped (.old :: .val .uint :: .val .uint :: Γ)) : Word :=
  TEnv.get (.there (.there .here)) σ.env
abbrev amount {Γ} (σ : State ERC20Capped (.old :: .val .uint :: Γ)) : Word :=
  TEnv.get (.there .here) σ.env

/-- The last `if` of `_update`: the cap test. -/
local macro "capBody " h:ident d:ident e:ident " => " t:tacticSeq : tactic => `(tactic| (
  apply seq; refine branchKnown (fun c₃ => ?_) (fun c₃ => ?_)
  · apply seq; apply decl; intro _
    apply seq; refine enter fun e he π hπ => ?_; cases he
    apply seq; refine localExact fun m hm => ?_; have hm := read_value (p := cap) rfl hm
    apply MappingSum.done; intro _
    apply seq; refine declValue fun n hn => ?_; have hn := read_value (p := supply) rfl hn
    apply seq; refine revertIf fun hc => ?_; have hc := Int.not_lt.1 (of_decide_eq_false (isGt hc))
    subst hπ; apply MappingSum.done; apply MappingSum.done
    have $h := Updated.mk ⟨_, $d, $e⟩ fun _ => BelowCap.of_reads hn hm hc
    ($t)
  · apply MappingSum.done; apply MappingSum.done
    have c₃ := of_decide_eq_false (isZero c₃)
    have $h := Updated.mk ⟨_, $d, $e⟩ fun z => absurd z c₃
    ($t)))
/-- The second `if` of `_update`, then the cap test. -/
local macro "creditBody " h:ident d:ident " => " t:tacticSeq : tactic => `(tactic| (
  apply seq; refine branchKnown (fun c₂ => ?_) (fun c₂ => ?_)
  · apply seq; refine wrapping (op := .subW) (p := supply) rfl (Or.inr rfl) fun w u hw hu => ?_
    apply MappingSum.done
    have e := Credit.burn (of_decide_eq_true (isZero c₂)) (checked hw) hu
    capBody $h $d e => $t
  · apply seq; refine wrapping (op := .addW) resolve (Or.inl rfl) fun w u hw hu => ?_
    apply MappingSum.done
    have e := Credit.account (of_decide_eq_false (isZero c₂)) (checked hw) hu
    capBody $h $d e => $t))
/-- The body of `_update`, entered with its three arguments; `t` ends each branch with the run in `h`. -/
local macro "updateBody " h:ident " => " t:tacticSeq : tactic => `(tactic| (
  apply seq; refine branchKnown (fun c₁ => ?_) (fun c₁ => ?_)
  · apply seq; apply rootOp; intro v t hv ht; apply MappingSum.done
    have d := Debit.mint (of_decide_eq_true (isZero c₁)) (checked hv) ht
    creditBody $h d => $t
  · apply seq; refine declValue fun b hb => ?_; have hb := read_value resolve hb
    apply seq; refine revertIf fun hc => ?_; have hc := Int.not_lt.1 (of_decide_eq_false (isLt hc))
    apply seq; refine assignSubW resolve fun v t hv ht => ?_; apply MappingSum.done
    have d := Debit.account (of_decide_eq_false (isZero c₁)) hb hc hv ht
    creditBody $h d => $t))
theorem update_run {σ : UpdateState} {o} (hr : Prog.run σ sumCall[ERC20Capped]{ _update } = .ok o) :
    Updated (sender σ) (receiver σ) (amount σ) σ.storage o.st.storage := by
  refine steps (Q := fun u => Updated (sender σ) (receiver σ) (amount σ) σ.storage u.storage) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  updateBody h => (intro g; apply MappingSum.done; subst hτ; exact h)
theorem mint_run {σ : State ERC20Capped [.old, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[ERC20Capped]{ _mint } = .ok o) :
    (receiver σ).val ≠ 0 ∧ Updated zero (receiver σ) (amount σ) σ.storage o.st.storage := by
  refine steps (Q := fun u => (receiver σ).val ≠ 0 ∧
    Updated zero (receiver σ) (amount σ) σ.storage u.storage) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; refine revertIf fun h₀ => ?_
  have h₀ := of_decide_eq_false (isZero h₀)
  apply seq; refine enter fun e he ρ hρ => ?_; cases he
  updateBody h =>
    (intro g; apply MappingSum.done; intro g; apply MappingSum.done; subst hρ hτ; exact ⟨h₀, h⟩)

/-! ### Nothing wraps under the invariant -/
section Steps
variable {x y a : Word} {s t u : Store}
/-- The first step changes one balance or the supply, and opens the gap `-a` between sum and supply. -/
theorem Debit.exact (h : Debit x a s t) :
    sup t = sup s + (if x.val = 0 then a.val else 0) ∧
    (∀ k, bal t k = bal s k - if x.val ≠ 0 ∧ k = x then a.val else 0) ∧
    readWord t cap = readWord s cap ∧ Moved balances supply x (-a.val) s t := by
  unfold Debit at h; split at h
  · next z =>
    obtain ⟨v, hv, hs⟩ := h
    refine ⟨by rw [if_pos z, sup, read_save hs, hv], fun k => ?_, readRoot (by decide) hs, .supply (by decide) hv hs⟩
    rw [if_neg (fun e => e.1 z), Int.sub_zero]; exact readRoot (by exact (by decide : "_totalSupply" ≠ "_balances")) hs
  · next z =>
    obtain ⟨hc, v, hv, hs⟩ := h
    have hv : v.val = bal s x + -a.val := by
      have : 0 ≤ bal s x ∧ bal s x < _ := bounds s _; have := PrimTy.uint_nonneg a
      rw [hv, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have m : Moved balances supply x (-a.val) s t := .entry rfl (by decide) hv hs
    refine ⟨?_, fun k => ?_, readRoot (by exact (by decide : "_balances" ≠ "_cap")) hs, m⟩
    · rw [if_neg z, Int.add_zero]; exact readRoot (by exact (by decide : "_balances" ≠ "_totalSupply")) hs
    · by_cases e : k = x
      · subst e; rw [if_pos ⟨z, rfl⟩, bal, TokenSpec.bal, read_save hs, hv]; rfl
      · rw [if_neg (fun h => e h.2), Int.sub_zero]; exact m.others k e
/-- **By `le_sum`, neither unchecked operation of the second step can wrap**: every balance is at most
the sum, which the first step left at the supply minus `a`. -/
theorem Debit.no_wrap (h : Debit x a s t) (hi : Conserved s) :
    a.val ≤ sup t ∧ ∀ k, bal t k + a.val < Semantics.uintBound := by
  have g := h.exact.2.2.2.gap; have hb := bounds t supply; unfold Conserved equals at hi
  refine ⟨?_, fun k => ?_⟩
  · have := balances.le_sum t x; have := bounds t (balances.cell x); dsimp only [sup]; omega
  · have := balances.le_sum t k; dsimp only [bal, TokenSpec.bal]; omega
/-- The second step where nothing wraps. -/
theorem Credit.exact (h : Credit y a t u) (hd : a.val ≤ sup t)
    (hc : ∀ k, bal t k + a.val < Semantics.uintBound) :
    sup u = sup t - (if y.val = 0 then a.val else 0) ∧
    (∀ k, bal u k = bal t k + if y.val ≠ 0 ∧ k = y then a.val else 0) ∧
    readWord u cap = readWord t cap := by
  have ha := PrimTy.uint_nonneg a
  unfold Credit at h; split at h
  · next z =>
    obtain ⟨v, hv, hs⟩ := h; have hb : 0 ≤ sup t ∧ sup t < _ := bounds t _
    refine ⟨?_, fun k => ?_, readRoot (by decide) hs⟩
    · rw [if_pos z, sup, read_save hs, hv, Int.emod_eq_of_lt (by omega) (by omega)]
    · rw [if_neg (fun e => e.1 z), Int.add_zero]
      exact readRoot (by exact (by decide : "_totalSupply" ≠ "_balances")) hs
  · next z =>
    obtain ⟨v, hv, hs⟩ := h; have hb : 0 ≤ bal t y ∧ bal t y < _ := bounds t _
    have hv : v.val = bal t y + a.val := by rw [hv, Int.emod_eq_of_lt (by omega) (hc y)]
    refine ⟨?_, fun k => ?_, readRoot (by exact (by decide : "_balances" ≠ "_cap")) hs⟩
    · rw [if_neg z, Int.sub_zero]; exact readRoot (by exact (by decide : "_balances" ≠ "_totalSupply")) hs
    · by_cases e : k = y
      · subst e; rw [if_pos ⟨z, rfl⟩, bal, TokenSpec.bal, read_save hs, hv]
      · rw [if_neg (fun h => e h.2), Int.add_zero]
        exact (Moved.entry (p := supply) (k := y) rfl (by decide) hv hs).others k e
/-- All reads after `_update(x, y, a)`, for every choice of the two addresses. -/
theorem Updated.exact (h : Updated x y a s u) (hi : Conserved s) :
    sup u = sup s + (if x.val = 0 then a.val else 0) - (if y.val = 0 then a.val else 0) ∧
    (∀ k, bal u k = bal s k - (if x.val ≠ 0 ∧ k = x then a.val else 0) +
      if y.val ≠ 0 ∧ k = y then a.val else 0) ∧
    readWord u cap = readWord s cap := by
  obtain ⟨t, d, c⟩ := h.writes
  have ⟨h₁, h₂, h₃, _⟩ := d.exact; have ⟨g₁, g₂, g₃⟩ := c.exact (d.no_wrap hi).1 (d.no_wrap hi).2
  exact ⟨by rw [g₁, h₁], fun k => by rw [g₂, h₂], g₃.trans h₃⟩
theorem Updated.covered (h : Updated x y a s u) (z : x.val ≠ 0) : a.val ≤ bal s x := by
  obtain ⟨_, d, _⟩ := h.writes; unfold Debit at d; rw [if_neg z] at d; exact d.1

/-! ### The five cases -/
/-- Mint. -/
theorem Updated.mint (h : Updated x y a s u) (hi : Conserved s) (hx : x.val = 0) (hy : y.val ≠ 0) :
    (Effect.mints a y).Holds balances supply s u := by
  have ⟨h₁, h₂, _⟩ := h.exact hi
  refine ⟨(h₂ y).trans ?_, fun k hk => (h₂ k).trans ?_, h₁.trans ?_⟩ <;> simp [*]
/-- Burn. -/
theorem Updated.burn (h : Updated x y a s u) (hi : Conserved s) (hx : x.val ≠ 0) (hy : y.val = 0) :
    (Effect.burns a x).Holds balances supply s u := by
  have ⟨h₁, h₂, _⟩ := h.exact hi
  refine ⟨h.covered hx, (h₂ x).trans ?_, fun k hk => (h₂ k).trans ?_, h₁.trans ?_⟩ <;> simp [*]
/-- Transfer between different accounts. -/
theorem Updated.transfer (h : Updated x y a s u) (hi : Conserved s) (hx : x.val ≠ 0) (hy : y.val ≠ 0)
    (ne : x ≠ y) : (Effect.moves a x y).Holds balances supply s u := by
  have ⟨h₁, h₂, _⟩ := h.exact hi
  refine ⟨h.covered hx, fun _ => ⟨(h₂ x).trans ?_, (h₂ y).trans ?_⟩, fun e => absurd e ne,
    fun k hk => (h₂ k).trans ?_, h₁.trans ?_⟩ <;> simp [*, ne.symm]
/-- Self-transfer. -/
theorem Updated.self (h : Updated x y a s u) (hi : Conserved s) (hx : x.val ≠ 0) (e : x = y) :
    Effect.none.Holds balances supply s u := by
  subst e
  have ⟨h₁, h₂, _⟩ := h.exact hi
  refine ⟨fun k => (h₂ k).trans ?_, h₁.trans ?_⟩
  · rw [Int.sub_add_cancel]
  · simp [*]
/-- Both addresses 0. -/
theorem Updated.zero (h : Updated x y a s u) (hi : Conserved s) (hx : x.val = 0) (hy : y.val = 0) :
    Effect.none.Holds balances supply s u := by
  have ⟨h₁, h₂, _⟩ := h.exact hi
  refine ⟨fun k => (h₂ k).trans ?_, h₁.trans ?_⟩
  · simp [*]
  · rw [if_pos hx, if_pos hy, Int.add_sub_cancel]
theorem Updated.keeps (h : Updated x y a s u) (hi : Conserved s) : Conserved u := by
  by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
  · exact Effect.keeps (h.zero hi hx hy) hi
  · exact Effect.keeps (h.mint hi hx hy) hi
  · exact Effect.keeps (h.burn hi hx hy) hi
  · by_cases e : x = y
    · exact Effect.keeps (h.self hi hx e) hi
    · exact Effect.keeps (h.transfer hi hx hy e) hi
/-- From `address(0)` the cap test decides; otherwise the supply does not grow. -/
theorem Updated.belowCap (h : Updated x y a s u) (hi : Conserved s) (hc : BelowCap s) : BelowCap u := by
  by_cases hx : x.val = 0
  · exact h.capped hx
  · have ⟨h₁, _, h₃⟩ := h.exact hi; have := PrimTy.uint_nonneg a
    unfold BelowCap at *; rw [h₁, h₃, if_neg hx]; split <;> omega
end Steps

/-! ### `_update` -/
section Update
variable {σ : UpdateState} {o : _}
/-- The operation `e` happened, exactly, and the sum still equals the supply. -/
abbrev Did (e : Effect) (s u : Store) : Prop := e.Holds balances supply s u ∧ Conserved u
theorem Did.of {e : Effect} {s u : Store} (h : e.Holds balances supply s u) (hi : Conserved s) : Did e s u :=
  ⟨h, Effect.keeps h hi⟩
variable (hi : Conserved σ.storage) (hr : Prog.run σ sumCall[ERC20Capped]{ _update } = .ok o)
include hi hr
/-- **Mint**: `from_ == address(0)`, `to != address(0)`. -/
theorem update_mint (hx : (sender σ).val = 0) (hy : (receiver σ).val ≠ 0) :
    Did (.mints (amount σ) (receiver σ)) σ.storage o.st.storage :=
  .of ((update_run hr).mint hi hx hy) hi
/-- **Burn**: `from_ != address(0)`, `to == address(0)`. -/
theorem update_burn (hx : (sender σ).val ≠ 0) (hy : (receiver σ).val = 0) :
    Did (.burns (amount σ) (sender σ)) σ.storage o.st.storage :=
  .of ((update_run hr).burn hi hx hy) hi
/-- **Transfer between different accounts**. -/
theorem update_transfer (hx : (sender σ).val ≠ 0) (hy : (receiver σ).val ≠ 0) (ne : sender σ ≠ receiver σ) :
    Did (.moves (amount σ) (sender σ) (receiver σ)) σ.storage o.st.storage :=
  .of ((update_run hr).transfer hi hx hy ne) hi
/-- **Self-transfer**: no balance and no supply changes. -/
theorem update_self (hx : (sender σ).val ≠ 0) (e : sender σ = receiver σ) :
    Did .none σ.storage o.st.storage :=
  .of ((update_run hr).self hi hx e) hi
/-- **Both addresses 0**: the increase and the decrease cancel. -/
theorem update_zero (hx : (sender σ).val = 0) (hy : (receiver σ).val = 0) :
    Did .none σ.storage o.st.storage :=
  .of ((update_run hr).zero hi hx hy) hi
/-- **No unchecked operation of the second step wraps**: in the store `t` between the two steps the supply
covers `value`, and the receiver's balance plus `value` is a word. -/
theorem update_no_wrap : ∃ t, Debit (sender σ) (amount σ) σ.storage t ∧
    Credit (receiver σ) (amount σ) t o.st.storage ∧ (amount σ).val ≤ sup t ∧
    bal t (receiver σ) + (amount σ).val < Semantics.uintBound :=
  have ⟨t, d, c⟩ := (update_run hr).writes; ⟨t, d, c, (d.no_wrap hi).1, (d.no_wrap hi).2 _⟩
end Update
/-- **Every successful `_update` keeps `sum(_balances) == _totalSupply`.** -/
theorem updateKeeps : Keeps Conserved sumCall[ERC20Capped]{ _update } := fun _ _ hi hr =>
  (update_run hr).keeps hi
/-- **With the invariant, every successful `_update` keeps `_totalSupply <= _cap`.** -/
theorem updateKeepsCap : Keeps (fun s => Conserved s ∧ BelowCap s) sumCall[ERC20Capped]{ _update } :=
  fun _ _ hi hr => ⟨(update_run hr).keeps hi.1, (update_run hr).belowCap hi.1 hi.2⟩

/-! ### `_mint` -/
section Mint
variable {σ : State ERC20Capped [.old, .val .uint, .val .uint]} {o : _}
/-- A successful `_mint(account, value)` mints exactly `value` to `account`, which is not `address(0)`. -/
theorem mint_exact (hi : Conserved σ.storage) (hr : Prog.run σ sumCall[ERC20Capped]{ _mint } = .ok o) :
    (receiver σ).val ≠ 0 ∧ Did (.mints (amount σ) (receiver σ)) σ.storage o.st.storage :=
  have ⟨h₀, h⟩ := mint_run hr; ⟨h₀, .of (h.mint hi rfl h₀) hi⟩
/-- **A successful `_mint` ends with the supply at most the cap**, from any store. -/
theorem mint_belowCap (hr : Prog.run σ sumCall[ERC20Capped]{ _mint } = .ok o) : BelowCap o.st.storage :=
  (mint_run hr).2.capped rfl
end Mint
/-- **Every successful `_mint` keeps `sum(_balances) == _totalSupply`.** -/
theorem mintKeeps : Keeps Conserved sumCall[ERC20Capped]{ _mint } := fun _ _ hi hr =>
  (mint_run hr).2.keeps hi

/-! ## Controls: the invariant is needed -/
namespace Control
open FeeOnTransfer (lit)
/-- `_cap = 1`, `_balances[1] = 1`, `_balances[2] = 2^256 - 1`, and a supply of 0 that counts neither. -/
def store : Store :=
  (((Storage.init ERC20Capped).save cap (.prim (lit 1))).bind fun s =>
    (s.save (balances.cell (lit 1)) (.prim (lit 1))).bind
      (·.save (balances.cell (lit 2)) (.prim FeeOnTransfer.maxWord))).getD (Storage.init _)
/-- `_update(x, y, a)` from `s`. -/
def call (s : Store) (x y a : Word) : UpdateState :=
  { State.init ERC20Capped with storage := s, env := (s, a, y, x, ()) }
/-- An evaluated run, as a statement about its last storage. -/
theorem ran {Γ Δ : Ctx} {P : Prog ERC20Capped Γ Δ} {σ : State ERC20Capped Γ} {Q : Store → Prop} [DecidablePred Q]
    (h : (Prog.run σ P).toOption.any (fun o => decide (Q o.st.storage)) = true) :
    ∃ o, Prog.run σ P = .ok o ∧ Q o.st.storage := by
  cases e : Prog.run σ P with
  | error => rw [e] at h; cases h
  | ok o => rw [e] at h; exact ⟨o, rfl, of_decide_eq_true h⟩
theorem store_reads : bal store (lit 2) = Semantics.uintBound - 1 ∧ sup store = 0 ∧ BelowCap store := by
  decide +kernel
theorem not_conserved : ¬ Conserved store := fun h => by
  have := balances.le_sum store (lit 2); have b := store_reads; dsimp only [bal, TokenSpec.bal, sup] at b
  unfold Conserved equals at h; have : Semantics.uintBound > 1 := by decide
  omega
/-- **Without the invariant a transfer wraps**: `_update(1, 2, 1)` succeeds and takes the receiver's
balance from `2^256 - 1` to 0. -/
theorem transfer_wraps : ∃ o, Prog.run (call store (lit 1) (lit 2) (lit 1)) sumCall[ERC20Capped]{ _update } = .ok o ∧
    bal o.st.storage (lit 2) = 0 := ran (Q := fun u => bal u (lit 2) = 0) (by decide +kernel)
/-- `_update(1, 0, 1)` burns more than the supply and wraps it from 0 to `2^256 - 1`, above the cap. -/
theorem burn_wraps : ∃ o, Prog.run (call store (lit 1) (lit 0) (lit 1)) sumCall[ERC20Capped]{ _update } = .ok o ∧
    sup o.st.storage = Semantics.uintBound - 1 ∧ ¬ BelowCap o.st.storage :=
  ran (Q := fun u => sup u = Semantics.uintBound - 1 ∧ ¬ BelowCap u) (by decide +kernel)
/-- **`_totalSupply <= _cap` alone is not kept by `_update`**: `updateKeepsCap` needs `Conserved`. -/
theorem cap_needs_conserved : ¬ Keeps BelowCap sumCall[ERC20Capped]{ _update } := fun h =>
  have ⟨o, hr, _, hn⟩ := burn_wraps; hn (h _ o store_reads.2.2 hr)
/-- Not vacuous: from the initial storage, deploy with cap 5, `_mint(1, 3)`, then a transfer, a
self-transfer, a burn, an `_update` with both addresses 0, and a mint by `_update`, all succeed. -/
example : ((do
    let o ← (Prog.run ((State.init ERC20Capped).push (t := .val .uint) (lit 5))
      sumCall[ERC20Capped]{ «constructor» }).toOption
    let s := o.st.storage
    let o ← (Prog.run ({ State.init ERC20Capped with storage := s, env := (s, lit 3, lit 1, ()) } :
      State ERC20Capped [.old, .val .uint, .val .uint]) sumCall[ERC20Capped]{ _mint }).toOption
    let upd (s : Store) (x y a : Word) : Option Store :=
      (Prog.run (call s x y a) sumCall[ERC20Capped]{ _update }).toOption.map (·.st.storage)
    let s ← upd o.st.storage (lit 1) (lit 2) (lit 2)
    let s ← upd s (lit 2) (lit 2) (lit 1)
    let s ← upd s (lit 2) (lit 0) (lit 1)
    let s ← upd s (lit 0) (lit 0) (lit 1)
    let s ← upd s (lit 0) (lit 1) (lit 2)
    return (bal s (lit 1), bal s (lit 2), sup s)) : Option (Int × Int × Int)) = some (3, 1, 4) := by decide +kernel
end Control

/-- The results, for one pin. -/
def results := And.intro initial <| And.intro constructorKeeps <| And.intro @deployed <|
  And.intro @update_mint <| And.intro @update_burn <| And.intro @update_transfer <| And.intro @update_self <|
  And.intro @update_zero <| And.intro updateKeeps <| And.intro @update_no_wrap <| And.intro @mint_exact <|
  And.intro mintKeeps <| And.intro @mint_belowCap <| And.intro updateKeepsCap <| And.intro Control.not_conserved <|
  And.intro Control.transfer_wraps <| And.intro Control.burn_wraps Control.cap_needs_conserved
/--
info: 'Solidity.Examples.SumInvariants.CappedSupply.results' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms results
end Solidity.Examples.SumInvariants.CappedSupply
