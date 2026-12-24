import Solidity.Examples.Benchmark.Defi.ERC4626.Shares
import Solidity.Examples.Benchmark.Tokens.ERC20Capped

/-! # ERC20Capped: the balances sum to the supply, and `_mint` does not wrap

Facts about committed (`.ok`) runs of the calls of `Benchmark/Tokens/ERC20Capped.lean`.
Those about the exact credit assume `Conserved` of the entry storage, which the port's
`mint_obligation` does not: nothing here proves that obligation, and `Control` has a typed
store where `_mint` wraps without it.

The first section is about any contract. -/
namespace Solidity.Examples.SumInvariants.Capped
open MappingSum Operations Accounting
open Solidity.Examples.Benchmark.Tokens.ERC20Capped

attribute [local irreducible] bsum

/-! ## Any contract -/
section General
variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {m : MapSlot C} {p : SRef C (.prim .uint)}
  {s t : Storage C} {k a v w : Word}
/-- `Accounting.initial` for state variables of any name. -/
theorem initialEquals (m : MapSlot C) {name : Name} (hp : C.rootType name = some (.prim .uint)) :
    equals m (.ofRoot name hp) (Storage.init C) := by
  unfold equals; rw [MapSlot.initial]; unfold readWord Storage.find Storage.init
  dsimp only [SRef.ofRoot]; rw [SFields.dflt_get hp]; rfl
/-- A write leaves a different state variable alone. -/
theorem readRoot {T : Ty} {r : SRef C T} {x : SVal T} (ne : r.root ≠ p.root)
    (hs : s.save r x = some t) : readWord t p = readWord s p := by
  apply read_frame _ hs; rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact ne
/-- A `require` that passes, its condition known (`MappingSum.require` forgets it). -/
theorem requireTrue {R : State C Γ → Prop} {c : Val C Γ .bool}
    (h : c.evalT σ = .ok (true : Bool) → R σ) : After σ (TRun.require c) R := by
  intro o hr; obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr
  cases v <;> cases hr; exact h hv
/-- An assigned local, its value known (`MappingSum.localWrite` forgets it). -/
theorem localExact {R : State C Γ → Prop} {q : PrimTy} {i : Idx Γ (.val q)} {e : Val C Γ q}
    (h : ∀ x, e.evalT σ = .ok x → R (σ.setLocal i x)) : After σ (TRun.assignLocal i e) R := by
  intro o hr; obtain ⟨x, hx, he⟩ := tbind_ok_inv hr; cases he; exact h x hx
/-- A read of a uint state variable or entry. -/
theorem readVal {l : Loc C Γ (.prim .uint)} {x : Word} (hl : l.resolveT σ = .ok p)
    (h : (Val.read l).evalT σ = .ok x) : readWord σ.storage p = x.val := by
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h; rw [hl] at hr; cases hr
  obtain ⟨y, hy, h⟩ := tbind_ok_inv h; cases h
  unfold readWord; rw [TRes.ofOpt_ok hy]; cases y; rfl
/-- `require(p + a <= b)` with a checked sum. -/
theorem sumLe {l : Loc C Γ (.prim .uint)} {a b : Simple C Γ .uint} {h₁ h₃ h₄}
    {h₂ : BinOp.le.ret .uint = .bool}
    (hl : l.resolveT σ = .ok p)
    (h : (Val.binop .le h₁ h₂ (.binop (p := .uint) .add h₃ h₄ (.read l) (.simple a))
      (.simple b)).evalT σ = .ok (true : Bool)) :
    readWord σ.storage p + (a.evalT σ).val ≤ (b.evalT σ).val := by
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h
  obtain ⟨y, hy, hx⟩ := tbind_ok_inv hx
  rw [readVal hl hy]
  have hx := checked (x := y.val + (a.evalT σ).val) (TRes.ofOpt_ok hx)
  rw [← hx]; exact of_decide_eq_true (Except.ok.inj h)
/-- `require(a != 0)`. -/
theorem neZero {a : Simple C Γ .uint} {h₁ h₃} {h₂ : BinOp.neB.ret .uint = .bool}
    (h : (Val.binop .neB h₁ h₂ (.simple a) (.simple (.lit 0 h₃))).evalT σ = .ok (true : Bool)) :
    (a.evalT σ).val ≠ 0 := by
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h; cases hx
  have h : (!decide ((a.evalT σ).val = 0)) = true := Except.ok.inj h
  simpa using h
/-- An assignment of a uint value to a state variable or entry. -/
theorem assignVal {R : State C Γ → Prop} {l : Loc C Γ (.prim .uint)} {e : Val C Γ .uint}
    (hl : l.resolveT σ = .ok p) (h : ∀ x t, e.evalT σ = .ok x →
      σ.storage.save p (.prim x) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l (.val e)) R := by
  intro o hr; obtain ⟨y, hy, hr⟩ := tbind_ok_inv hr
  obtain ⟨r, hr', hr⟩ := tbind_ok_inv hr; rw [hl] at hr'; cases hr'
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨x, hx, he⟩ := tbind_ok_inv hy; cases he; exact h x t hx (TRes.ofOpt_ok ht)
/-- A call, its arguments and the caller's locals known (`MappingSum.invoke` forgets them). -/
theorem callExact {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} {Q : State C Δ → Prop}
    (h : ∀ e, args.evalT σ = .ok e → After (ret.enterT (σ.withEnv e)).st body fun u =>
      ∀ x : σ.H <+: u.H, Q (u.withEnv
        (ret.leaveT (TEnv.wk x Γ σ.env) (TEnv.take rs (TEnv.drop ext u.env))))) :
    After σ (TRun.call args ret ext body) Q := by
  intro o hr; obtain ⟨e, he, hr⟩ := tbind_ok_inv hr
  obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr; cases hr; exact h e he x hx _
/-- **An unchecked credit after a checked supply increase does not wrap**: the old entry is at
most the sum (`le_sum`), so at most the old supply, and supply plus amount is a word. -/
theorem creditExact (ne : p.root ≠ m.name) (hi : equals m p s)
    (hv : v.val = readWord s p + a.val) (hs : s.save p (.prim v) = some t)
    (hw : compoundT .addW .uint (readWord t (m.cell k)) a.val = some w) :
    w.val = readWord s (m.cell k) + a.val := by
  have h := checked (x := (readWord t (m.cell k) + a.val) % Semantics.uintBound) hw
  have := m.le_sum s k; have := bounds s (m.cell k); have := PrimTy.uint_nonneg a
  have := word_bounds v; unfold equals at hi
  rw [readRoot (p := m.cell k) ne hs] at h; rw [h, Int.emod_eq_of_lt (by omega) (by omega)]
end General

/-! ## The contract -/
abbrev balances : MapSlot ERC20Capped := ⟨"_balances", rfl⟩
abbrev supply : SRef ERC20Capped (.prim .uint) := .ofRoot "_totalSupply" rfl
abbrev cap : SRef ERC20Capped (.prim .uint) := .ofRoot "_cap" rfl
/-- `sum(_balances) == _totalSupply`: the library's `conserved` at this contract's names. -/
abbrev Conserved : Storage ERC20Capped → Prop := equals balances supply
/-- `_totalSupply <= _cap`. -/
abbrev BelowCap (s : Storage ERC20Capped) : Prop := readWord s supply ≤ readWord s cap

/-- What any successful `_mint(k, a)` does to the storage, with no invariant assumed. -/
structure Minted (k a : Word) (s u : Storage ERC20Capped) : Prop where
  account : k.val ≠ 0
  capped : readWord s supply + a.val ≤ readWord s cap
  writes : ∃ (v w : Word) (t : Storage ERC20Capped), v.val = readWord s supply + a.val ∧
    s.save supply (.prim v) = some t ∧
    compoundT .addW .uint (readWord t (balances.cell k)) a.val = some w ∧
    t.save (balances.cell k) (.prim w) = some u

abbrev account (σ : State ERC20Capped [.old, .val .uint, .val .uint]) : Word :=
  TEnv.get (.there (.there .here)) σ.env
abbrev amount (σ : State ERC20Capped [.old, .val .uint, .val .uint]) : Word :=
  TEnv.get (.there .here) σ.env

theorem mint_run (σ) (o) (hr : Prog.run σ sumCall[ERC20Capped]{ _mint } = .ok o) :
    Minted (account σ) (amount σ) σ.storage o.st.storage := by
  unfold Prog.run at hr; rw [Prog.runR_eq] at hr; revert o
  change After σ _ (fun t => Minted (account σ) (amount σ) σ.storage t.storage)
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply callExact; intro e he; cases he
  apply seq; apply decl; intro _
  apply seq; apply callExact; intro e he; cases he
  apply seq; apply localExact; intro c hc; apply MappingSum.done; intro _
  apply seq; apply requireTrue; intro h₁
  apply seq; apply requireTrue; intro h₂
  apply seq; apply rootOp; intro v t cv hv
  apply seq; refine wrapping (op := .addW) resolve (Or.inl rfl) ?_
  intro w u cw hw; apply MappingSum.done; intro _; apply MappingSum.done
  refine ⟨neZero h₂, ?_, v, w, t, checked cv, hv, cw, hw⟩
  exact readVal (p := cap) rfl hc ▸ sumLe (p := supply) rfl h₁

/-! ### Conservation -/
/-- No balances and no supply before the constructor runs. -/
theorem initial : Conserved (Storage.init ERC20Capped) := initialEquals balances rfl
/-- The constructor writes `_cap` only. -/
theorem constructorKeeps : Keeps Conserved sumCall[ERC20Capped]{ «constructor» } := by
  apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
  apply seq; refine invoke (I := Conserved) hi ?_ (fun _ h => MappingSum.done h)
  intro s h; apply seq; apply MappingSum.require
  apply seq; refine assignVal (l := .root "_cap" rfl) (p := cap) rfl ?_
  intro x t _ hs; apply MappingSum.done
  exact (Moved.off (k := x) (by decide) (by decide) hs).keeps h
/-- A successful constructor run from the initial storage: `sum(_balances) == _totalSupply`. -/
theorem deployed (σ) (o) (h₀ : σ.storage = Storage.init ERC20Capped)
    (hr : Prog.run σ sumCall[ERC20Capped]{ «constructor» } = .ok o) : Conserved o.st.storage :=
  constructorKeeps σ o (h₀ ▸ initial) hr
/-- `cap` writes no storage: it keeps any storage predicate. -/
theorem capKeepsAny (I : Storage ERC20Capped → Prop) : Keeps I sumCall[ERC20Capped]{ cap } := by
  apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
  apply seq; apply decl; intro _; apply seq; refine invoke (I := I) hi ?_ ?_
  · intro s h; apply seq; apply localWrite; intro _; exact MappingSum.done h
  · intro s h; apply seq; apply localWrite; intro _; exact MappingSum.done h
theorem capKeeps : Keeps Conserved sumCall[ERC20Capped]{ cap } := capKeepsAny _

namespace Minted
variable {k a : Word} {s u : Storage ERC20Capped}
/-- No invariant needed: the supply grows by exactly `a`, `_cap` and the other entries stay. -/
theorem frame (h : Minted k a s u) : readWord u supply = readWord s supply + a.val ∧
    readWord u cap = readWord s cap ∧
    ∀ j, j ≠ k → readWord u (balances.cell j) = readWord s (balances.cell j) := by
  obtain ⟨v, w, t, hv, hs, _, hu⟩ := h.writes
  have entry := Moved.entry (m := balances) (p := supply) (d := w.val - readWord t (balances.cell k))
    rfl (by decide) (by omega) hu
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [readRoot (by exact (by decide : "_balances" ≠ "_totalSupply")) hu, read_save hs, hv]
  · rw [readRoot (by exact (by decide : "_balances" ≠ "_cap")) hu,
      readRoot (by exact (by decide : "_totalSupply" ≠ "_cap")) hs]
  · rw [entry.others j hj, readRoot (by exact (by decide : "_totalSupply" ≠ "_balances")) hs]
/-- The supply ends at most `_cap`, whatever the entry storage. -/
theorem belowCap (h : Minted k a s u) : BelowCap u := by
  unfold BelowCap; rw [h.frame.1, h.frame.2.1]; exact h.capped
/-- Under `Conserved` the unchecked addition is the exact one. -/
theorem credit (h : Minted k a s u) (hi : Conserved s) :
    readWord u (balances.cell k) = readWord s (balances.cell k) + a.val := by
  obtain ⟨v, w, t, hv, hs, hw, hu⟩ := h.writes
  rw [read_save hu]; exact creditExact (by decide) hi hv hs hw
theorem conserved (h : Minted k a s u) (hi : Conserved s) : Conserved u := by
  have e := h.credit hi
  obtain ⟨v, w, t, hv, hs, hw, hu⟩ := h.writes
  rw [read_save hu] at e
  refine ((Moved.supply (k := k) (by decide) hv hs).trans (.entry rfl (by decide) ?_ hu)
    (Int.add_left_neg _)).keeps hi
  rw [e, readRoot (by exact (by decide : "_totalSupply" ≠ "_balances")) hs]
end Minted

/-- `_mint` keeps `sum(_balances) == _totalSupply`. -/
theorem mintKeeps : Keeps Conserved sumCall[ERC20Capped]{ _mint } := fun σ o hi hr =>
  (mint_run σ o hr).conserved hi

/-! ### The exact credit -/
/-- **The unchecked credit does not wrap**: the old balance is at most the old supply, and
that plus the amount is a word, so the third `ensures` of the port (`balance > MAX - amount`)
is never the case that applies. `Conserved` is a hypothesis the port does not have. -/
theorem mint_no_wrap (σ) (o) (conserved : Conserved σ.storage)
    (hr : Prog.run σ sumCall[ERC20Capped]{ _mint } = .ok o) :
    readWord σ.storage (balances.cell (account σ)) ≤ readWord σ.storage supply ∧
    readWord σ.storage supply + (amount σ).val < Semantics.uintBound ∧
    ¬ readWord σ.storage (balances.cell (account σ)) >
      115792089237316195423570985008687907853269984665640564039457584007913129639935
        - (amount σ).val := by
  have h₁ := balances.le_sum σ.storage (account σ); rw [conserved] at h₁
  have h₂ := (mint_run σ o hr).capped; have h₃ := (bounds σ.storage cap).2
  refine ⟨h₁, by omega, ?_⟩; unfold Semantics.uintBound at h₃; omega
/-- **What a successful `_mint(account, amount)` does under `Conserved`**: the account and the
supply gain exactly `amount`, every other balance stays, and the supply ends at most `_cap`. -/
theorem mint_exact (σ) (o) (conserved : Conserved σ.storage)
    (hr : Prog.run σ sumCall[ERC20Capped]{ _mint } = .ok o) :
    readWord o.st.storage (balances.cell (account σ)) =
      readWord σ.storage (balances.cell (account σ)) + (amount σ).val ∧
    readWord o.st.storage supply = readWord σ.storage supply + (amount σ).val ∧
    (∀ j, j ≠ account σ →
      readWord o.st.storage (balances.cell j) = readWord σ.storage (balances.cell j)) ∧
    readWord o.st.storage supply ≤ readWord o.st.storage cap :=
  have h := mint_run σ o hr
  ⟨h.credit conserved, h.frame.1, h.frame.2.2, h.belowCap⟩

/-! ### The cap -/
/-- A successful `_mint` ends with the supply at most `_cap`, from any entry storage. -/
theorem mint_belowCap (σ) (o) (hr : Prog.run σ sumCall[ERC20Capped]{ _mint } = .ok o) :
    BelowCap o.st.storage := (mint_run σ o hr).belowCap
theorem mintKeepsCap : Keeps BelowCap sumCall[ERC20Capped]{ _mint } := fun σ o _ hr =>
  mint_belowCap σ o hr
/-- With both invariants every balance is at most `_cap`. -/
theorem balance_le_cap {s : Storage ERC20Capped} (conserved : Conserved s) (below : BelowCap s)
    (k : Word) : readWord s (balances.cell k) ≤ readWord s cap := by
  have h := balances.le_sum s k; rw [conserved] at h; exact Int.le_trans h below
/-- After a successful `_mint` from a `Conserved` storage every balance is at most `_cap`. -/
theorem mint_balances_le_cap (σ) (o) (conserved : Conserved σ.storage)
    (hr : Prog.run σ sumCall[ERC20Capped]{ _mint } = .ok o) (k : Word) :
    readWord o.st.storage (balances.cell k) ≤ readWord o.st.storage cap :=
  balance_le_cap (mintKeeps σ o conserved hr) (mint_belowCap σ o hr) k

/-! ## Control: `Conserved` is needed -/
namespace Control
/-- `_cap = 1`, `_balances[1] = 2^256 - 1`, and a supply of `0` that does not count it. -/
def store : Storage ERC20Capped :=
  (((Storage.init ERC20Capped).save cap (.prim ⟨1, by decide⟩)).bind
    (·.save (balances.cell ⟨1, by decide⟩) (.prim ⟨2^256 - 1, by decide +kernel⟩))).getD (Storage.init _)
/-- `_mint(1, 1)` from `s`. -/
def entry (s : Storage ERC20Capped) : State ERC20Capped [.old, .val .uint, .val .uint] :=
  { storage := s, H := [], heap := Heap.empty,
    env := (s, (⟨1, by decide⟩, (⟨1, by decide⟩, ()))) }
theorem store_reads : readWord store (balances.cell ⟨1, by decide⟩) = 2^256 - 1 ∧
    readWord store supply = 0 ∧ BelowCap store := by decide +kernel
theorem not_conserved : ¬ Conserved store := fun h => by
  have := balances.le_sum store ⟨1, by decide⟩
  rw [h, store_reads.1, store_reads.2.1] at this; omega
/-- `_mint(1, 1)` succeeds from `store` and wraps the balance from `2^256 - 1` to `0`. -/
theorem mint_wraps : ∃ o, Prog.run (entry store) sumCall[ERC20Capped]{ _mint } = .ok o ∧
    readWord o.st.storage (balances.cell ⟨1, by decide⟩) = 0 := by
  have h : (match Prog.run (entry store) sumCall[ERC20Capped]{ _mint } with
    | .ok o => decide (readWord o.st.storage (balances.cell ⟨1, by decide⟩) = 0)
    | .error _ => false) = true := by decide +kernel
  split at h
  · rename_i o e; exact ⟨o, e, of_decide_eq_true h⟩
  · cases h
/-- The exact credit of `mint_exact` is false without its hypothesis. -/
theorem hypothesis_needed : ¬ ∀ (σ) (o), Prog.run σ sumCall[ERC20Capped]{ _mint } = .ok o →
    readWord o.st.storage (balances.cell (account σ)) =
      readWord σ.storage (balances.cell (account σ)) + (amount σ).val := fun h => by
  obtain ⟨o, hr, h₀⟩ := mint_wraps
  have := h _ o hr
  change readWord o.st.storage (balances.cell ⟨1, by decide⟩) =
    readWord store (balances.cell ⟨1, by decide⟩) + 1 at this
  rw [h₀, store_reads.1] at this; omega
/-- Not vacuous: the constructor and then `_mint(1, 1)` succeed from the initial storage. -/
example : (match Prog.run ((State.init ERC20Capped).push (t := .val .uint) ⟨5, by decide⟩)
      sumCall[ERC20Capped]{ «constructor» } with
    | .ok o => (Prog.run (entry o.st.storage) sumCall[ERC20Capped]{ _mint }).isOk
    | .error _ => false) = true := by decide +kernel
end Control

/-- info: 'Solidity.Examples.SumInvariants.Capped.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms initial
/-- info: 'Solidity.Examples.SumInvariants.Capped.deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deployed
/-- info: 'Solidity.Examples.SumInvariants.Capped.constructorKeeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constructorKeeps
/-- info: 'Solidity.Examples.SumInvariants.Capped.capKeeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms capKeeps
/-- info: 'Solidity.Examples.SumInvariants.Capped.mintKeeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mintKeeps
/-- info: 'Solidity.Examples.SumInvariants.Capped.creditExact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms creditExact
/-- info: 'Solidity.Examples.SumInvariants.Capped.mint_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_no_wrap
/-- info: 'Solidity.Examples.SumInvariants.Capped.mint_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_exact
/-- info: 'Solidity.Examples.SumInvariants.Capped.mintKeepsCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mintKeepsCap
/-- info: 'Solidity.Examples.SumInvariants.Capped.mint_balances_le_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_balances_le_cap
/-- info: 'Solidity.Examples.SumInvariants.Capped.Control.not_conserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Control.not_conserved
/-- info: 'Solidity.Examples.SumInvariants.Capped.Control.hypothesis_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Control.hypothesis_needed

end Solidity.Examples.SumInvariants.Capped
