import Solidity.Examples.Benchmark.Tokens.ERC20Pausable
import Solidity.Examples.SumInvariants.ERC721Ownership
import Solidity.Examples.SumInvariants.HardhatToken
import Solidity.Examples.SumInvariants.PaymentSplitter

/-!
# ERC20Pausable: transfers keep `sum(_balances)`, and nothing moves while paused

The contract is `Benchmark/Tokens/ERC20Pausable.lean`, unchanged. The port has no supply variable
(mint and burn are omitted), so instead of `sum == totalSupply` the invariant is conservation of
the sum: `Total n`, `sum(_balances) == n`, is kept for every word `n`. The constructor ends with
sum zero when it starts from the initial storage.

That `n` is a word matters. The credit of `_transfer` is unchecked, and a typed store may hold more
than `2 ** 256 - 1` in all; `sum_not_conserved` is a transfer from such a store that changes the
sum. `transfer_conserves` says exactly when a successful transfer conserves it.

All facts are about committed (`.ok`) runs. `Unguarded` is the control: a transfer without the
pause check conserves the sum too, but moves a balance while paused.
-/
namespace Solidity.Examples.SumInvariants.Pausable
open MappingSum Operations
open Accounting (checked)
open Burnable (steps enter declValue read_value requireGe assignSubW root_frame)
open Capped (requireTrue localExact)
open ERC721Ownership (read_key)
open HardhatToken (pair_le_sum)
open PaymentSplitter (assignValue)
open Solidity.Examples.Benchmark.Tokens.ERC20Pausable
attribute [local irreducible] bsum

section General
variable {C : Contract} {Γ : Ctx} {σ : State C Γ} {m : MapSlot C} {s t u : Storage C}
  {a v w x y : Word}

/-- What the guarded debit and unchecked credit of a transfer do to `m`; `x = y` is allowed. -/
structure Sent (m : MapSlot C) (x y a : Word) (s u : Storage C) : Prop where
  covered : a.val ≤ readWord s (m.cell x)
  writes : ∃ (v w : Word) (t : Storage C), v.val = readWord s (m.cell x) - a.val ∧
    s.save (m.cell x) (.prim v) = some t ∧
    w.val = (readWord t (m.cell y) + a.val) % Semantics.uintBound ∧
    t.save (m.cell y) (.prim w) = some u

/-- The two writes as the compiled body leaves them. -/
theorem Sent.of_writes (hc : a.val ≤ readWord s (m.cell x))
    (hv : v.val = (readWord s (m.cell x) - a.val) % Semantics.uintBound)
    (hs : s.save (m.cell x) (.prim v) = some t)
    (hw : compoundT .addW .uint (readWord t (m.cell y)) a.val = some w)
    (hu : t.save (m.cell y) (.prim w) = some u) : Sent m x y a s u := by
  refine ⟨hc, v, w, t, ?_, hs, checked hw, hu⟩
  have := bounds s (m.cell x); have := PrimTy.uint_nonneg a
  rw [hv, Int.emod_eq_of_lt (by omega) (by omega)]

/-- **When a transfer conserves the sum**: exactly for a self-transfer or a credit that fits. -/
theorem Sent.sum_iff (h : Sent m x y a s u) :
    m.sum u = m.sum s ↔ x = y ∨ readWord s (m.cell y) + a.val < Semantics.uintBound := by
  obtain ⟨hc, v, w, t, hv, hs, hw, hu⟩ := h
  have h₁ := m.sum_save _ _ _ _ hs; have h₂ := m.sum_save _ _ _ _ hu
  have h₃ := bounds t (m.cell y); have h₄ := PrimTy.uint_nonneg a; have h₅ := bounds s (m.cell x)
  have h₆ := word_bounds w
  have fits : m.sum u = m.sum s ↔ readWord t (m.cell y) + a.val < Semantics.uintBound := by
    constructor
    · intro e; omega
    · intro e; rw [Int.emod_eq_of_lt (by omega) e] at hw; omega
  rw [fits]
  by_cases e : x = y
  · subst e; rw [read_save hs, hv]; exact ⟨fun _ => .inl rfl, fun _ => by omega⟩
  · rw [read_key e hs]; exact ⟨.inr, fun h => h.resolve_left e⟩

/-- A transfer conserves a sum that is a word: the credit then fits (`le_sum`). -/
theorem Sent.sum (h : Sent m x y a s u) (hb : m.sum s < Semantics.uintBound) :
    m.sum u = m.sum s := by
  refine h.sum_iff.mpr ?_
  by_cases e : x = y
  · exact .inl e
  · have := pair_le_sum m s e; have := h.covered; exact .inr (by omega)

/-- What a successful read of a state variable says of the storage. -/
theorem read_find {q : PrimTy} {l : Loc C Γ (.prim q)} {p : SRef C (.prim q)} {b : q.Denote}
    (hl : l.resolveT σ = .ok p) (h : (Val.read l).evalT σ = .ok b) :
    σ.storage.find p = some (.prim b) := by
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h; rw [hl] at hr; cases hr
  obtain ⟨z, hz, h⟩ := tbind_ok_inv h; cases h; rw [TRes.ofOpt_ok hz]; cases z; rfl
end General

/-- `_balances`. -/
abbrev bal : MapSlot ERC20Pausable := ⟨"_balances", rfl⟩
/-- `_paused`. -/
abbrev flag : SRef ERC20Pausable (.prim .bool) := .ofRoot "_paused" rfl
/-- `_paused == b`. -/
abbrev Flag (b : Bool) (s : Storage ERC20Pausable) : Prop := s.find flag = some (.prim b)
/-- `sum(_balances) == n`. The port has no supply variable to compare the sum with. -/
abbrev Total (n : Word) (s : Storage ERC20Pausable) : Prop := bal.sum s = n.val

theorem Flag.not {s : Storage ERC20Pausable} (h : Flag true s) : ¬ Flag false s := fun g => by
  have e := h.symm.trans g; cases e

/-- The last parameter. The compiled call reads its arguments from the caller's locals: the
pre-state name `old`, then the parameters, last one first. -/
abbrev amount {C : Contract} {Γ : Ctx} (σ : State C (.old :: .val .uint :: Γ)) : Word :=
  TEnv.get (.there .here) σ.env
/-- The parameter `to` of `_transfer` and `transfer`. -/
abbrev recipient {C : Contract} {Γ : Ctx} (σ : State C (.old :: .val .uint :: .val .uint :: Γ)) :
    Word := TEnv.get (.there (.there .here)) σ.env
/-- The parameter `holder` of `_transfer`. -/
abbrev holder (σ : State ERC20Pausable [.old, .val .uint, .val .uint, .val .uint]) : Word :=
  TEnv.get (.there (.there (.there .here))) σ.env

/-! ## What each successful run does, from any typed store -/

/-- `require(paused() == want)`, as `require(!paused())` or `require(paused())`: past it the flag
of the entered state `τ` is known. -/
local macro "guard " τ:ident h:ident want:term : tactic => `(tactic|
  (apply seq; apply decl; intro _
   apply seq; refine enter fun e he ρ hρ => ?_; cases he
   apply seq; refine localExact fun b hb => ?_
   have $h := read_find (p := flag) rfl hb
   subst hρ
   apply MappingSum.done; intro _
   apply seq; refine requireTrue fun hn => ?_
   have $h : Flag $want ($τ).storage := by
     cases b <;> first | exact $h | cases hn
   apply MappingSum.done))

/-- The part of `_transfer` after its guards, on the balances `m`. -/
local macro "move " m:ident u:ident h:ident : tactic => `(tactic|
  (apply seq; refine declValue fun b hb => ?_
   have hb := read_value (p := MapSlot.cell $m _) resolve hb
   apply seq; refine requireGe fun hc => ?_
   apply seq; refine assignSubW resolve fun v t hv hs => ?_
   apply seq; refine wrapping (op := .addW) resolve (Or.inl rfl) fun w $u hw hu => ?_
   apply MappingSum.done
   have $h := Sent.of_writes (m := $m) (hb ▸ hc) (hb ▸ hv) hs hw hu))

/-- Read the compiled program step by step. -/
local macro "open_run " hr:ident q:term : tactic => `(tactic|
  (refine steps (Q := $q) ?_ $hr
   simp only [Prog.runC, Stmt.runC]))

/-- The constructor only clears the flag. -/
theorem constructor_run {σ : State ERC20Pausable []} {o}
    (hr : Prog.run σ sumCall[ERC20Pausable]{ constructor } = .ok o) :
    σ.storage.save flag (.prim false) = some o.st.storage := by
  open_run hr fun u => σ.storage.save flag (.prim false) = some u.storage
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; refine assignValue (r := flag) rfl fun b t hb hs => ?_; cases hb
  apply MappingSum.done; intro _; apply MappingSum.done; subst hτ; exact hs

/-- `paused` writes nothing. -/
theorem paused_run {σ : State ERC20Pausable [.old]} {o}
    (hr : Prog.run σ sumCall[ERC20Pausable]{ paused } = .ok o) : o.st.storage = σ.storage := by
  open_run hr fun u => u.storage = σ.storage
  apply seq; apply decl; intro _
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; apply localWrite; intro _; apply MappingSum.done; intro _
  apply seq; apply localWrite; intro _; apply MappingSum.done; subst hτ; rfl

/-- `_requireNotPaused` returns only while not paused, and writes nothing. -/
theorem requireNotPaused_run {σ : State ERC20Pausable [.old]} {o}
    (hr : Prog.run σ sumCall[ERC20Pausable]{ _requireNotPaused } = .ok o) :
    Flag false σ.storage ∧ o.st.storage = σ.storage := by
  open_run hr fun u => Flag false σ.storage ∧ u.storage = σ.storage
  apply seq; refine enter fun e he τ hτ => ?_; cases he; guard τ h false
  intro _; apply MappingSum.done; subst hτ; exact ⟨h, rfl⟩

/-- `_requirePaused` returns only while paused, and writes nothing. -/
theorem requirePaused_run {σ : State ERC20Pausable [.old]} {o}
    (hr : Prog.run σ sumCall[ERC20Pausable]{ _requirePaused } = .ok o) :
    Flag true σ.storage ∧ o.st.storage = σ.storage := by
  open_run hr fun u => Flag true σ.storage ∧ u.storage = σ.storage
  apply seq; refine enter fun e he τ hτ => ?_; cases he; guard τ h true
  intro _; apply MappingSum.done; subst hτ; exact ⟨h, rfl⟩

/-- `_pause` returns only while not paused, and its one write sets the flag. -/
theorem pause_run {σ : State ERC20Pausable [.old]} {o}
    (hr : Prog.run σ sumCall[ERC20Pausable]{ _pause } = .ok o) :
    Flag false σ.storage ∧ σ.storage.save flag (.prim true) = some o.st.storage := by
  open_run hr fun u => Flag false σ.storage ∧ σ.storage.save flag (.prim true) = some u.storage
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; refine enter fun e he π hπ => ?_; cases he; guard π h false
  intro _; apply seq; refine assignValue (r := flag) rfl fun b t hb hs => ?_; cases hb
  apply MappingSum.done; intro _; apply MappingSum.done; subst hπ hτ; exact ⟨h, hs⟩

/-- `_unpause` returns only while paused, and its one write clears the flag. -/
theorem unpause_run {σ : State ERC20Pausable [.old]} {o}
    (hr : Prog.run σ sumCall[ERC20Pausable]{ _unpause } = .ok o) :
    Flag true σ.storage ∧ σ.storage.save flag (.prim false) = some o.st.storage := by
  open_run hr fun u => Flag true σ.storage ∧ σ.storage.save flag (.prim false) = some u.storage
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; refine enter fun e he π hπ => ?_; cases he; guard π h true
  intro _; apply seq; refine assignValue (r := flag) rfl fun b t hb hs => ?_; cases hb
  apply MappingSum.done; intro _; apply MappingSum.done; subst hπ hτ; exact ⟨h, hs⟩

/-- The hook returns only while not paused, and writes nothing. -/
theorem hook_run {σ : State ERC20Pausable [.old, .val .uint, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[ERC20Pausable]{ _beforeTokenTransfer } = .ok o) :
    Flag false σ.storage ∧ o.st.storage = σ.storage := by
  open_run hr fun u => Flag false σ.storage ∧ u.storage = σ.storage
  apply seq; refine enter fun e he τ hτ => ?_; cases he; guard τ h false
  intro _; apply MappingSum.done; subst hτ; exact ⟨h, rfl⟩

/-- `_transfer(holder, to, amount)` returns only while not paused, with the effect `Sent`. -/
theorem transferCore_run {σ : State ERC20Pausable [.old, .val .uint, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[ERC20Pausable]{ _transfer } = .ok o) : Flag false σ.storage ∧
      Sent bal (holder σ) (recipient σ) (amount σ) σ.storage o.st.storage := by
  open_run hr fun u => Flag false σ.storage ∧ Sent bal _ _ _ σ.storage u.storage
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; apply MappingSum.require; apply seq; apply MappingSum.require
  apply seq; refine enter fun e he π hπ => ?_; cases he; guard π hf false
  intro _; move bal u h
  intro _; apply MappingSum.done; subst hπ hτ; exact ⟨hf, h⟩

/-- `transfer(to, amount)` is `_transfer` from the caller. -/
theorem transfer_run {σ : State ERC20Pausable [.old, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[ERC20Pausable]{ transfer } = .ok o) : Flag false σ.storage ∧
      Sent bal σ.tx.msgSender (recipient σ) (amount σ) σ.storage o.st.storage := by
  open_run hr fun u => Flag false σ.storage ∧ Sent bal _ _ _ σ.storage u.storage
  apply seq; apply decl; intro _
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; refine declValue fun c hc => ?_; cases hc
  apply seq; refine enter fun e he π hπ => ?_; cases he
  apply seq; apply MappingSum.require; apply seq; apply MappingSum.require
  apply seq; refine enter fun e he κ hκ => ?_; cases he; guard κ hf false
  intro _; move bal u h
  have hf : Flag false τ.storage := by subst hκ hπ; exact hf
  have h : Sent bal π.env.2.2.1 π.env.2.1 π.env.1 π.storage u := by subst hκ; exact h
  have h : Sent bal τ.tx.msgSender τ.env.2.2.1 τ.env.2.1 τ.storage u := by subst hπ; exact h
  intro _; apply seq; apply localWrite; intro _; apply MappingSum.done
  intro _; apply seq; apply localWrite; intro _; apply MappingSum.done
  subst hτ; exact ⟨hf, h⟩

/-! ## The pause switch frames the balances -/

/-- Every balance and the sum of all balances are the same in two storages. -/
def Framed (s t : Storage ERC20Pausable) : Prop :=
  (∀ k, readWord t (bal.cell k) = readWord s (bal.cell k)) ∧ bal.sum t = bal.sum s

theorem Framed.of_eq {s t : Storage ERC20Pausable} (h : t = s) : Framed s t := by
  subst h; exact ⟨fun _ => rfl, rfl⟩
/-- A write of the flag. -/
theorem Framed.switch {s t : Storage ERC20Pausable} {b : SVal (.prim .bool)}
    (hs : s.save flag b = some t) : Framed s t :=
  ⟨fun _ => root_frame (by exact (by decide : "_paused" ≠ "_balances")) hs,
    bal.frame (by exact (by decide : "_paused" ≠ "_balances")) hs⟩

/-- **`_pause` changes no balance and not their sum**, from any typed store. The port has no supply
variable; `_balances` and `_paused` are all its state. -/
theorem pause_frames {σ : State ERC20Pausable [.old]} {o}
    (hr : Prog.run σ sumCall[ERC20Pausable]{ _pause } = .ok o) :
    Framed σ.storage o.st.storage := .switch (pause_run hr).2
/-- **`_unpause` changes no balance and not their sum**, from any typed store. -/
theorem unpause_frames {σ : State ERC20Pausable [.old]} {o}
    (hr : Prog.run σ sumCall[ERC20Pausable]{ _unpause } = .ok o) :
    Framed σ.storage o.st.storage := .switch (unpause_run hr).2

/-! ## Conservation of the sum -/

/-- After a successful constructor run from the initial storage the sum is zero and the token is
not paused. -/
theorem deployed {σ : State ERC20Pausable []} {o} (h₀ : σ.storage = Storage.init ERC20Pausable)
    (hr : Prog.run σ sumCall[ERC20Pausable]{ constructor } = .ok o) :
    Total ⟨0, by decide⟩ o.st.storage ∧ Flag false o.st.storage := by
  have hs := constructor_run hr
  exact ⟨by rw [Total, (Framed.switch hs).2, h₀]; exact bal.initial, Storage.find_save_same hs⟩

/-- A framed run keeps the total. -/
theorem Framed.keeps {n : Word} {s t : Storage ERC20Pausable} (h : Framed s t) (hi : Total n s) :
    Total n t := h.2.trans hi
/-- A transfer keeps the total, for a self-transfer as for two distinct accounts. -/
theorem Sent.keeps {n x y a : Word} {s t : Storage ERC20Pausable} (h : Sent bal x y a s t)
    (hi : Total n s) : Total n t :=
  (h.sum (hi ▸ (word_bounds n).2)).trans hi

/-- **Every function of the port keeps `sum(_balances) == n`** whenever it returns, for every word
`n`, all arguments and all callers, equal or different addresses. -/
theorem functions_keep (n : Word) :
    Keeps (Total n) sumCall[ERC20Pausable]{ constructor } ∧
    Keeps (Total n) sumCall[ERC20Pausable]{ paused } ∧
    Keeps (Total n) sumCall[ERC20Pausable]{ _requireNotPaused } ∧
    Keeps (Total n) sumCall[ERC20Pausable]{ _requirePaused } ∧
    Keeps (Total n) sumCall[ERC20Pausable]{ _pause } ∧
    Keeps (Total n) sumCall[ERC20Pausable]{ _unpause } ∧
    Keeps (Total n) sumCall[ERC20Pausable]{ _beforeTokenTransfer } ∧
    Keeps (Total n) sumCall[ERC20Pausable]{ _transfer } ∧
    Keeps (Total n) sumCall[ERC20Pausable]{ transfer } :=
  ⟨fun _ _ hi hr => (Framed.switch (constructor_run hr)).keeps hi,
    fun _ _ hi hr => (Framed.of_eq (paused_run hr)).keeps hi,
    fun _ _ hi hr => (Framed.of_eq (requireNotPaused_run hr).2).keeps hi,
    fun _ _ hi hr => (Framed.of_eq (requirePaused_run hr).2).keeps hi,
    fun _ _ hi hr => (pause_frames hr).keeps hi,
    fun _ _ hi hr => (unpause_frames hr).keeps hi,
    fun _ _ hi hr => (Framed.of_eq (hook_run hr).2).keeps hi,
    fun _ _ hi hr => (transferCore_run hr).2.keeps hi,
    fun _ _ hi hr => (transfer_run hr).2.keeps hi⟩

/-- When a successful `transfer`, from any typed store, conserves the sum: exactly for a
self-transfer or a credit that fits in a word. -/
theorem transfer_conserves {σ : State ERC20Pausable [.old, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[ERC20Pausable]{ transfer } = .ok o) :
    bal.sum o.st.storage = bal.sum σ.storage ↔ σ.tx.msgSender = recipient σ ∨
      readWord σ.storage (bal.cell (recipient σ)) + (amount σ).val < Semantics.uintBound :=
  (transfer_run hr).2.sum_iff

/-! ## While paused -/

/-- A run from a paused storage that returns changes no balance, nor the sum. -/
def Frozen {Γ Δ : Ctx} (P : Prog ERC20Pausable Γ Δ) : Prop :=
  ∀ (σ : State ERC20Pausable Γ) (o : Out ERC20Pausable σ.H Δ), Flag true σ.storage →
    Prog.run σ P = .ok o → Framed σ.storage o.st.storage

/-- **While the token is paused no function that returns changes any balance.** No bound on the
sum is assumed. The five guarded functions do not return at all (`paused_stops`). -/
theorem paused_frozen :
    Frozen sumCall[ERC20Pausable]{ constructor } ∧
    Frozen sumCall[ERC20Pausable]{ paused } ∧
    Frozen sumCall[ERC20Pausable]{ _requireNotPaused } ∧
    Frozen sumCall[ERC20Pausable]{ _requirePaused } ∧
    Frozen sumCall[ERC20Pausable]{ _pause } ∧
    Frozen sumCall[ERC20Pausable]{ _unpause } ∧
    Frozen sumCall[ERC20Pausable]{ _beforeTokenTransfer } ∧
    Frozen sumCall[ERC20Pausable]{ _transfer } ∧
    Frozen sumCall[ERC20Pausable]{ transfer } :=
  ⟨fun _ _ _ hr => .switch (constructor_run hr), fun _ _ _ hr => .of_eq (paused_run hr),
    fun _ _ _ hr => .of_eq (requireNotPaused_run hr).2,
    fun _ _ _ hr => .of_eq (requirePaused_run hr).2, fun _ _ _ hr => pause_frames hr,
    fun _ _ _ hr => unpause_frames hr, fun _ _ _ hr => .of_eq (hook_run hr).2,
    fun _ _ hp hr => (hp.not (transferCore_run hr).1).elim,
    fun _ _ hp hr => (hp.not (transfer_run hr).1).elim⟩

/-- `P` does not return from a paused storage. -/
def Stopped {Γ Δ : Ctx} (P : Prog ERC20Pausable Γ Δ) : Prop :=
  ∀ (σ : State ERC20Pausable Γ) (o : Out ERC20Pausable σ.H Δ), Flag true σ.storage →
    Prog.run σ P ≠ .ok o
/-- While paused, the functions guarded by `!paused()` do not return. -/
theorem paused_stops :
    Stopped sumCall[ERC20Pausable]{ _requireNotPaused } ∧
    Stopped sumCall[ERC20Pausable]{ _pause } ∧
    Stopped sumCall[ERC20Pausable]{ _beforeTokenTransfer } ∧
    Stopped sumCall[ERC20Pausable]{ _transfer } ∧
    Stopped sumCall[ERC20Pausable]{ transfer } :=
  ⟨fun _ _ hp hr => hp.not (requireNotPaused_run hr).1, fun _ _ hp hr => hp.not (pause_run hr).1,
    fun _ _ hp hr => hp.not (hook_run hr).1, fun _ _ hp hr => hp.not (transferCore_run hr).1,
    fun _ _ hp hr => hp.not (transfer_run hr).1⟩

/-! ## Controls -/
namespace Control

/-- The port's storage and transfer without the hook that checks the flag. -/
def Unguarded : Contract := contract!{
  bool _paused;
  mapping(address => uint) _balances;
  function _transfer(address holder, address to, uint amount) {
    require(holder != address(0));
    require(to != address(0));
    uint fromBalance = _balances[holder];
    require(fromBalance >= amount);
    unchecked {
      _balances[holder] = fromBalance - amount;
      _balances[to] += amount;
    }
  }
  ensures \old(_balances[msg.sender]) >= amount;
  function transfer(address to, uint amount) returns (bool) {
    address owner = msg.sender;
    _transfer(owner, to, amount);
    return true;
  }
}
abbrev ubal : MapSlot Unguarded := ⟨"_balances", rfl⟩
abbrev uflag : SRef Unguarded (.prim .bool) := .ofRoot "_paused" rfl

/-- The unguarded transfer has the same effect on the balances, whatever the flag. -/
theorem unguarded_run {σ : State Unguarded [.old, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[Unguarded]{ transfer } = .ok o) :
    Sent ubal σ.tx.msgSender (recipient σ) (amount σ) σ.storage o.st.storage := by
  open_run hr fun u => Sent ubal _ _ _ σ.storage u.storage
  apply seq; apply decl; intro _
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; refine declValue fun c hc => ?_; cases hc
  apply seq; refine enter fun e he π hπ => ?_; cases he
  apply seq; apply MappingSum.require; apply seq; apply MappingSum.require
  move ubal u h
  intro _; apply seq; apply localWrite; intro _; apply MappingSum.done
  intro _; apply seq; apply localWrite; intro _; apply MappingSum.done
  subst hπ hτ; exact h

private def one : Word := ⟨1, by decide⟩
private def two : Word := ⟨2, by decide⟩
private def top : Word := ⟨2 ^ 256 - 1, by decide +kernel⟩
/-- Account 1 calls `transfer(2, 1)` on the storage `s`. -/
private def start {C : Contract} (s : Storage C) : State C [.old, .val .uint, .val .uint] :=
  { State.init C with
    storage := s, env := (s, one, two, ()), tx := { (State.init C).tx with msgSender := one } }
private theorem saved {α : Type} {x : Option α} (d : α) (h : x.isSome = true) :
    x = some (x.getD d) := by cases x; cases h; rfl
private theorem ran {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {P : Prog C Γ Δ}
    (h : (Prog.run σ P).toBool = true) : ∃ o, Prog.run σ P = .ok o := by
  revert h; cases Prog.run σ P with
  | ok o => exact fun _ => ⟨o, rfl⟩
  | error => intro h; cases h

/-- `_paused == true` and nothing else written. -/
private def halted : Storage Unguarded :=
  ((Storage.init Unguarded).save uflag (.prim true)).getD (Storage.init Unguarded)
/-- `_paused == true` and `_balances[1] == 1`. -/
private def held : Storage Unguarded := (halted.save (ubal.cell one) (.prim one)).getD halted

/-- **Without the check a balance moves while paused, and the sum does not see it**: from a paused
storage whose sum is one, account 1 sends its one token to account 2. Conservation of the sum
alone therefore does not give `paused_frozen`. -/
theorem unguarded_moves : ∃ (σ : State Unguarded [.old, .val .uint, .val .uint]) (o : _),
    σ.storage.find uflag = some (.prim true) ∧
    Prog.run σ sumCall[Unguarded]{ transfer } = .ok o ∧
    readWord σ.storage (ubal.cell σ.tx.msgSender) = 1 ∧
    readWord o.st.storage (ubal.cell σ.tx.msgSender) = 0 ∧
    ubal.sum σ.storage = 1 ∧ ubal.sum o.st.storage = 1 := by
  obtain ⟨o, hr⟩ := ran (σ := start held) (P := sumCall[Unguarded]{ transfer }) (by decide +kernel)
  have h₁ : (Storage.init Unguarded).save uflag (.prim true) = some halted :=
    saved _ (by decide +kernel)
  have h₂ : halted.save (ubal.cell one) (.prim one) = some held := saved _ (by decide +kernel)
  have hb : readWord held (ubal.cell one) = 1 := read_save h₂
  have hf : held.find uflag = some (.prim true) := by
    refine (Storage.find_save_frame ?_ h₂).trans (Storage.find_save_same h₁)
    rw [SRef.labels_eq, SRef.labels_eq]; rfl
  have hz : readWord halted (ubal.cell one) = 0 := by decide +kernel
  have hs : ubal.sum held = 1 := by
    rw [ubal.sum_save _ _ _ _ h₂, hz,
      ubal.frame (by exact (by decide : "_paused" ≠ "_balances")) h₁, ubal.initial]; rfl
  have h := unguarded_run hr
  refine ⟨start held, o, hf, hr, hb, ?_, hs, (h.sum ?_).trans hs⟩
  · obtain ⟨_, v, w, t, hv, ht, _, hu⟩ := h
    change v.val = readWord held (ubal.cell one) - 1 at hv
    change readWord o.st.storage (ubal.cell one) = 0
    rw [read_key (k := two) (j := one) (by decide) hu, read_save (p := ubal.cell one) ht, hv, hb]
    rfl
  · change ubal.sum held < _; rw [hs]; decide

/-- `_balances[1] == 1`, nothing else written. -/
private def small : Storage ERC20Pausable :=
  ((Storage.init ERC20Pausable).save (bal.cell one) (.prim one)).getD (Storage.init ERC20Pausable)
/-- `_balances[1] == 1` and `_balances[2] == 2 ** 256 - 1`: the sum is not a word. -/
private def overfull : Storage ERC20Pausable := (small.save (bal.cell two) (.prim top)).getD small

/-- The bound on the sum is needed: from a typed store whose balances sum to `2 ** 256`, a
transfer of the port returns, wraps the credit and does not conserve the sum. -/
theorem sum_not_conserved : ∃ (σ : State ERC20Pausable [.old, .val .uint, .val .uint]) (o : _),
    Prog.run σ sumCall[ERC20Pausable]{ transfer } = .ok o ∧
    bal.sum σ.storage = Semantics.uintBound ∧ bal.sum o.st.storage ≠ bal.sum σ.storage := by
  obtain ⟨o, hr⟩ := ran (σ := start overfull) (P := sumCall[ERC20Pausable]{ transfer })
    (by decide +kernel)
  have h₁ : (Storage.init ERC20Pausable).save (bal.cell one) (.prim one) = some small :=
    saved _ (by decide +kernel)
  have h₂ : small.save (bal.cell two) (.prim top) = some overfull := saved _ (by decide +kernel)
  have hz : readWord (Storage.init ERC20Pausable) (bal.cell one) = 0 := by decide +kernel
  have hy : readWord small (bal.cell two) = 0 := by decide +kernel
  refine ⟨start overfull, o, hr, ?_, fun e => ?_⟩
  · change bal.sum overfull = _
    rw [bal.sum_save _ _ _ _ h₂, hy, bal.sum_save _ _ _ _ h₁, hz, bal.initial]; decide +kernel
  · rcases (transfer_conserves hr).mp e with e | e
    · exact absurd e (by exact (by decide : one ≠ two))
    · change readWord overfull (bal.cell two) + 1 < _ at e
      rw [read_save h₂] at e; exact absurd e (by decide +kernel)

/-- Not vacuous: `transfer(2, 1)` returns from an unpaused storage with one token, and the
constructor and then `_pause` and `_unpause` return from the initial storage. -/
example : (Prog.run (start small) sumCall[ERC20Pausable]{ transfer }).toBool = true ∧
    (match Prog.run (State.init ERC20Pausable) sumCall[ERC20Pausable]{ constructor } with
    | .ok o => match Prog.run (o.st.push (t := .old) o.st.storage)
          sumCall[ERC20Pausable]{ _pause } with
      | .ok o => (Prog.run o.st sumCall[ERC20Pausable]{ _unpause }).toBool
      | .error _ => false
    | .error _ => false) = true := by decide +kernel
end Control

/-- info: 'Solidity.Examples.SumInvariants.Pausable.deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deployed
/-- info: 'Solidity.Examples.SumInvariants.Pausable.functions_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms functions_keep
/-- info: 'Solidity.Examples.SumInvariants.Pausable.transfer_conserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer_conserves
/-- info: 'Solidity.Examples.SumInvariants.Pausable.paused_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms paused_frozen
/-- info: 'Solidity.Examples.SumInvariants.Pausable.paused_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms paused_stops
/-- info: 'Solidity.Examples.SumInvariants.Pausable.pause_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pause_frames
/-- info: 'Solidity.Examples.SumInvariants.Pausable.unpause_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unpause_frames
/-- info: 'Solidity.Examples.SumInvariants.Pausable.Control.unguarded_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Control.unguarded_run
/-- info: 'Solidity.Examples.SumInvariants.Pausable.Control.unguarded_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Control.unguarded_moves
/-- info: 'Solidity.Examples.SumInvariants.Pausable.Control.sum_not_conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Control.sum_not_conserved

end Solidity.Examples.SumInvariants.Pausable
