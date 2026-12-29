import Solidity.Examples.SumInvariants.Burnable

/-!
# Two pools under one total: `sum(active) + sum(pending) == total`

A staking ledger with two mappings. `deposit` and `withdraw` change `pending` and `total`;
`activate` and `deactivate` move stake of the caller between `pending` and `active`.
`Backed` is the invariant. It holds initially (`initial`) and every function keeps it
(`deposit_keeps`, `activate_keeps`, `deactivate_keeps`, `withdraw_keeps`).

`MappingSum.equals` relates one mapping to one word, so it cannot state `Backed`. `Shift` describes
a step on two mappings and a word, and is built from the one-mapping lemmas (`MapSlot.sum_save`,
`MapSlot.frame`, `Moved.entry`). The `_run` theorems give the `Shift` of every successful call from
any typed store, with no invariant assumed. Reverted runs are not covered: `Keeps` and the theorems
here speak of `.ok` runs only. `calls_commit` runs all four functions once.

Control: `Leaky.activate` credits `active` and debits nothing. It breaks the invariant in every
successful run with a positive amount (`leaky_breaks`), and there is such a run
(`leaky_counterexample`).
-/
namespace Solidity.Examples.SumInvariants.TwoPools
open Operations Accounting MappingSum Burnable
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index

section General
variable {C : Contract} {m n : MapSlot C} {p : SRef C (.prim .uint)} {s t u : Storage C}
  {k v : Word} {a b c a' b' c' : Int}

/-- From `s` to `t` the entries `m[k]` and `n[k]` and the word at `p` change by `a`, `b` and `c`,
the sums change by the same amounts, and no other entry of `m` or `n` changes. -/
structure Shift (m n : MapSlot C) (p : SRef C (.prim .uint)) (k : Word) (a b c : Int)
    (s t : Storage C) : Prop where
  fst : readWord t (m.cell k) = readWord s (m.cell k) + a
  snd : readWord t (n.cell k) = readWord s (n.cell k) + b
  others : ∀ j, j ≠ k → readWord t (m.cell j) = readWord s (m.cell j) ∧
    readWord t (n.cell j) = readWord s (n.cell j)
  fstSum : m.sum t = m.sum s + a
  sndSum : n.sum t = n.sum s + b
  word : readWord t p = readWord s p + c

namespace Shift
/-- The two mappings play the same role. -/
theorem swap (h : Shift m n p k a b c s t) : Shift n m p k b a c s t :=
  ⟨h.snd, h.fst, fun j hj => (h.others j hj).symm, h.sndSum, h.fstSum, h.word⟩
/-- Two steps on the same account. -/
theorem trans {x y z : Int} (h : Shift m n p k a b c s t) (g : Shift m n p k a' b' c' t u)
    (hx : a + a' = x) (hy : b + b' = y) (hz : c + c' = z) : Shift m n p k x y z s u := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h; obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := g
  -- Over plain integers: the kernel must not unfold the sums.
  have add {i j l d e f : Int} (h : j = i + d) (g : l = j + e) (z : d + e = f) : l = i + f := by
    omega
  exact ⟨add h₁ g₁ hx, add h₂ g₂ hy, fun j hj => ⟨(g₃ j hj).1.trans (h₃ j hj).1,
    (g₃ j hj).2.trans (h₃ j hj).2⟩, add h₄ g₄ hx, add h₅ g₅ hy, add h₆ g₆ hz⟩
/-- A write of `m[k]`. -/
theorem entry (hn : m.name ≠ n.name) (hp : m.name ≠ p.root)
    (hv : v.val = readWord s (m.cell k) + a) (hs : s.save (m.cell k) (.prim v) = some t) :
    Shift m n p k a 0 0 s t := by
  have hf (j) : readWord t (n.cell j) = readWord s (n.cell j) := root_frame hn hs
  refine ⟨(read_save hs).trans hv, by rw [hf]; omega, fun j hj =>
    ⟨(Moved.entry (p := p) rfl (Ne.symm hp) hv hs).others j hj, hf j⟩, ?_, ?_, ?_⟩
  · rw [m.sum_save _ _ _ _ hs]; omega
  · rw [n.frame hn hs]; omega
  · rw [root_frame hp hs]; omega
/-- A write of the word at `p`. -/
theorem total (hm : p.root ≠ m.name) (hn : p.root ≠ n.name) (hv : v.val = readWord s p + c)
    (hs : s.save p (.prim v) = some t) : Shift m n p k 0 0 c s t := by
  have hf (j) : readWord t (m.cell j) = readWord s (m.cell j) := root_frame hm hs
  have hg (j) : readWord t (n.cell j) = readWord s (n.cell j) := root_frame hn hs
  refine ⟨by rw [hf]; omega, by rw [hg]; omega, fun j _ => ⟨hf j, hg j⟩, ?_, ?_,
    (read_save hs).trans hv⟩
  · rw [m.frame hm hs]; omega
  · rw [n.frame hn hs]; omega
end Shift

/-- The two sums together are the word at `p`. -/
def Joint (m n : MapSlot C) (p : SRef C (.prim .uint)) (s : Storage C) : Prop :=
  m.sum s + n.sum s = readWord s p
/-- A step keeps the joint sum exactly if the word moves by what the two entries move together. -/
theorem Shift.joint_iff (h : Shift m n p k a b c s t) (hi : Joint m n p s) :
    Joint m n p t ↔ a + b = c := by
  have := h.fstSum; have := h.sndSum; have := h.word; unfold Joint at *; omega
/-- One account's two entries together are at most the word. -/
theorem Joint.account_le (hi : Joint m n p s) (k : Word) :
    readWord s (m.cell k) + readWord s (n.cell k) ≤ readWord s p := by
  have := m.le_sum s k; have := n.le_sum s k; unfold Joint at hi; omega
/-- `Joint` holds in the initial storage. -/
theorem Joint.init (m n : MapSlot C) {r : Name} (hr : C.rootType r = some (.prim .uint)) :
    Joint m n (.ofRoot r hr) (Storage.init C) := by
  have h := equals_init m hr; have := n.initial; unfold equals at h; unfold Joint; omega
end General

/-! ## The contract -/

def TwoPools : Contract := contract!{
  mapping(address => uint) active;
  mapping(address => uint) pending;
  uint total;
  function deposit(uint v) public {
    pending[msg.sender] += v;
    total += v;
  }
  function activate(uint v) public {
    pending[msg.sender] -= v;
    active[msg.sender] += v;
  }
  function deactivate(uint v) public {
    active[msg.sender] -= v;
    pending[msg.sender] += v;
  }
  function withdraw(uint v) public {
    pending[msg.sender] -= v;
    total -= v;
  }
}
/-- `active`. -/ abbrev active : MapSlot TwoPools := ⟨"active", rfl⟩
/-- `pending`. -/ abbrev pending : MapSlot TwoPools := ⟨"pending", rfl⟩
/-- `total`. -/ abbrev total : SRef TwoPools (.prim .uint) := .ofRoot "total" rfl
/-- **The invariant**: `sum(active) + sum(pending) == total`. -/
abbrev Backed : Storage TwoPools → Prop := Joint active pending total
/-- The parameter `v`. The compiled call reads its argument from the caller's locals. -/
abbrev amount {C : Contract} (σ : State C [.val .uint]) : Word := TEnv.get .here σ.env

/-- Enter the call, take the two writes of the body and return. -/
local macro "twoWrites " hr:ident hx:ident hs:ident hy:ident ht:ident : tactic => `(tactic|
  (refine steps (Q := fun u => Shift _ _ _ _ _ _ _ _ u.storage) ?_ $hr
   simp only [Prog.runC, Stmt.runC]
   apply seq; refine enter fun e he τ hτ => ?_; cases he
   apply seq; apply mapOp; intro x s $hx $hs
   apply seq; first | apply mapOp | apply rootOp
   intro y t $hy $ht
   apply MappingSum.done; intro g; apply MappingSum.done; subst hτ))

/-! ## What each call does, from any typed store -/

/-- `deposit(v)` adds `v` to the caller's pending entry and to `total`. -/
theorem deposit_run {σ : State TwoPools [.val .uint]} {o}
    (hr : Prog.run σ sumCall[TwoPools]{ deposit } = .ok o) :
    Shift active pending total σ.tx.msgSender 0 (amount σ).val (amount σ).val
      σ.storage o.st.storage := by
  twoWrites hr hx hs hy ht
  exact (Shift.entry (by decide) (by decide) (checked hx) hs).swap.trans
    (.total (by decide) (by decide) (checked hy) ht)
    (Int.add_zero _) (Int.add_zero _) (Int.zero_add _)
/-- `activate(v)` moves `v` from the caller's pending entry to its active entry. -/
theorem activate_run {σ : State TwoPools [.val .uint]} {o}
    (hr : Prog.run σ sumCall[TwoPools]{ activate } = .ok o) :
    Shift active pending total σ.tx.msgSender (amount σ).val (-(amount σ).val) 0
      σ.storage o.st.storage := by
  twoWrites hr hx hs hy ht
  exact (Shift.entry (by decide) (by decide) ((checked hx).trans Int.sub_eq_add_neg) hs).swap.trans
    (.entry (by decide) (by decide) (checked hy) ht)
    (Int.zero_add _) (Int.add_zero _) (Int.add_zero _)
/-- `deactivate(v)` moves `v` from the caller's active entry to its pending entry. -/
theorem deactivate_run {σ : State TwoPools [.val .uint]} {o}
    (hr : Prog.run σ sumCall[TwoPools]{ deactivate } = .ok o) :
    Shift active pending total σ.tx.msgSender (-(amount σ).val) (amount σ).val 0
      σ.storage o.st.storage := by
  twoWrites hr hx hs hy ht
  exact (Shift.entry (by decide) (by decide) ((checked hx).trans Int.sub_eq_add_neg) hs).trans
    (Shift.entry (by decide) (by decide) (checked hy) ht).swap
    (Int.add_zero _) (Int.zero_add _) (Int.add_zero _)
/-- `withdraw(v)` takes `v` from the caller's pending entry and from `total`. -/
theorem withdraw_run {σ : State TwoPools [.val .uint]} {o}
    (hr : Prog.run σ sumCall[TwoPools]{ withdraw } = .ok o) :
    Shift active pending total σ.tx.msgSender 0 (-(amount σ).val) (-(amount σ).val)
      σ.storage o.st.storage := by
  twoWrites hr hx hs hy ht
  exact (Shift.entry (by decide) (by decide) ((checked hx).trans Int.sub_eq_add_neg) hs).swap.trans
    (.total (by decide) (by decide) ((checked hy).trans Int.sub_eq_add_neg) ht)
    (Int.add_zero _) (Int.add_zero _) (Int.zero_add _)

/-! ## The invariant -/

/-- The initial storage. -/
theorem initial : Backed (Storage.init TwoPools) := Joint.init active pending rfl
/-- `deposit` keeps the invariant. -/
theorem deposit_keeps : Keeps Backed sumCall[TwoPools]{ deposit } :=
  fun _ _ hi hr => ((deposit_run hr).joint_iff hi).2 (by omega)
/-- `activate` keeps the invariant. -/
theorem activate_keeps : Keeps Backed sumCall[TwoPools]{ activate } :=
  fun _ _ hi hr => ((activate_run hr).joint_iff hi).2 (by omega)
/-- `deactivate` keeps the invariant. -/
theorem deactivate_keeps : Keeps Backed sumCall[TwoPools]{ deactivate } :=
  fun _ _ hi hr => ((deactivate_run hr).joint_iff hi).2 (by omega)
/-- `withdraw` keeps the invariant. -/
theorem withdraw_keeps : Keeps Backed sumCall[TwoPools]{ withdraw } :=
  fun _ _ hi hr => ((withdraw_run hr).joint_iff hi).2 (by omega)

/-! ## What moving stake leaves alone, with no invariant assumed -/

/-- `total`, and both entries of every account but `k`, are the same in two stores. -/
def OthersKept (k : Word) (s t : Storage TwoPools) : Prop :=
  readWord t total = readWord s total ∧ ∀ j, j ≠ k →
    readWord t (active.cell j) = readWord s (active.cell j) ∧
      readWord t (pending.cell j) = readWord s (pending.cell j)
/-- A `Shift` of `k` that does not move `total` leaves `total` and the other accounts alone. -/
theorem OthersKept.of {s t : Storage TwoPools} {k : Word} {a b : Int}
    (h : Shift active pending total k a b 0 s t) : OthersKept k s t :=
  ⟨h.word.trans (Int.add_zero _), h.others⟩
/-- `activate` changes neither `total` nor an entry of another account. -/
theorem activate_others {σ : State TwoPools [.val .uint]} {o}
    (hr : Prog.run σ sumCall[TwoPools]{ activate } = .ok o) :
    OthersKept σ.tx.msgSender σ.storage o.st.storage := .of (activate_run hr)
/-- `deactivate` changes neither `total` nor an entry of another account. -/
theorem deactivate_others {σ : State TwoPools [.val .uint]} {o}
    (hr : Prog.run σ sumCall[TwoPools]{ deactivate } = .ok o) :
    OthersKept σ.tx.msgSender σ.storage o.st.storage := .of (deactivate_run hr)

/-! ## Bounds under the invariant -/

/-- One account's two entries together are at most `total`. -/
theorem account_le_total {s : Storage TwoPools} (hi : Backed s) (k : Word) :
    readWord s (active.cell k) + readWord s (pending.cell k) ≤ readWord s total := hi.account_le k
/-- Every single entry of either mapping is at most `total`. -/
theorem entry_le_total {s : Storage TwoPools} (hi : Backed s) (k : Word) :
    readWord s (active.cell k) ≤ readWord s total ∧
      readWord s (pending.cell k) ≤ readWord s total := by
  have := account_le_total hi k; have := bounds s (active.cell k)
  have := bounds s (pending.cell k); omega

/-! ## Successful runs exist -/

/-- The state in which `State.init`'s sender calls a function with argument `v` on the store `s`. -/
private def calling {C : Contract} (s : Storage C) (v : Word) : State C [.val .uint] :=
  { State.init C with storage := s, env := (v, ()) }
/-- The store after a successful call. -/
private def next (P : Prog TwoPools [.val .uint] [.val .uint]) (v : Word)
    (s : Storage TwoPools) : Option (Storage TwoPools) :=
  match Prog.run (calling s v) P with | .ok o => some o.st.storage | .error _ => none
/-- From the initial storage, `deposit(5)`, `activate(3)`, `deactivate(1)` and `withdraw(2)` by one
account all commit, and leave it 2 active, 1 pending and a total of 3. -/
theorem calls_commit :
    ((next sumCall[TwoPools]{ deposit } ⟨5, by decide⟩ (Storage.init TwoPools)).bind fun s =>
      (next sumCall[TwoPools]{ activate } ⟨3, by decide⟩ s).bind fun s =>
      (next sumCall[TwoPools]{ deactivate } ⟨1, by decide⟩ s).bind fun s =>
      (next sumCall[TwoPools]{ withdraw } ⟨2, by decide⟩ s).map fun s =>
        (readWord s (active.cell (State.init TwoPools).tx.msgSender),
          readWord s (pending.cell (State.init TwoPools).tx.msgSender), readWord s total)) =
      some (2, 1, 3) := by decide +kernel

/-! ## Control: crediting `active` without debiting `pending` -/

/-- The same state variables, with an `activate` that forgets the debit. -/
def Leaky : Contract := contract!{
  mapping(address => uint) active;
  mapping(address => uint) pending;
  uint total;
  function activate(uint v) public {
    active[msg.sender] += v;
  }
}
/-- The invariant of `TwoPools`, for `Leaky`. -/
abbrev LeakyBacked : Storage Leaky → Prop :=
  Joint ⟨"active", rfl⟩ ⟨"pending", rfl⟩ (.ofRoot "total" rfl)
/-- `Leaky.activate(v)` adds `v` to the caller's active entry and changes nothing else. -/
theorem leaky_run {σ : State Leaky [.val .uint]} {o}
    (hr : Prog.run σ sumCall[Leaky]{ activate } = .ok o) :
    Shift ⟨"active", rfl⟩ ⟨"pending", rfl⟩ (.ofRoot "total" rfl) σ.tx.msgSender
      (amount σ).val 0 0 σ.storage o.st.storage := by
  refine steps (Q := fun u => Shift _ _ _ _ _ _ _ _ u.storage) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; apply mapOp; intro x s hx hs
  apply MappingSum.done; intro g; apply MappingSum.done; subst hτ
  exact .entry (by decide) (by decide) (checked hx) hs
/-- Every successful `Leaky.activate(v)` with `v > 0` breaks the invariant. -/
theorem leaky_breaks {σ : State Leaky [.val .uint]} {o} (hi : LeakyBacked σ.storage)
    (pos : 0 < (amount σ).val) (hr : Prog.run σ sumCall[Leaky]{ activate } = .ok o) :
    ¬ LeakyBacked o.st.storage := fun h => by
  have := ((leaky_run hr).joint_iff hi).1 h; omega
/-- There is such a run: `activate(1)` on the initial storage, where the invariant holds. -/
theorem leaky_counterexample : ∃ (σ : State Leaky [.val .uint]) (o : _),
    σ.storage = Storage.init Leaky ∧ (amount σ).val = 1 ∧ LeakyBacked σ.storage ∧
      Prog.run σ sumCall[Leaky]{ activate } = .ok o ∧ ¬ LeakyBacked o.st.storage := by
  let σ : State Leaky [.val .uint] := calling (Storage.init Leaky) ⟨1, by decide⟩
  have hi : LeakyBacked σ.storage := Joint.init _ _ rfl
  have ok : (Prog.run σ sumCall[Leaky]{ activate }).toBool = true := by decide +kernel
  cases hr : Prog.run σ sumCall[Leaky]{ activate } with
  | error e => rw [hr] at ok; cases ok
  | ok o => exact ⟨σ, o, rfl, rfl, hi, hr, leaky_breaks hi (by decide) hr⟩
/-- So `Leaky.activate` does not keep the invariant. -/
theorem leaky_not_keeps : ¬ Keeps LeakyBacked sumCall[Leaky]{ activate } :=
  let ⟨_, _, _, _, hi, hr, no⟩ := leaky_counterexample; fun h => no (h _ _ hi hr)

/-- info: 'Solidity.Examples.SumInvariants.TwoPools.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms initial
/-- info: 'Solidity.Examples.SumInvariants.TwoPools.deposit_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_keeps
/-- info: 'Solidity.Examples.SumInvariants.TwoPools.activate_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms activate_keeps
/-- info: 'Solidity.Examples.SumInvariants.TwoPools.deactivate_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deactivate_keeps
/-- info: 'Solidity.Examples.SumInvariants.TwoPools.withdraw_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_keeps
/-- info: 'Solidity.Examples.SumInvariants.TwoPools.activate_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms activate_others
/-- info: 'Solidity.Examples.SumInvariants.TwoPools.deactivate_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deactivate_others
/-- info: 'Solidity.Examples.SumInvariants.TwoPools.account_le_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms account_le_total
/-- info: 'Solidity.Examples.SumInvariants.TwoPools.entry_le_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_le_total
/-- info: 'Solidity.Examples.SumInvariants.TwoPools.calls_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calls_commit
/-- info: 'Solidity.Examples.SumInvariants.TwoPools.leaky_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leaky_breaks
/-- info: 'Solidity.Examples.SumInvariants.TwoPools.leaky_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leaky_counterexample
/-- info: 'Solidity.Examples.SumInvariants.TwoPools.leaky_not_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leaky_not_keeps
end Solidity.Examples.SumInvariants.TwoPools
