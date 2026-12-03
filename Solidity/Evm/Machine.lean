import Solidity.Semantics

/-!
# An EVM-style stack machine

The target of `Evm/Compile.lean`: mini-solkey's `Ch08_EVM` machine with the
control flow, the arithmetic and the value transfer the typed fragment
needs.  Instruction meanings follow the EVM as Nethermind's
[EVMYulLean](https://github.com/NethermindEth/EVMYulLean) formalises it:

* arithmetic words are numbers below `2^256` and `ADD`/`SUB`/`MUL` wrap;
  `DIV a 0 = MOD a 0 = 0`;
* `LT`/`GT`/`EQ`/`ISZERO` push `1` or `0`; `OR`, `AND`, `XOR` and `NOT` are
  bitwise; `SHL`/`SHR` take the shift on top and give `0` from `256` on;
  `EXP` takes the base on top and wraps;
* `SLT`/`SGT`/`SDIV`/`SMOD` read words as two's complement (`sgn`):
  `SDIV` truncates (and `-2^255 / -1` wraps to `-2^255`), `SMOD` takes the
  dividend's sign, both give `0` on a zero divisor;
* `DUP n` copies the `n`-th item, `SWAP n` swaps the top with the `(n+1)`-th;
* `SLOAD`/`SSTORE` read and write storage, and a fresh contract's storage is
  all zeroes;
* `JUMPI` jumps iff the popped word is non-zero, `REVERT` aborts;
* `CALL` fails and pushes `0` when the contract cannot cover the value or
  the recipient refuses it (`accepts`), else moves the value from the
  contract's account to the recipient's and pushes `1` (solc's `transfer`
  reverts on the `0`); a payment to the contract itself moves nothing.

**What is simplified, on purpose.**

* **A storage slot is a term, not a number** (mini-solkey's choice):
  `root off` for the contract's own slots, `hash k s off` for
  `keccak256(k ‖ s) + off` (a mapping entry), `data s off` for
  `keccak256(s) + off` (an array's elements).  Two slots are equal only if
  they are the same term, so keccak never collides: the assumption solc makes,
  written into the type.  Adding to a slot adds to its offset, unbounded.
* **Jumps are relative and forward**: `JUMP n`/`JUMPI n` skip the next `n`
  instructions, and a loop is one structured instruction, `LOOP cond body`
  (`Instr.loop`), where solc writes a `JUMPDEST` and a `JUMP` back.  So
  `exec` is structural: it carries the number of instructions still to skip,
  and a loop's turns are those of `loopRun`, a fault where no number of them
  ends it (the run's `diverge`).  Absolute targets with `JUMPDEST` are an
  assembler's business.  The one loop solc emits inside an operator,
  `checked_exp_helper`'s, runs at most `255` times and is unrolled
  (`expLoop`, `Evm/Layout.lean`).
* `KECCAK256` takes its inputs from the stack (real code first `MSTORE`s them),
  in two forms: `keccakMap` for a mapping entry, `keccakArr` for array data.
* **Locals live in memory**, one cell per local, addressed by the local's
  level (`Evm/Compile.lean`'s `lvl`, as Vyper keeps locals in memory);
  solc keeps them on the stack.
* **The world is the accounts' balances** (the Yellow Paper's `σ[a].b`):
  `bal a` for every address `a`, the contract's own at `self`
  (`SELFBALANCE` reads it, `ADDRESS` pushes `self`).  There is no ledger:
  KeY's `net` is a ghost of the interpreter, what each account lost since the
  transaction began, `bal₀ a - bal a`, at every account but the contract's
  own, whose entry is never moved (`Sim.net`, `Sim.netSelf`,
  `Evm/Sim.lean`).  A recipient's code is
  not run; whether it accepts a payment is `accepts`, which no instruction
  changes, and the compiler theorem holds for every one.  `caller`,
  `callvalue`, `timestamp` are the transaction's (`CALLER`, `CALLVALUE`,
  `TIMESTAMP`).  `CALL` takes only an address and a value — no gas, no
  calldata — and an address is a word, not cut to 160 bits.
* No gas, no stack-depth limit.
-/

namespace Solidity
namespace Evm

/-- `2^256`: words are the numbers below it. -/
def W : Nat := 2 ^ 256

/-- Words are not empty: `0` is a word. -/
theorem W_pos : 0 < W := Nat.pow_pos (by decide)

/-- `2^255`: an `int256` is in `[-2^255, 2^255)`, and a word at or above it
reads as negative. -/
def H : Nat := 2 ^ 255

/-- A word is two halves: `2^256 = 2 · 2^255`. -/
theorem W_eq : W = 2 * H := by unfold W H; rw [Nat.pow_succ, Nat.mul_comm]

/-- The signed reading of a word, two's complement: `2^256 - 1` is `-1`. -/
def sgn (a : Nat) : Int := if a < H then (a : Int) else (a : Int) - W

/-- The word of an integer in `[-2^256, 2^256)`, two's complement: `-1` is
`2^256 - 1`. -/
def toWord (n : Int) : Nat := if 0 ≤ n then n.toNat else (n + W).toNat

/-- `0` reads as `0`. -/
@[simp] theorem sgn_zero : sgn 0 = 0 := by simp [sgn, H]

/-- solc's maximum length of a storage array, `2^64` (`push` reverts at it
with `Panic(0x41)`). -/
def Lmax : Nat := 2 ^ 64

/-- The array bound is below the word bound. -/
theorem Lmax_lt_W : Lmax < W := by unfold Lmax W; decide

/-- A storage slot: `root off`, `keccak256(k ‖ s) + off`, or `keccak256(s) + off`. -/
inductive Slot where
  | root (off : Nat)
  | hash (k : Fin W) (s : Slot) (off : Nat)
  | data (s : Slot) (off : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Adding to a slot adds to its offset. -/
def Slot.add : Slot → Nat → Slot
  | .root o, i => .root (o + i)
  | .hash k s o, i => .hash k s (o + i)
  | .data s o, i => .data s (o + i)

def Slot.toStr : Slot → String
  | .root o => toString o
  | .hash k s 0 => s!"keccak({k}, {s.toStr})"
  | .hash k s o => s!"keccak({k}, {s.toStr}) + {o}"
  | .data s 0 => s!"keccak({s.toStr})"
  | .data s o => s!"keccak({s.toStr}) + {o}"

instance : ToString Slot := ⟨Slot.toStr⟩

/-- A number's low 256 bits: `ADD`, `SUB`, `MUL`, `EXP`, `SHL` and `SELFBALANCE` wrap. -/
def wmod (n : Nat) : Fin W := ⟨n % W, Nat.mod_lt _ W_pos⟩

/-- The largest word, `2^256 - 1`: `-1`. -/
def wMax : Fin W := ⟨W - 1, by have := W_pos; omega⟩

/-- The word `2^255`: the least negative `int256`. -/
def wH : Fin W := ⟨H, by rw [W_eq]; have : 0 < H := Nat.pow_pos (by decide); omega⟩

/-- solc's array bound as a word. -/
def wLmax : Fin W := ⟨Lmax, Lmax_lt_W⟩

/-! The words in one normal form, `⟨n, h⟩`, so that a word's equations are
its number's. -/

@[simp] theorem wmod_def (n : Nat) : wmod n = ⟨n % W, Nat.mod_lt _ W_pos⟩ := rfl
@[simp] theorem wMax_def : wMax = ⟨W - 1, by have := W_pos; omega⟩ := rfl
@[simp] theorem wH_def : wH = ⟨H, by rw [W_eq]; have : 0 < H := Nat.pow_pos (by decide); omega⟩ :=
  rfl
@[simp] theorem wLmax_def : wLmax = ⟨Lmax, Lmax_lt_W⟩ := rfl

/-- A number below `2^256` is its own low bits. -/
theorem wmod_of_lt {n : Nat} (h : n < W) : wmod n = ⟨n, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)

/-- The word of an integer, two's complement: what `SDIV` and `SMOD` push. -/
def sword (n : Int) : Fin W := wmod (toWord n)

/-- A word is the signed word of an integer it is the two's complement of. -/
theorem mk_eq_sword {x : Nat} {n : Int} (hx : x < W) (h : x = toWord n) :
    (⟨x, hx⟩ : Fin W) = sword n := by
  subst h; exact (wmod_of_lt hx).symm

/-- A word bound `n < 2^256`: a hypothesis, a remainder, or arithmetic. -/
macro "word_lt" : tactic => `(tactic| first
  | assumption
  | exact Nat.mod_lt _ W_pos
  | exact Fin.isLt _
  | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ‹_›
  | exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ‹_›
  | omega
  | (have := W_pos; omega)
  | (unfold W; decide)
  | (split <;> first | assumption | exact Nat.mod_lt _ W_pos | omega | (have := W_pos; omega)))

/-- A stack or memory word: a number below `2^256`, or a slot. -/
inductive Word where
  | val (n : Fin W)
  | slot (s : Slot)
  deriving DecidableEq, Repr, Inhabited

/-- The word of a number below `2^256`, its bound found by `word_lt`. -/
syntax "w[" term "]" : term
macro_rules | `(w[$x]) => `(Word.val ⟨$x, by word_lt⟩)

instance : ToString Word where
  toString
    | .val n => toString n.val
    | .slot s => s!"@{s}"

/-- A comparison's result word. -/
def bword (b : Bool) : Fin W := ⟨if b then 1 else 0, by split <;> (unfold W; decide)⟩

@[simp] theorem bword_inj (p q : Bool) : bword p = bword q ↔ p = q := by
  cases p <;> cases q <;> decide

inductive Instr where
  | push (w : Word)
  | pop
  | dup (n : Nat)
  | swap (n : Nat)
  | add | sub | mul | div | mod
  | lt | gt | eq | iszero | or | and
  /-- The signed comparisons and division: `SLT`, `SGT`, `SDIV`, `SMOD`. -/
  | slt | sgt | sdiv | smod
  | keccakMap
  | keccakArr
  | sload
  | sstore
  | mload (l : Nat)
  | mstore (l : Nat)
  /-- Stack-addressed memory operations; the fixed-cell forms above are
  shorthands used by the existing local-variable compiler. -/
  | mloadAt
  | mstoreAt
  | jump (n : Nat)
  | jumpi (n : Nat)
  | call
  | revert
  /-- The bitwise and exponentiation opcodes of the `uint` operators with no
  overflow check: `XOR`, `NOT`, `SHL`, `SHR`, `EXP`. -/
  | xor | not | shl | shr | exp
  /-- `SAR`, the arithmetic (sign-filling) right shift, count on top. -/
  | sar
  /-- The transaction's environment: `CALLER` (`msg.sender`), `CALLVALUE`
  (`msg.value`), `TIMESTAMP` (`block.timestamp`), `SELFBALANCE`
  (`address(this).balance`). -/
  | caller | callvalue | timestamp | selfbalance
  /-- `ADDRESS` (`address(this)`). -/
  | address
  /-- A loop, `while (cond) { body }`: the condition's code leaves a word
  on the stack, the body runs while it is not `0`.  An assembler writes it
  as a `JUMPDEST` at the condition and a `JUMP` back from the body's end
  (`docs/compiler-verification.md`, "The fragment, and what is out"). -/
  | loop (cond body : List Instr)
  deriving Repr, Inhabited

instance : ToString Instr where
  toString
    | .push w => s!"PUSH {w}"
    | .pop => "POP"
    | .dup n => s!"DUP{n}"
    | .swap n => s!"SWAP{n}"
    | .add => "ADD" | .sub => "SUB" | .mul => "MUL" | .div => "DIV" | .mod => "MOD"
    | .lt => "LT" | .gt => "GT" | .eq => "EQ" | .iszero => "ISZERO" | .or => "OR"
    | .and => "AND" | .slt => "SLT" | .sgt => "SGT" | .sdiv => "SDIV" | .smod => "SMOD"
    | .keccakMap => "KECCAK256" | .keccakArr => "KECCAK256"
    | .sload => "SLOAD"
    | .sstore => "SSTORE"
    | .mload l => s!"MLOAD %{l}"
    | .mstore l => s!"MSTORE %{l}"
    | .mloadAt => "MLOAD"
    | .mstoreAt => "MSTORE"
    | .jump n => s!"JUMP +{n}"
    | .jumpi n => s!"JUMPI +{n}"
    | .call => "CALL"
    | .revert => "REVERT"
    | .xor => "XOR" | .not => "NOT" | .shl => "SHL" | .shr => "SHR" | .exp => "EXP"
    | .sar => "SAR"
    | .caller => "CALLER" | .callvalue => "CALLVALUE" | .timestamp => "TIMESTAMP"
    | .selfbalance => "SELFBALANCE"
    | .address => "ADDRESS"
    | .loop c b => s!"LOOP [{c.length} | {b.length}]"

/-- `f` with `x` sent to `v`. -/
def upd {α : Type} {β : Type} [DecidableEq α] (f : α → β) (x : α) (v : β) : α → β :=
  fun y => if y = x then v else f y

/-- A cell just written holds what was written: `MSTORE x` then `MLOAD x`. -/
@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (x : α) (v : β) :
    upd f x v x = v := by simp [upd]

/-- Writing one cell leaves the others: `SSTORE` at `alice.age` leaves `bob.age`. -/
theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {x y : α} (v : β) (h : y ≠ x) :
    upd f x v y = f y := by simp [upd, h]

/-- Each occupied or empty storage slot holds a 256-bit word. -/
structure WordStore where
  cells : Slot → Fin W

namespace WordStore

/-- Observe a word as a natural number for arithmetic and layout proofs. -/
def read (st : WordStore) (s : Slot) : Nat := (st.cells s).val

instance : CoeFun WordStore (fun _ => Slot → Nat) := ⟨read⟩

/-- A store read is in range by construction. -/
theorem read_lt (st : WordStore) (s : Slot) : st s < W := (st.cells s).isLt

/-- Normalize input at the word boundary. -/
def ofFn (f : Slot → Nat) : WordStore :=
  ⟨fun s => ⟨f s % W, Nat.mod_lt _ W_pos⟩⟩

/-- The empty EVM storage. -/
def zero : WordStore := ofFn (fun _ => 0)

/-- SSTORE writes the low 256 bits of its operand. -/
def write (st : WordStore) (s : Slot) (v : Nat) : WordStore :=
  ⟨upd st.cells s ⟨v % W, Nat.mod_lt _ W_pos⟩⟩

@[simp] theorem zero_read (s : Slot) : zero s = 0 := rfl

@[simp] theorem ofFn_read (f : Slot → Nat) (s : Slot) : ofFn f s = f s % W := rfl

@[simp] theorem write_same (st : WordStore) (s : Slot) (v : Nat) :
    write st s v s = v % W := by
  simp only [write, read, upd_same]

/-- A write of an existing word does not change its numeric value. -/
theorem write_same_of_lt (st : WordStore) (s : Slot) (v : Nat) (h : v < W) :
    write st s v s = v := by rw [write_same, Nat.mod_eq_of_lt h]

/-- SSTORE leaves every other slot unchanged. -/
theorem write_other (st : WordStore) (v : Nat) {s x : Slot} (h : x ≠ s) :
    write st s v x = st x := by
  simp only [write, read, upd_other _ _ h]

/-- A cell's number is the store's reading. -/
@[simp] theorem cells_val (st : WordStore) (s : Slot) : (st.cells s).val = st s := rfl

/-- A word written is the word read back. -/
theorem write_cells_same (st : WordStore) (s : Slot) (a : Fin W) : (write st s a.1).cells s = a :=
  Fin.ext (by rw [cells_val, write_same, Nat.mod_eq_of_lt a.2])

/-- Stores are equal when all their word observations agree. -/
@[ext] theorem ext {st st' : WordStore} (h : ∀ s, st s = st' s) : st = st' := by
  cases st with
  | mk f =>
    cases st' with
    | mk g =>
      congr
      funext s
      exact Fin.ext (h s)

end WordStore

structure Machine where
  stack : List Word
  store : WordStore
  mem : Nat → Word
  /-- Every account's balance. -/
  bal : Fin W → Nat
  /-- The balances when the transaction began: a ghost, which no
  instruction reads or writes. -/
  bal₀ : Fin W → Nat
  /-- The contract's own address. -/
  self : Fin W := ⟨0, W_pos⟩
  /-- Whether the account at `a` accepts a payment of `v`: one whose code
  reverts, or runs out of the 2300 gas `transfer` forwards, does not. -/
  accepts : Fin W → Fin W → Bool := fun _ _ => true
  /-- The transaction's sender, value and block time, as `CALLER`,
  `CALLVALUE`, `TIMESTAMP` push them. -/
  caller : Fin W := ⟨0, W_pos⟩
  callvalue : Fin W := ⟨0, W_pos⟩
  timestamp : Fin W := ⟨0, W_pos⟩

/-- A fresh contract at `self` in a world whose balances are `bal`: empty
stack, storage and memory all zeroes, nothing moved yet, called by `0` with
nothing at time `0`, every payment accepted. -/
def Machine.init (bal : Fin W → Nat := fun _ => 0) (self : Fin W := ⟨0, W_pos⟩) : Machine :=
  { stack := [], store := WordStore.zero, mem := fun _ => w[0], bal, bal₀ := bal, self }

/-- `v` moved from `s`'s account to `a`'s, another. -/
def pay (bal : Fin W → Nat) (s a : Fin W) (v : Nat) : Fin W → Nat :=
  upd (upd bal s (bal s - v)) a (bal a + v)

def Machine.push (m : Machine) (w : Word) : Machine := { m with stack := w :: m.stack }

/-- A run's outcome: a machine and the number of instructions still to skip
(a pending jump), a `REVERT`, or a fault: a stack underflow or a word of the
wrong kind, which compiled code of the fragment never reaches, or a loop that
never ends (`loopRun`). -/
inductive Out where
  | ok (m : Machine) (skip : Nat)
  | revert
  | fault

/-- Whether an outcome is a revert: decidable, so the kernel can check a
run's revert (`Out.eq_revert`) where unfolding `exec` in the elaborator is
slow. -/
def Out.isRevert : Out → Bool
  | .revert => true
  | _ => false

theorem Out.eq_revert {o : Out} (h : o.isRevert = true) : o = .revert := by
  cases o <;> first | rfl | (simp only [Out.isRevert, Bool.false_eq_true] at h)

def Out.bind : Out → (Machine → Nat → Out) → Out
  | .ok m k, f => f m k
  | .revert, _ => .revert
  | .fault, _ => .fault

/-- A step that succeeded runs the rest: `PUSH 10` then `SSTORE`. -/
@[simp] theorem Out.ok_bind (m : Machine) (k : Nat) (f : Machine → Nat → Out) :
    (Out.ok m k).bind f = f m k := rfl
/-- After `REVERT` nothing runs: `require(false); total = 1;`. -/
@[simp] theorem Out.revert_bind (f : Machine → Nat → Out) : Out.revert.bind f = .revert := rfl
/-- After a fault nothing runs (compiled code never faults). -/
@[simp] theorem Out.fault_bind (f : Machine → Nat → Out) : Out.fault.bind f = .fault := rfl

/-- Running three pieces is running the first, then the other two: `a; b; c;`. -/
theorem Out.bind_assoc (o : Out) (f g : Machine → Nat → Out) :
    (o.bind f).bind g = o.bind (fun m k => (f m k).bind g) := by
  cases o <;> rfl

instance : Inhabited Out := ⟨.fault⟩

/-! ## Loops

A loop's turn runs the condition's code; a `0` on top leaves the loop, the
word popped, anything else runs the body.  Either piece ending with a jump
still pending, or the condition leaving no word, is a fault, which compiled
code never reaches.  The loop is its turns until one ends it: the first
`n` for which `loopIterN` ends gives its outcome (`loopRun_of_iterN`), and a
loop no number of turns ends is a fault too: the machine has no outcome
(`Stmt.run`'s `diverge`, `TLoop.run`). -/

/-- One turn of a loop whose condition and body run as `rc` and `rb`. -/
def loopTurn (rc rb : Machine → Out) (m : Machine) : Machine ⊕ Out :=
  match rc m with
  | .ok m₁ 0 => match m₁.stack with
    | .val w :: st =>
      if w.1 = 0 then .inr (.ok { m₁ with stack := st } 0) else
        match rb { m₁ with stack := st } with
        | .ok m₂ 0 => .inl m₂
        | .ok _ (_ + 1) => .inr .fault
        | r => .inr r
    | _ => .inr .fault
  | .ok _ (_ + 1) => .inr .fault
  | r => .inr r

/-- `n` turns of a loop: still running, or ended. -/
def loopIterN (rc rb : Machine → Out) : Nat → Machine → Machine ⊕ Out
  | 0, m => .inl m
  | n + 1, m => match loopTurn rc rb m with
    | .inl m' => loopIterN rc rb n m'
    | .inr r => .inr r

/-- `loopRun`'s compiled twin. -/
partial def loopImpl (rc rb : Machine → Out) (m : Machine) : Out :=
  match loopTurn rc rb m with
  | .inl m' => loopImpl rc rb m'
  | .inr r => r

open Classical in
/-- **A loop's outcome**: what the turns end with, a fault where no number
of turns ends it. -/
@[implemented_by loopImpl]
noncomputable def loopRun (rc rb : Machine → Out) (m : Machine) : Out :=
  if h : ∃ r n, loopIterN rc rb n m = .inr r then Classical.choose h else .fault

theorem loopIterN_done_le {rc rb : Machine → Out} {n k : Nat} {m : Machine} {r : Out}
    (hnk : n ≤ k) (h : loopIterN rc rb n m = .inr r) : loopIterN rc rb k m = .inr r := by
  induction n generalizing m k with
  | zero => simp only [loopIterN, reduceCtorEq] at h
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [loopIterN] at h ⊢
    split at h
    · exact ih (by omega) h
    · exact h

/-- **A loop ended after `n` turns ends so.** -/
theorem loopRun_of_iterN {rc rb : Machine → Out} {n : Nat} {m : Machine} {r : Out}
    (h : loopIterN rc rb n m = .inr r) : loopRun rc rb m = r := by
  have hex : ∃ r n, loopIterN rc rb n m = .inr r := ⟨r, n, h⟩
  simp only [loopRun, hex, dif_pos]
  obtain ⟨n', hn'⟩ := Classical.choose_spec hex
  have h1 := loopIterN_done_le (Nat.le_max_left n n') h
  have h2 := loopIterN_done_le (Nat.le_max_right n n') hn'
  rw [h1] at h2
  exact (Sum.inr.inj h2).symm

/-- **A loop no number of turns ends faults.** -/
theorem loopRun_of_forall {rc rb : Machine → Out} {m : Machine}
    (h : ∀ n, ∃ m', loopIterN rc rb n m = .inl m') : loopRun rc rb m = .fault := by
  have hex : ¬ ∃ r n, loopIterN rc rb n m = .inr r := by
    rintro ⟨r, n, hn⟩
    obtain ⟨m', hm'⟩ := h n
    rw [hm'] at hn
    cases hn
  simp only [loopRun, hex, dif_neg, not_false_eq_true]

/-- `SAR`'s result: the signed reading of `a` divided by `2^n` rounding
toward `-∞`, and the sign's fill (`-1` or `0`) for counts of `256` or more. -/
def sarWord (n a : Fin W) : Fin W :=
  if n.1 < 256 then sword (sgn a.1 / ((2 ^ n.1 : Nat) : Int))
  else if sgn a.1 < 0 then wMax else ⟨0, W_pos⟩

/-- One step with the stack's top replaced: `ok` with nothing to skip. -/
@[inline] def Machine.next (m : Machine) (st : List Word) : Out := .ok { m with stack := st } 0

mutual

/-- One instruction. -/
def Instr.step : Instr → Machine → Out
  | .push w, m => m.next (w :: m.stack)
  | .pop, m => match m.stack with
    | _ :: st => m.next st
    | [] => .fault
  | .dup n, m => match n, m.stack[n - 1]? with
    | 0, _ => .fault
    | _, some w => m.next (w :: m.stack)
    | _, none => .fault
  | .swap n, m => match n, m.stack with
    | 0, _ => .fault
    | n + 1, a :: st => match st[n]? with
      | some b => m.next (b :: st.set n a)
      | none => .fault
    | _, [] => .fault
  | .add, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val (wmod (a.1 + b.1)) :: st)
    | .val i :: .slot s :: st => m.next (.slot (s.add i.1) :: st)
    | .slot s :: .val i :: st => m.next (.slot (s.add i.1) :: st)
    | _ => .fault
  | .sub, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val (wmod (a.1 + (W - b.1))) :: st)
    | _ => .fault
  | .mul, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val (wmod (a.1 * b.1)) :: st)
    | _ => .fault
  | .div, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val ⟨if b.1 = 0 then 0 else a.1 / b.1, by
      split
      · exact W_pos
      · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.2⟩ :: st)
    | _ => .fault
  | .mod, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val ⟨if b.1 = 0 then 0 else a.1 % b.1, by
      split
      · exact W_pos
      · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.2⟩ :: st)
    | _ => .fault
  | .lt, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val (bword (decide (a.1 < b.1))) :: st)
    | _ => .fault
  | .gt, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val (bword (decide (b.1 < a.1))) :: st)
    | _ => .fault
  | .eq, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val (bword (decide (a.1 = b.1))) :: st)
    | _ => .fault
  | .iszero, m => match m.stack with
    | .val a :: st => m.next (.val (bword (decide (a.1 = 0))) :: st)
    | _ => .fault
  | .or, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val ⟨a.1 ||| b.1, Nat.or_lt_two_pow a.2 b.2⟩ :: st)
    | _ => .fault
  | .and, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val ⟨a.1 &&& b.1, Nat.and_lt_two_pow _ b.2⟩ :: st)
    | _ => .fault
  | .slt, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val (bword (decide (sgn a.1 < sgn b.1))) :: st)
    | _ => .fault
  | .sgt, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val (bword (decide (sgn b.1 < sgn a.1))) :: st)
    | _ => .fault
  | .sdiv, m => match m.stack with
    | .val a :: .val b :: st =>
      m.next (.val (if b.1 = 0 then ⟨0, W_pos⟩ else sword (Int.tdiv (sgn a.1) (sgn b.1))) :: st)
    | _ => .fault
  | .smod, m => match m.stack with
    | .val a :: .val b :: st =>
      m.next (.val (if b.1 = 0 then ⟨0, W_pos⟩ else sword (Int.tmod (sgn a.1) (sgn b.1))) :: st)
    | _ => .fault
  | .keccakMap, m => match m.stack with
    | .val k :: .slot s :: st => m.next (.slot (.hash k s 0) :: st)
    | _ => .fault
  | .keccakArr, m => match m.stack with
    | .slot s :: st => m.next (.slot (.data s 0) :: st)
    | _ => .fault
  | .sload, m => match m.stack with
    | .slot s :: st => m.next (.val (m.store.cells s) :: st)
    | _ => .fault
  | .sstore, m => match m.stack with
    | .slot s :: .val v :: st => .ok { m with stack := st, store := WordStore.write m.store s v.1 } 0
    | _ => .fault
  | .mload x, m => m.next (m.mem x :: m.stack)
  | .mstore x, m => match m.stack with
    | w :: st => .ok { m with stack := st, mem := upd m.mem x w } 0
    | [] => .fault
  | .mloadAt, m => match m.stack with
    | .val x :: st => m.next (m.mem x.1 :: st)
    | _ => .fault
  | .mstoreAt, m => match m.stack with
    | .val x :: w :: st => .ok { m with stack := st, mem := upd m.mem x.1 w } 0
    | _ => .fault
  | .jump n, m => .ok m n
  | .jumpi n, m => match m.stack with
    | .val c :: st => .ok { m with stack := st } (if c.1 = 0 then 0 else n)
    | _ => .fault
  | .call, m => match m.stack with
    | .val v :: .val a :: st =>
      if m.bal m.self < v.1 ∨ m.accepts a v = false then m.next (w[0] :: st)
      else if a = m.self then m.next (w[1] :: st)
      else .ok { m with stack := w[1] :: st, bal := pay m.bal m.self a v.1 } 0
    | _ => .fault
  | .revert, _ => .revert
  | .xor, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val ⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow a.2 b.2⟩ :: st)
    | _ => .fault
  | .not, m => match m.stack with
    | .val a :: st => m.next (.val ⟨W - 1 - a.1, by have := W_pos; omega⟩ :: st)
    | _ => .fault
  | .shl, m => match m.stack with
    | .val n :: .val a :: st => m.next (.val (if n.1 < 256 then wmod (a.1 * 2 ^ n.1) else ⟨0, W_pos⟩) :: st)
    | _ => .fault
  | .shr, m => match m.stack with
    | .val n :: .val a :: st => m.next (.val (if n.1 < 256 then ⟨a.1 / 2 ^ n.1,
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.2⟩ else ⟨0, W_pos⟩) :: st)
    | _ => .fault
  | .exp, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val (wmod (a.1 ^ b.1)) :: st)
    | _ => .fault
  | .sar, m => match m.stack with
    | .val n :: .val a :: st => m.next (.val (sarWord n a) :: st)
    | _ => .fault
  | .caller, m => m.next (.val m.caller :: m.stack)
  | .callvalue, m => m.next (.val m.callvalue :: m.stack)
  | .timestamp, m => m.next (.val m.timestamp :: m.stack)
  | .selfbalance, m => m.next (.val (wmod (m.bal m.self)) :: m.stack)
  | .address, m => m.next (.val m.self :: m.stack)
  | .loop c b, m => loopRun (fun m => exec c 0 m) (fun m => exec b 0 m) m

/-- Run code, skipping `k` instructions first (a jump still pending). -/
def exec : List Instr → Nat → Machine → Out
  | [], k, m => .ok m k
  | _ :: c, k + 1, m => exec c k m
  | i :: c, 0, m => (i.step m).bind (fun m' k' => exec c k' m')

end

/-- Run code from its first instruction. -/
def run (c : List Instr) (m : Machine) : Out := exec c 0 m

/-- At the end of the code the machine stops, with any pending skip: the end of an `if`. -/
@[simp] theorem exec_nil (k : Nat) (m : Machine) : exec [] k m = .ok m k := rfl
/-- A pending jump skips one instruction: `JUMPI +2` over `PUSH 1; SSTORE`. -/
@[simp] theorem exec_cons_succ (i : Instr) (c : List Instr) (k : Nat) (m : Machine) :
    exec (i :: c) (k + 1) m = exec c k m := rfl
/-- With nothing to skip the next instruction runs: `PUSH 10`. -/
@[simp] theorem exec_cons_zero (i : Instr) (c : List Instr) (m : Machine) :
    exec (i :: c) 0 m = (i.step m).bind (fun m' k' => exec c k' m') := rfl

/-- Running two pieces of code in sequence is running their concatenation,
and a jump still pending at the end of the first skips into the second.

Example: `total = 3; age = 4;` compiles to the code of `total = 3;` followed
by that of `age = 4;`, so it runs as the first, then the second on the machine
the first leaves; `if (c) { total = 3; }`'s `JUMPI` skips over the branch
into whatever follows it. -/
theorem exec_append (c₁ c₂ : List Instr) (k : Nat) (m : Machine) :
    exec (c₁ ++ c₂) k m = (exec c₁ k m).bind (fun m' k' => exec c₂ k' m') := by
  induction c₁ generalizing k m with
  | nil => rfl
  | cons i c ih =>
    cases k with
    | succ k => exact ih k m
    | zero =>
      simp only [List.cons_append, exec_cons_zero, Out.bind_assoc]
      congr 1; funext m' k'; exact ih k' m'

/-- A fault in the first piece of code faults the whole: a loop that never
ends, then the rest. -/
theorem run_append_fault {c₁ c₂ : List Instr} {m : Machine} (h : run c₁ m = .fault) :
    run (c₁ ++ c₂) m = .fault := by
  simp only [run] at h ⊢; rw [exec_append, h]; rfl

/-- Skipping as many instructions as the code has jumps over all of it.

Example: in `if (c) { total = 3; } else { age = 4; }` the `JUMP` at the end of
the `then` branch skips exactly the code of the `else` branch. -/
theorem exec_skip (c : List Instr) (k : Nat) (m : Machine) :
    exec c (c.length + k) m = .ok m k := by
  induction c with
  | nil => simp
  | cons i c ih => rw [List.length_cons, Nat.add_right_comm]; exact ih

/-! ## Running code in pieces -/

/-- Running two pieces of code is running the second on what the first leaves: `total = 3;`
then `age = 4;`. -/
theorem run_append_ok {c₁ c₂ : List Instr} {m m' : Machine} (h : run c₁ m = .ok m' 0) :
    run (c₁ ++ c₂) m = run c₂ m' := by
  simp only [run] at h ⊢; rw [exec_append, h]; rfl

/-- A revert in the first piece of code reverts the whole: `require(false); total = 1;` never
writes. -/
theorem run_append_revert {c₁ c₂ : List Instr} {m : Machine} (h : run c₁ m = .revert) :
    run (c₁ ++ c₂) m = .revert := by
  simp only [run] at h ⊢; rw [exec_append, h]; rfl

/-- The empty code does nothing: `if (c) { } else { }`'s branches. -/
@[simp] theorem run_nil (m : Machine) : run [] m = .ok m 0 := rfl

/-- A jump pending at the end of the first piece skips into the second: `if`'s `JUMPI` over the
`then` branch. -/
theorem run_append_skip {c₁ c₂ : List Instr} {m m' : Machine} {k : Nat} (h : run c₁ m = .ok m' k) :
    run (c₁ ++ c₂) m = exec c₂ k m' := by
  simp only [run] at h ⊢; rw [exec_append, h]; rfl

/-- Skipping a whole piece of code leaves the machine as it was: the `JUMP` over an `else`
branch. -/
theorem exec_length (c : List Instr) (m : Machine) : exec c c.length m = .ok m 0 :=
  exec_skip c 0 m

/-- Skipping past a first piece lands in the second: the `JUMPI` over the `then` branch lands in the
`else`. -/
theorem exec_skip_append (c₁ c₂ : List Instr) (k : Nat) (m : Machine) :
    exec (c₁ ++ c₂) (c₁.length + k) m = exec c₂ k m := by
  rw [exec_append, exec_skip]; rfl


/-! ## Version 2: suspended execution

Each observation advances a finite number of machine transitions, including
inside nested loop conditions and bodies. An unfinished observation retains
its continuation; it is not a fault or a proof of divergence. -/
namespace V2

/-- Apply a scalar binary opcode, retaining stack-shape faults. -/
def binary (f : Fin W → Fin W → Fin W) (m : Machine) : Out :=
  match m.stack with
  | .val a :: .val b :: st => m.next (.val (f a b) :: st)
  | _ => .fault

/-- Apply a scalar unary opcode, retaining stack-shape faults. -/
def unary (f : Fin W → Fin W) (m : Machine) : Out :=
  match m.stack with
  | .val a :: st => m.next (.val (f a) :: st)
  | _ => .fault

/-- Read or transform the slot at the top of the stack. -/
def slotUnary (f : Slot → Word) (m : Machine) : Out :=
  match m.stack with
  | .slot s :: st => m.next (f s :: st)
  | _ => .fault

/-- Atomic instructions only. A loop is dispatched by `transition`, never
by this function; its defensive loop branch faults. -/
def atomic : Instr → Machine → Out
  | .push w, m => m.next (w :: m.stack)
  | .pop, m => match m.stack with
    | _ :: st => m.next st
    | [] => .fault
  | .dup n, m => match n, m.stack[n - 1]? with
    | 0, _ => .fault
    | _, some w => m.next (w :: m.stack)
    | _, none => .fault
  | .swap n, m => match n, m.stack with
    | 0, _ => .fault
    | n + 1, a :: st => match st[n]? with
      | some b => m.next (b :: st.set n a)
      | none => .fault
    | _, [] => .fault
  | .add, m => match m.stack with
    | .val a :: .val b :: st => m.next (.val (wmod (a.1 + b.1)) :: st)
    | .val i :: .slot s :: st => m.next (.slot (s.add i.1) :: st)
    | .slot s :: .val i :: st => m.next (.slot (s.add i.1) :: st)
    | _ => .fault
  | .sub, m => binary (fun a b => (wmod (a.1 + (W - b.1)))) m
  | .mul, m => binary (fun a b => (wmod (a.1 * b.1))) m
  | .div, m => binary (fun a b => ⟨if b.1 = 0 then 0 else a.1 / b.1, by
      split
      · exact W_pos
      · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.2⟩) m
  | .mod, m => binary (fun a b => ⟨if b.1 = 0 then 0 else a.1 % b.1, by
      split
      · exact W_pos
      · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.2⟩) m
  | .lt, m => binary (fun a b => (bword (decide (a.1 < b.1)))) m
  | .gt, m => binary (fun a b => (bword (decide (b.1 < a.1)))) m
  | .eq, m => binary (fun a b => (bword (decide (a.1 = b.1)))) m
  | .iszero, m => unary (fun a => (bword (decide (a.1 = 0)))) m
  | .or, m => binary (fun a b => ⟨a.1 ||| b.1, Nat.or_lt_two_pow a.2 b.2⟩) m
  | .and, m => binary (fun a b => ⟨a.1 &&& b.1, Nat.and_lt_two_pow _ b.2⟩) m
  | .slt, m => binary (fun a b => (bword (decide (sgn a.1 < sgn b.1)))) m
  | .sgt, m => binary (fun a b => (bword (decide (sgn b.1 < sgn a.1)))) m
  | .sdiv, m => binary (fun a b => (if b.1 = 0 then ⟨0, W_pos⟩ else sword (Int.tdiv (sgn a.1) (sgn b.1)))) m
  | .smod, m => binary (fun a b => (if b.1 = 0 then ⟨0, W_pos⟩ else sword (Int.tmod (sgn a.1) (sgn b.1)))) m
  | .keccakMap, m => match m.stack with
    | .val k :: .slot s :: st => m.next (.slot (.hash k s 0) :: st)
    | _ => .fault
  | .keccakArr, m => slotUnary (fun s => .slot (.data s 0)) m
  | .sload, m => slotUnary (fun s => .val (m.store.cells s)) m
  | .sstore, m => match m.stack with
    | .slot s :: .val v :: st => .ok { m with stack := st, store := WordStore.write m.store s v.1 } 0
    | _ => .fault
  | .mload x, m => m.next (m.mem x :: m.stack)
  | .mstore x, m => match m.stack with
    | w :: st => .ok { m with stack := st, mem := upd m.mem x w } 0
    | [] => .fault
  | .mloadAt, m => match m.stack with
    | .val x :: st => m.next (m.mem x.1 :: st)
    | _ => .fault
  | .mstoreAt, m => match m.stack with
    | .val x :: w :: st => .ok { m with stack := st, mem := upd m.mem x.1 w } 0
    | _ => .fault
  | .jump n, m => .ok m n
  | .jumpi n, m => match m.stack with
    | .val c :: st => .ok { m with stack := st } (if c.1 = 0 then 0 else n)
    | _ => .fault
  | .call, m => match m.stack with
    | .val v :: .val a :: st =>
      if m.bal m.self < v.1 ∨ m.accepts a v = false then m.next (w[0] :: st)
      else if a = m.self then m.next (w[1] :: st)
      else .ok { m with stack := w[1] :: st, bal := pay m.bal m.self a v.1 } 0
    | _ => .fault
  | .revert, _ => .revert
  | .xor, m => binary (fun a b => ⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow a.2 b.2⟩) m
  | .not, m => unary (fun a => ⟨W - 1 - a.1, by have := W_pos; omega⟩) m
  | .shl, m => binary (fun n a => (if n.1 < 256 then wmod (a.1 * 2 ^ n.1) else ⟨0, W_pos⟩)) m
  | .shr, m => binary (fun n a => (if n.1 < 256 then ⟨a.1 / 2 ^ n.1,
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.2⟩ else ⟨0, W_pos⟩)) m
  | .exp, m => binary (fun a b => (wmod (a.1 ^ b.1))) m
  | .sar, m => binary (fun n a => (sarWord n a)) m
  | .caller, m => m.next (.val m.caller :: m.stack)
  | .callvalue, m => m.next (.val m.callvalue :: m.stack)
  | .timestamp, m => m.next (.val m.timestamp :: m.stack)
  | .selfbalance, m => m.next (.val (wmod (m.bal m.self)) :: m.stack)
  | .address, m => m.next (.val m.self :: m.stack)
  | .loop _ _, _ => .fault

/-- Atomic v2 preserves every v1 opcode case, without calling the v1 loop
implementation. For example, `PUSH 1; POP` has the same atomic effects. -/
theorem atomic_eq (i : Instr) (m : Machine) : atomic i m =
    match i with
    | .loop _ _ => .fault
    | _ => i.step m := by
  cases i <;> rfl

/-- Pending code or a loop phase. Conditions and bodies can suspend while
executing another loop, as in `while (a) { while (b) { ... } }`. -/
inductive Frame where
  | sequence (rest : List Instr)
  | condition (cond body : List Instr)
  | body (cond body : List Instr)

/-- A suspended execution retains its machine, pending skip and frames. -/
inductive State where
  | code (instructions : List Instr) (skip : Nat) (machine : Machine) (frames : List Frame)
  | returned (result : Out) (frames : List Frame)

/-- One finite transition. In particular a nested `while` pushes a frame
instead of invoking an unbounded evaluator. -/
def transition : State → State ⊕ Out
  | .code [] k m fs => .inl (.returned (.ok m k) fs)
  | .code (_ :: rest) (k + 1) m fs => .inl (.code rest k m fs)
  | .code (.loop c b :: rest) 0 m fs =>
      .inl (.code c 0 m (.condition c b :: .sequence rest :: fs))
  | .code (i :: rest) 0 m fs =>
      .inl (.returned (atomic i m) (.sequence rest :: fs))
  | .returned r [] => .inr r
  | .returned (.ok m k) (.sequence rest :: fs) => .inl (.code rest k m fs)
  | .returned (.ok m 0) (.condition c b :: fs) =>
      match m.stack with
      | .val w :: st =>
        if w.1 = 0 then .inl (.returned (.ok { m with stack := st } 0) fs)
        else .inl (.code b 0 { m with stack := st } (.body c b :: fs))
      | _ => .inr .fault
  | .returned (.ok m 0) (.body c b :: fs) =>
      .inl (.code c 0 m (.condition c b :: fs))
  | .returned (.ok _ (_ + 1)) (_ :: _) => .inr .fault
  | .returned .revert (_ :: _) => .inr .revert
  | .returned .fault (_ :: _) => .inr .fault

/-- Observe a finite prefix, retaining the exact suspended state at its
end. Zero observations of `while (true) {}` leave the initial state. -/
def observe : Nat → State → State ⊕ Out
  | 0, s => .inl s
  | n + 1, s => match transition s with
    | .inl next => observe n next
    | .inr result => .inr result

/-- The executable v2 entrypoint. The observation bound applies to nested
execution too, and an unfinished result can be resumed with `observe`. -/
def run (code : List Instr) (m : Machine) (steps : Nat) : State ⊕ Out :=
  observe steps (.code code 0 m [])

/-- Resuming a suspended prefix equals observing the combined prefix;
for example, two transitions followed by three equal five transitions. -/
theorem observe_add (n k : Nat) (s : State) : observe (n + k) s =
    match observe n s with
    | .inl next => observe k next
    | .inr result => .inr result := by
  induction n generalizing s with
  | zero => simp only [Nat.zero_add, observe]
  | succ n ih =>
    simp only [Nat.succ_add, observe]
    cases h : transition s with
    | inl next => exact ih next
    | inr result => rfl

/-- A terminal observation persists at every larger bound. -/
theorem observe_done_le {n k : Nat} {s : State} {r : Out} (h : n ≤ k)
    (hr : observe n s = .inr r) : observe k s = .inr r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; simp only [observe_add, hr]
-- Kernel reduction controls for nested execution, pending jumps and halts.
example (m : Machine) :
    run [.loop [.loop [.push w[0]] [], .push w[0]] []] m 100 =
      .inr (.ok m 0) := observe_done_le (by decide : 50 ≤ 100) rfl

example (m : Machine) :
    (match run [.loop [.push w[1]] [.loop [.push w[1]] []]] m 100 with
     | .inl _ => true | .inr _ => false) = true := rfl

example (m : Machine) :
    run [.loop [.push w[1]] [.jump 1]] m 100 = .inr .fault := rfl

example (m : Machine) :
    run [.loop [.jump 1] []] m 100 = .inr .fault := rfl

example (m : Machine) :
    run [.jump 3, .push w[0]] m 100 = .inr (.ok m 2) := rfl

example (m : Machine) :
    run [.loop [.push w[1]] [.loop [.revert] []]] m 100 = .inr .revert := rfl

-- A storage load agrees with v1 for every stack shape, including faults.
example (m : Machine) : run [.sload] m 4 = .inr (Evm.run [.sload] m) := by
  have he : atomic .sload m = Instr.step .sload m := atomic_eq .sload m
  simp only [run, Evm.run, exec, observe, transition]
  rw [← he]
  cases atomic .sload m with
  | ok m k => cases k <;> rfl
  | revert => rfl
  | fault => rfl

-- A suspended false-condition loop resumes to the same completed machine.
example (m : Machine) :
    (match run [.loop [.push w[0]] []] m 4 with
     | .inl s => observe 4 s
     | .inr r => .inr r) = .inr (.ok m 0) := by
  unfold run
  rw [← observe_add]
  rfl

end V2

end Evm
end Solidity
