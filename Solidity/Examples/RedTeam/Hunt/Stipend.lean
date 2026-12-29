import Solidity.Backend.Creation.Execution
import Solidity.Backend.Scalar.Slice
import Solidity.Calculus.CallbackDerive
import Solidity.Calculus.CallbackSound
import Solidity.Calculus.Closers
import Solidity.Calculus.PaymentWitness
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Semantics.PaymentWorld
import Solidity.Stipend.Rule

/-!
# Stipend hunt: `transfer`, `send` and the 2300 gas

The EVM runs named below are outside Lean: solc 0.8.38 code on `@ethereumjs/evm` (Osaka).

## 1. A payee with the stipend changes a transient variable (`Core`, defect)

**Claim.** `Solidity/Calculus/CallbackHolds.lean:151`: under `noCallback` a `transfer` and a `send`
"forward 2300 gas, too little to call back". So `[ (187).transfer(1); ]` keeps every variable.

**Outside source.** A call back to the payer costs 100 gas (its address is warm) and `TSTORE` 100.
A payee whose `receive` calls `poke()` (`t = 1`, `t` transient) leaves 1 in `t`, which the payer reads
after its `transfer(1)`: legacy and via-IR, optimizer on and off. The same payee calling a function
that writes *storage* makes the transfer revert, so storage is kept, as claimed.

**Witness.** `kept_noCallback` and `kept` are the model's answer; `transient_refuted` is the
outcome with `t` as `poke()` leaves it (`poked`), a run of `withCallback`, whose callee has no gas
limit. **Suggested fix.** Havoc the transient variables at a stipend payment under `noCallback`, or
refuse `noCallback` for a contract with `transientRoots ≠ []`.

## 2. The stipend rule admits a body that runs out of gas (`Gas`, defect)

**Claim.** `Solidity/Roadmap/Evm.lean:336`: every body the rule admits "compiles to code that
completes within the pin's stipend"; `Stipend.osakaCold` charges 50 gas for each node.

**Culprit.** `Stipend.valCost` charges a checked multiplication one node, as a literal; solc's legacy
code, optimizer off, spends about 250 gas on each.

**Witness.** `admitted` and `runs_dry`, the kernel's run of solc's bytes; the EVM also counts 2507 gas
and fails the call with 2300. `not_fitted` is about solc's code: the repository's compiler has no gas
count. `rejected_completes` is the other direction: solc's code accepts a payment that the rule fails.
**Suggested fix.** Charge each operator by its solc code, or lower the 40 units.

## 3. The payment world does not read the rule (`World`, defect in an interface that says so)

**Claim.** `Solidity/Roadmap/Evm.lean:332`: "the source semantics fails the payment for every other
body". **Witness.** `World.stipend` pays a `receive` that writes storage (`storage_write_paid`,
`not_enforced`); on the EVM that `send`, of 5 or 0 wei, returns `false`.
`Solidity/Semantics/PaymentWorld.lean` calls itself unmetered, and no module joins it to the rule.
**Suggested fix.** Test `(rule C).fits` in it.

A payee with no code exhausts the run (`codeless_exhausted`), which both modalities accept
(`exhausted_accepted`); on the EVM the payment succeeds, and the single-contract run accepts a funded
payment with no recorded response (`missing_response_success`,
`Examples/Tactics/PaymentConditions.lean`). The module admits installed code only. **Suggested fix.** Move the funds, or refuse with a halt that the diamond rejects.

## 4. Attacks refuted, and a documented limit

* A failing `send` whose result is ignored: `failed_send`, `ignored_send_refuted`.
* A payment of zero still hands over control. `storage_write_paid`: a `.send` of 0 wei runs the payee,
  whose write stays. `transient_refuted`: the callback rule lets a transfer of 0 come back with any
  storage, and the storage used is `poke` run by itself, not from within the transfer.
  On the EVM the payee of section 1 sets `t` for 0 wei as well.
* A value call with all the gas: `full_gas_kept` is derivable and `full_gas_refuted` holds, as
  `docs/options.md` (O1) says (`withdrawCall_noCallback`, `Examples/Tactics/Callback.lean`, is
  another); an obligation with such a call needs `ValidT`.
-/

namespace Solidity.HuntStipend

open Semantics Solidity.Stipend Solidity.Roadmap.Evm

namespace Gas

open Solidity.Backend

def C : Contract := contract!{ uint x; }

/-- `msg.value * … * msg.value`, with `n` multiplications. -/
def product : Nat → Val C [] .uint
  | 0 => .simple (.env .msgValue rfl)
  | n + 1 => .binop .mul rfl rfl (product n) (.simple (.env .msgValue rfl))

/-- `receive() external payable { uint y = msg.value * … * msg.value; }`, 11 factors. -/
def body : Body C := ⟨.cons (.declLocal .uint (.user "y") (some (product 10))) .nil⟩

/-- The rule counts 22 units and admits the body: its own bound is `50 * 22 + 300 = 1400` gas. The
statement is the rule's answer, not a bound on the gas: the compiled code below uses more. -/
theorem admitted : (rule C).fits body := (fits_iff _).2 ⟨22, rfl, by decide⟩

/-- Osaka's gas of the opcodes the two runs below execute before `STOP`, `none` for others. `MSTORE` includes the
9 gas of the first three words of memory: each code runs one, `mstore(0x40, 0x80)`. -/
def cost : Instr → Option Nat
  | .push n _ => some (if n = 0 then 2 else 3)
  | .op o => match o with
    | .JUMPDEST => some 1
    | .POP | .CALLVALUE | .CALLDATASIZE => some 2
    | .DUP _ | .SWAP _ | .SUB | .EQ | .ISZERO | .OR => some 3
    | .MUL | .DIV => some 5
    | .JUMP => some 8
    | .JUMPI => some 10
    | .MSTORE => some 12
    | _ => none

/-- The `JUMPDEST`s outside push data, from offset `i` with `k` immediate bytes left to skip:
`Backend.jumpdests`, by a recursion the kernel can run (compared by the `#guard`s below). -/
def dests : List UInt8 → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: bs, i, k + 1 => dests bs (i + 1) k
  | b :: bs, i, 0 => (if b = 0x5b then [i] else []) ++ dests bs (i + 1) (immWidth b)

/-- One instruction on program counter and stack, with no calldata. Nothing reads the memory. -/
def next (js : List Nat) (value : Scalar.Word) (i : Instr) (pc : Nat) (st : Scalar.Stack) :
    Option (Nat × Scalar.Stack) :=
  match i, st with
  | .op .CALLVALUE, st => some (pc + 1, value :: st)
  | .op .CALLDATASIZE, st => some (pc + 1, 0 :: st)
  | .op .MSTORE, _ :: _ :: st => some (pc + 1, st)
  | .op .JUMPDEST, st => some (pc + 1, st)
  | .op .JUMP, l :: st => if js.contains l.toNat then some (l.toNat, st) else none
  | .op .JUMPI, l :: c :: st =>
    if c == 0 then some (pc + 1, st) else if js.contains l.toNat then some (l.toNat, st) else none
  | _, _ => (Scalar.step i st).map fun st => (pc + i.size, st)

/-- The gas spent when the code reaches `STOP`. -/
def go (code : List UInt8) (js : List Nat) (value : Scalar.Word) :
    Nat → Nat → Scalar.Stack → Nat → Option Nat
  | 0, _, _, _ => none
  | n + 1, pc, st, g => match Creation.fetch (code.drop pc) with
    | none => none
    | some (.op .STOP, _) => some g
    | some (i, _) => match cost i, next js value i pc st with
      | some c, some (pc, st) => go code js value n pc st (g + c)
      | _, _ => none

/-- The gas a call with `value` and no calldata spends until `STOP`, for code whose run has one
`MSTORE`, which expands memory to exactly three words, as `mstore(0x40, 0x80)` does: `cost` charges
that expansion at each `MSTORE`. `none` after 2000 steps, or at an opcode that `cost` or `next` does
not cover. -/
def meter (code : List UInt8) (value : Scalar.Word) : Option Nat :=
  go code (dests code 0 0) value 2000 0 [] 0

/-- The `n` low bytes of a number, big-endian. -/
def bytes (n w : Nat) : List UInt8 := (toBytesBE n w).toList

/-- solc 0.8.38, legacy, optimizer off, `--no-cbor-metadata --bin-runtime`, of
`contract C { receive() external payable { uint y = msg.value * … * msg.value; } }`, 11 factors. -/
def code : List UInt8 :=
  bytes 32 0x6080604052366066575f3434343434343434343434601c919060a0565b602491 ++
  bytes 32 0x9060a0565b602c919060a0565b6034919060a0565b603c919060a0565b604491 ++
  bytes 32 0x9060a0565b604c919060a0565b6054919060a0565b605c919060a0565b606491 ++
  bytes 32 0x9060a0565b005b5f5ffd5b5f819050919050565b7f4e487b7100000000000000 ++
  bytes 32 0x0000000000000000000000000000000000000000005f52601160045260245ffd ++
  bytes 32 0x5b5f60a882606a565b915060b183606a565b925082820260bd81606a565b9150 ++
  bytes 24 0x828204841483151760d15760d06073565b5b509291505056

/-- Actual: the body needs 2507 gas, 207 more than the stipend. -/
theorem runs_dry : meter code 1 = some 2507 := by decide +kernel

/-- The same compiler's code of `require(msg.value != 0);`, eleven times. -/
def requires11 : List UInt8 :=
  bytes 32 0x6080604052366078575f34036012575f5ffd5b5f3403601c575f5ffd5b5f3403 ++
  bytes 32 0x6026575f5ffd5b5f34036030575f5ffd5b5f3403603a575f5ffd5b5f34036044 ++
  bytes 32 0x575f5ffd5b5f3403604e575f5ffd5b5f34036058575f5ffd5b5f34036062575f ++
  bytes 28 0x5ffd5b5f3403606c575f5ffd5b5f34036076575f5ffd5b005b5f5ffd

/-- The other direction: a body the rule rejects needs 264 gas. -/
theorem rejected_completes : ¬ (rule C).fits ⟨(requires 11 : Prog C [] [])⟩ ∧
    meter requires11 1 = some 264 :=
  ⟨requires_eleven_not_fits, by decide +kernel⟩

/-- Defect: no gas count that covers the run above meets the compiler's half of the obligation. -/
theorem not_fitted (gasUsed : Body C → Nat)
    (covers : ∀ g, meter code 1 = some g → g ≤ gasUsed body) :
    ¬ (rule C).Fitted pinned gasUsed := by
  intro h
  have lt : gasUsed body < 2300 := h body admitted
  have le := covers _ runs_dry
  omega

#guard dests code 0 0 == jumpdests code
#guard dests requires11 0 0 == jumpdests requires11

end Gas

/-- The number a `uint` cell holds. -/
def word : SVal (.prim .uint) → Int
  | .prim v => v.1

namespace World

open Solidity.ContractWorld

def R : Contract := contract!{ uint x; }

abbrev contracts : Unit → Contract := fun _ => R

def sender : Address := ⟨⟨100, rfl⟩, by decide +kernel⟩
def payee : Handle (K := Unit) () := ⟨⟨⟨300, rfl⟩, by decide +kernel⟩⟩
def funds (a : Address) : ContractWorld.Word := if a = sender then ⟨10, rfl⟩ else ⟨0, rfl⟩

/-- No account has code. -/
def codeless : World contracts := .empty contracts funds
/-- `payee` is an `R`. -/
def installed : World contracts :=
  { codeless with
    accounts := fun a => if a = payee.address then some ⟨(), Storage.init R⟩ else none }

/-- `receive() external payable { b }` -/
def receive (b : Body R) : Entry R Unit := ⟨_, b.prog, fun _ => .ok (), true⟩

def writes : Body R := ⟨(sol[R]{ x = 1; } : Prog R [] _)⟩
def writesThenReverts : Body R := ⟨(sol[R]{ x = 1; revert(); } : Prog R [] _)⟩

/-- The flag, the payee's `x` and balance, and the sender's balance after a payment. -/
def seen (r : TRes (World contracts × Bool)) : Option (Bool × Option Int × Int × Int) :=
  match r with
  | .ok (w, flag) => some (flag,
      (w.storage? payee).map fun st => word (st.get (f := "x") rfl),
      (w.funds payee.address).1, (w.funds sender).1)
  | .error _ => none

def pay (w : World contracts) (b : Body R) (n : ContractWorld.Word) :
    TRes (World contracts × Bool) := w.stipend .send payee (receive b) sender n

/-- Actual: the rejected body is paid, and its write stays, for 5 wei and for 0 wei. -/
theorem storage_write_paid : ¬ (rule R).fits writes ∧
    seen (pay installed writes ⟨5, rfl⟩) = some (true, some 1, 5, 5) ∧
    seen (pay installed writes ⟨0, rfl⟩) = some (true, some 1, 0, 10) :=
  ⟨assign_not_fits _ _, by decide +kernel, by decide +kernel⟩

/-- Defect: this payment does not fail the bodies the rule rejects. -/
theorem not_enforced :
    ¬ Enforced (rule R) (fun b => ∀ w, pay installed b ⟨5, rfl⟩ ≠ .ok (w, true)) := by
  intro h
  have ran := storage_write_paid.2.1
  cases e : pay installed writes ⟨5, rfl⟩ with
  | error => rw [e] at ran; cases ran
  | ok r =>
    rw [e] at ran
    have flag : r.2 = true := congrArg Prod.fst (Option.some.inj ran)
    exact h writes storage_write_paid.1 r.1 (by rw [e, ← flag])

/-- Refuted attack: this reverting payee, paid 5 or 0 wei, makes `send` return `false`, and nothing
changes, its own earlier write included. -/
theorem failed_send (n : ContractWorld.Word) (hn : n = ⟨5, rfl⟩ ∨ n = ⟨0, rfl⟩) :
    pay installed writesThenReverts n = .ok (installed, false) := by
  rcases hn with rfl | rfl <;> rfl

/-- Actual: a payee with no code exhausts the run, whatever the payment, the entry and the amount. -/
theorem codeless_exhausted (kind : StipendPayment) (e : Entry R Unit) (n : ContractWorld.Word) :
    codeless.stipend kind payee e sender n = .error .exhausted := rfl

/-- Both modalities accept that halt. -/
theorem exhausted_accepted (m : Modality) : m.onTHalt .exhausted := by cases m <;> trivial

end World
namespace Core

/-- `t` is transient and `s` is in storage. -/
def P : Contract := contract!{
  uint transient t; uint s;
  function poke() external { t = 1; }
  function pokeS() external { s = 1; } }

example : P.transientRoots = ["t"] := rfl

local instance : InContract := ⟨P⟩
open scoped Scoped

/-- Actual: a transfer keeps the transient `t` when only stipend payments are taken not to call
back. -/
theorem kept_noCallback :
    ValidT .noCallback dl!{ t == 0 → [ (187).transfer(1); ] t == 0 } := by sol_prove

/-- Actual: and the plain calculus derives it. -/
theorem kept : ⊢ dl!{ t == 0 → [ (187).transfer(1); ] t == 0 } := by sol_prove

abbrev start : State P [] := { State.ofStorage (Storage.init P) with selfBalance := ⟨10, rfl⟩ }

/-- The storage a function body leaves, entered from `start`. -/
def wrote (body : Prog P [] []) : Storage P :=
  match Prog.run start body with
  | .ok o => o.st.storage
  | .error _ => Storage.init P

/-- The bodies of `poke` and `pokeS`. -/
def poke : Prog P [] [] := sol{ t = 1; }
def pokeS : Prog P [] [] := sol{ s = 1; }

/-- A transfer of `n` wei to `187` may come back with any storage `st`. -/
theorem resumes (n : Int) (h : PrimTy.uint.inRange n = true) (st : Storage P)
    (ok : start.canPay ⟨187, rfl⟩ ⟨n, h⟩ = true) :
    ExecS ((Fml.tt : Fml P []).stateInv true) start
      (.transfer (.simple (.lit 187 rfl)) (.simple (.lit n h)))
      (.ok ⟨(start.pay ⟨187, rfl⟩ n).havoc st (start.pay ⟨187, rfl⟩ n).net,
        List.prefix_refl _⟩) := by
  refine ExecS.transferResume (J := (Fml.tt : Fml P []).stateInv true) (σ := start)
    (r := .simple (.lit 187 rfl)) (a := .simple (.lit n h))
    (o₁ := ⟨start.pay ⟨187, rfl⟩ n, List.prefix_refl _⟩) rfl ?_ trivial trivial
  rw [PaymentWitness.transfer_run]
  exact if_pos ok

/-- `poke()` leaves 1 in `t`. -/
theorem poked : word ((wrote poke).get (f := "t") rfl) = 1 := rfl

/-- Expected: the payee may come back with the storage `poke()` leaves, `t` at 1, as on the EVM. The
callback rule allows any storage; `poke` is evaluated separately (`poked`). The second
half refutes an attack: a transfer of nothing hands over control too. -/
theorem transient_refuted :
    ¬ ValidT (.withCallback .top) dl!{ t == 0 → [ (187).transfer(1); ] t == 0 } ∧
    ¬ ValidT (.withCallback .top) dl!{ t == 0 → [ (187).transfer(0); ] t == 0 } := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h start rfl _ (.cons (resumes 1 rfl (wrote poke) rfl) .nil) _ .nil
  · cases h start rfl _ (.cons (resumes 0 rfl (wrote poke) rfl) .nil) _ .nil

/-- Actual: the plain calculus keeps storage over a call that forwards all the gas. -/
theorem full_gas_kept :
    ⊢ dl!{ s == 0 → [ (bool ok, ) = (187).call{value: 1}(""); ] s == 0 } := by sol_prove

/-- Expected: with that much gas the payee can run `pokeS()`, also under `noCallback`. Here too the
storage of `pokeS` is evaluated separately and given to the rule, which allows any. -/
theorem full_gas_refuted :
    ¬ ValidT .noCallback dl!{ s == 0 → [ (bool ok, ) = (187).call{value: 1}(""); ] s == 0 } := by
  intro h
  have sent := ExecS.sendResume (J := (Fml.tt : Fml P []).stateInv false)
    (σ := start.push (t := .val .bool) false) (pv := .here) (r := .simple (.lit 187 rfl))
    (a := .simple (.lit 1 rfl)) (full := true)
    (o₁ := ⟨(start.push (t := .val .bool) false).pay ⟨187, rfl⟩ 1, List.prefix_refl _⟩)
    (st := wrote pokeS) (nt := []) (sb := ⟨9, rfl⟩) rfl rfl trivial trivial
  cases h start rfl _ (.cons (.det rfl) (.cons sent .nil)) _ .nil

/-- Refuted attack: an ignored `send` is not taken to have paid. Here the payer has the funds and the
payee fails. -/
theorem ignored_send_refuted :
    ¬ Fml.Valid dl!{ 187 != this → net(187) = 7 → [ bool ok = (187).send(1); ] net(187) = 6 } := by
  intro h
  have := h { start with
    net := [(⟨187, rfl⟩, 7)], tx := { ext := [(sendKey ⟨187, rfl⟩ ⟨1, rfl⟩, .other [])] } }
    (by intro h; cases h) rfl
  cases this.1

end Core

open Lean Elab Command in
run_elab do
  for target in [``Gas.admitted, ``Gas.runs_dry, ``Gas.rejected_completes, ``Gas.not_fitted,
      ``World.storage_write_paid, ``World.not_enforced, ``World.failed_send,
      ``World.codeless_exhausted, ``World.exhausted_accepted, ``Core.kept_noCallback,
      ``Core.kept, ``Core.resumes, ``Core.poked, ``Core.transient_refuted,
      ``Core.full_gas_kept, ``Core.full_gas_refuted,
      ``Core.ignored_send_refuted] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntStipend
