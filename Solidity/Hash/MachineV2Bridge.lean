import Solidity.Evm.Machine

/-!
# Version 2 of the EVM machine's loop and suspended execution

Additive next to the frozen `Evm/Machine.lean`.

* `V2.loopRun` is one definition, a least fixed point, that the compiler runs
  as the plain loop and the kernel reads as the same loop. It carries no
  compiler override, and `V2.loopRun_eq` proves it equal to the frozen logical
  `Evm.loopRun` on every input, a loop no number of turns ends included.
* `V2.observe` advances a finite number of machine transitions and keeps the
  continuation of an unfinished run.

No existing consumer uses these yet; `exec` and its importers are unchanged.
-/

namespace Solidity
namespace Evm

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


/-! ## The loop as one definition -/

namespace V2
open Lean.Order

/-- The loop in the flat order whose least element is `fault`. The compiler
runs this recursion as written. -/
def loopFlat (rc rb : Machine → Out) (m : Machine) : FlatOrder Out.fault :=
  match loopTurn rc rb m with
  | .inl m' => loopFlat rc rb m'
  | .inr r => r
partial_fixpoint

/-- **A loop's outcome, version 2**: the same code in the compiler and the kernel. -/
def loopRun (rc rb : Machine → Out) (m : Machine) : Out := loopFlat rc rb m

/-- One turn either ends the loop or continues from the next machine. -/
theorem loopRun_turn (rc rb : Machine → Out) (m : Machine) :
    loopRun rc rb m = match loopTurn rc rb m with
      | .inl m' => loopRun rc rb m'
      | .inr r => r := by
  unfold loopRun
  rw [loopFlat]
  rfl

/-- A loop some number of turns ends has that outcome. -/
theorem loopRun_of_iterN {rc rb : Machine → Out} {n : Nat} {m : Machine} {r : Out}
    (h : loopIterN rc rb n m = .inr r) : loopRun rc rb m = r := by
  induction n generalizing m with
  | zero => cases h
  | succ n ih =>
    rw [loopRun_turn]
    simp only [loopIterN] at h
    split <;> rename_i heq <;> rw [heq] at h
    · exact ih h
    · exact Sum.inr.inj h

/-- The frozen logical loop is unchanged by one continuing turn. -/
theorem legacy_turn {rc rb : Machine → Out} {m m' : Machine}
    (h : loopTurn rc rb m = .inl m') : Evm.loopRun rc rb m = Evm.loopRun rc rb m' := by
  classical
  by_cases done : ∃ r n, loopIterN rc rb n m' = .inr r
  · obtain ⟨r, n, hn⟩ := done
    have hs : loopIterN rc rb (n + 1) m = .inr r := by
      simp only [loopIterN, h, hn]
    rw [Evm.loopRun_of_iterN hn, Evm.loopRun_of_iterN hs]
  · have done' : ¬ ∃ r n, loopIterN rc rb n m = .inr r := by
      rintro ⟨r, n, hn⟩
      cases n with
      | zero => cases hn
      | succ n =>
        simp only [loopIterN, h] at hn
        exact done ⟨r, n, hn⟩
    simp only [Evm.loopRun, done, done', dite_false]

/-- The fixed point never exceeds the frozen loop: it is `fault` or equal. -/
theorem loopFlat_approx (rc rb : Machine → Out) (m : Machine) :
    loopFlat rc rb m = Out.fault ∨ loopFlat rc rb m = Evm.loopRun rc rb m := by
  refine loopFlat.fixpoint_induct rc rb
    (fun f => ∀ m, f m = Out.fault ∨ f m = Evm.loopRun rc rb m) ?_ ?_ m
  · exact admissible_pi_apply
      (fun m (y : FlatOrder Out.fault) => y = Out.fault ∨ y = Evm.loopRun rc rb m)
      (fun m => admissible_flatOrder _ (Or.inl rfl))
  · intro f ih m
    dsimp only
    split <;> rename_i heq
    · rw [legacy_turn heq]
      exact ih _
    · exact Or.inr (Evm.loopRun_of_iterN (n := 1) (by simp only [loopIterN, heq])).symm

/-- **Version 2 equals the frozen logical loop on every input**, including a
loop no number of turns ends (`fault` in both). -/
theorem loopRun_eq (rc rb : Machine → Out) (m : Machine) :
    loopRun rc rb m = Evm.loopRun rc rb m := by
  classical
  by_cases done : ∃ r n, loopIterN rc rb n m = .inr r
  · obtain ⟨r, n, hn⟩ := done
    rw [loopRun_of_iterN hn, Evm.loopRun_of_iterN hn]
  · rcases loopFlat_approx rc rb m with h | h
    · simp only [loopRun, h, Evm.loopRun, done, dite_false]
    · exact h

end V2

end Evm
end Solidity
