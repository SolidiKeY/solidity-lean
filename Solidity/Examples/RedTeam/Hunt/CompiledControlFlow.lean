import Solidity.Backend.CompilerEndpointV2
import Solidity.Backend.Payments.EntrySuccess
import Solidity.Examples.RedTeam.Evm.Dup17
import Solidity.Semantics.RunFuel
import Solidity.Syntax.Splice
import Solidity.Taclets.Loops.LoopRun

/-!
# Compiled-control-flow hunt: loops, branches and internal calls

No new finding. Every program below that the checked entry accepts agrees with its typed run, in the
model, whose stack has no bound. Outside `Limit` its outcome also agrees with solc's legacy code; of
`Limit`, that solc refuses `wide` and `tall 1030`, and no other `tall n` was compared with it. These are single programs and the family `tall n`; the general statement is
`Solidity.Backend.compiler_endpoint_correct`.

What is said of a program `P`, from the fresh contract, over every stack `st` below the code:

* `Follows P`: accepted, an `Input`, both runs succeed in states related by `Rep`, and the code ends
  with the stack `st`;
* `Rejects P`: accepted, an `Input`, and both runs revert; neither outcome carries a state, so this
  does not speak of storage after the revert;
* `Spins P`: accepted, an `Input`, the typed run diverges and the compiled run is `.fault`, so it
  does not end normally (`.fault` also stands for a malformed step: R38 of
  `docs/feature-work/roadmap-g04-restrictions.md`);
* `Recursion.Refused P`: no branch of the v1, v2 or v3 entry accepts `P`; its typed run succeeds.

| Point | Here | Clause of `CompilerEndpoint` |
|---|---|---|
| 1. no turn, one turn, a halt in the condition | `Turns` | success; revert |
| 2. a loop that never ends | `Endless` | divergence with `.fault` |
| 3. nested loops, locals in both bodies | `Nested`; `Nested.loop_exit` for a loop that returns | success with `m'.stack = m.stack`; revert |
| 4. locals in one arm only | `Arm` | success |
| 5. a call in a condition, an index, an argument | `Inside` | success |
| 6. direct and mutual recursion | `Recursion` | R1: `compile = none` |
| 7. the limit of the stack instructions | `Limit` | success |
| 8. a revert in a nested call after a write | `Undone` | revert |

Success, revert and divergence are the cases of `AgreesExact`. Its premise `Input` is, on the core
branch that takes every accepted program here, `Sim` of the fresh world (`related`) and the bound `L
+ pushes P ≤ Lmax` (`fits`).

**Limits, already recorded.**
* The model's stack has no bound (R27, same file). `tall n` is accepted and runs, and its code holds
  `n + 1` words (`Limit.tall_height`), past the EVM's 1024 for `n ≥ 1024`. solc refuses the source
  text of `tall 1030` ("Maximum recursion depth reached during parsing").
* `DUP17` in an accepted program is `Solidity/Examples/RedTeam/Evm/Dup17.lean`; it comes from a wide
  static copy, not from many locals, which are memory cells here (`Limit.wide_shallow`).
* The v3 entry accepts one scalar recursive fixture, whose exhausted run is outside the theorem:
  `accepted` and `exhausted_no_input` of `Solidity/Backend/CompilerEndpointScalarBoundary.lean`.

**Outside source.** The bodies were compiled with solc 0.8.38 (`1835d247`), optimizer off, and run
on `@ethereumjs/evm` (Osaka). Legacy: those of `Follows` (but `Limit`) and `Refused` succeed, those
of `Rejects` revert, those of `Spins` run out of gas; it refuses `Limit.wide` ("Stack too deep").
Via-IR gives the same and runs `Limit.wide` to success; only `Inside.operands` reverts there, since
it states the order of legacy code; that the two differ is recorded in `docs/solc-alignment.md`,
"Evaluation order".
-/

namespace Solidity.HuntCompiledControlFlow

open Solidity.Evm

def C : Contract := contract!{
  uint total;
  uint count;
  mapping(uint => uint) m;
  function inc(uint x) internal returns (uint r) { r = x + 1; }
  function twice(uint x) internal returns (uint r) { uint t = inc(x); r = inc(t); }
  function bump() internal returns (uint r) { count = count + 1; r = count; }
  function gate(uint x) internal returns (bool r) { require(x < 2); r = true; }
  function find(uint n) internal returns (uint r) {
    for (uint i = 0; i < 4; i++) { for (uint j = 0; j < 4; j++) {
      uint s = i + j; if (s == n) { return 10 * i + j; } } }
    return 99; }
  function arm(uint a) internal returns (uint r) {
    uint o = a; if (o > 3) { uint x = 5; uint y = x + 1; r = y; } else { r = 1; }
    uint c; require(o == a && c == 0); }
  function low(uint x) internal { total = 9; require(x > 5); }
  function mid(uint x) internal returns (uint r) {
    count = 4; uint k = x; low(k); r = k; count = 5; }
  function fact(uint n) internal returns (uint r) {
    if (n == 0) { r = 1; } else { uint k = n; uint y = fact(n - 1); r = k * y; } }
  function even(uint n) internal returns (bool r) {
    uint k = n; if (n == 0) { r = true; } else { r = odd(n - 1); require(k == n); } }
  function odd(uint n) internal returns (bool r) {
    uint k = n; if (n != 0) { r = even(n - 1); require(k == n); } }
  function wide(uint a, uint b, uint c, uint d, uint e, uint f, uint g, uint h, uint i)
      internal returns (uint r) {
    uint n = a + b; uint o = c + d; uint p = e + f; uint q = g + h; uint s = i + a;
    uint t = b + c; uint u = d + e; uint v = f + g; uint w = h + i;
    r = a + n * 2 + o * 3 + p * 4 + q * 5 + s * 6 + t * 7 + u * 8 + v * 9 + w * 10; } }

local instance : InContract := ⟨C⟩

/-! ## What is claimed of one program -/

variable {Δ : Ctx}

def start : State C [] := freshT C 0 W_pos (wmod 0)
def base : Nat → Fin W := fun _ => wmod 0

/-- The fresh machine over the words `st` of whoever runs the code. -/
def world (st : List Word) : Machine := { Machine.init (fun _ => 0) (wmod 0) with stack := st }

theorem related (st : List Word) : Sim C 1 0 (Frag.init []) start (world st) :=
  { Sim.init C 0 W_pos (fun _ => 0) (wmod 0) rfl with }

/-- The checked entry accepts `P`, and the fresh world is an input of the result over any stack. -/
def Accepted (P : Prog C [] Δ) (r : Compiler.Compilation 0 (Frag.init []) P) : Prop :=
  Compiler.compile 0 (Frag.init []) P = some r ∧ ∀ st, r.Input 1 0 base start (world st)

/-- Both runs succeed in related states, and the code leaves the stack as it found it. -/
def Follows (P : Prog C [] Δ) : Prop :=
  ∃ r, Accepted P r ∧ ∃ o, P.run start = .ok o ∧
    ∀ st, ∃ m, run r.code (world st) = .ok m 0 ∧ m.stack = st ∧
      r.Rep (1 + Evm.Prog.pushes P) 0 base start (world st) o.st m

/-- Both runs revert. -/
def Rejects (P : Prog C [] Δ) : Prop :=
  ∃ r, Accepted P r ∧ P.run start = .error .revert ∧ ∀ st, run r.code (world st) = .revert

/-- The typed run never ends, and the compiled run neither succeeds nor reverts. -/
def Spins (P : Prog C [] Δ) : Prop :=
  ∃ r, Accepted P r ∧ P.run start = .error .diverge ∧ ∀ st, run r.code (world st) = .fault

/-- The core branch takes `P`. -/
def fits (P : Prog C [] Δ) : Bool :=
  (inFragP (Frag.init []) P).isSome && decide (1 + Evm.Prog.pushes P ≤ Lmax)

theorem accepted {P : Prog C [] Δ} (h : fits P = true) : ∃ r, Accepted P r := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨out, hP⟩ := Option.isSome_iff_exists.mp h.1
  exact ⟨.core out hP, Compiler.compile_core_some hP, fun st => ⟨related st, h.2⟩⟩

/-- How the typed run ends when every loop gets at most eight turns. -/
def ends (P : Prog C [] Δ) : Option Bool :=
  match P.runF 8 start with
  | .ok _ => some true
  | .error .revert => some false
  | _ => none

theorem follows {P : Prog C [] Δ} (h : fits P = true) (hs : ends P = some true) : Follows P := by
  obtain ⟨r, hr⟩ := accepted h
  unfold ends at hs
  split at hs <;> try cases hs
  rename_i o ho
  have hrun : P.run start = .ok o :=
    (((Prog.runF_approx 8 P start).eq (by rw [ho]; exact fun h => nomatch h)).symm.trans ho)
  exact ⟨r, hr, o, hrun, fun st => r.compile_success (hr.2 st) hrun⟩

theorem rejects {P : Prog C [] Δ} (h : fits P = true) (hs : ends P = some false) : Rejects P := by
  obtain ⟨r, hr⟩ := accepted h
  unfold ends at hs
  split at hs <;> try cases hs
  rename_i ho
  have hrun : P.run start = .error .revert :=
    (((Prog.runF_approx 8 P start).eq (by rw [ho]; exact fun h => nomatch h)).symm.trans ho)
  refine ⟨r, hr, hrun, fun st => ?_⟩
  rcases r.correct_exact (hr.2 st) with ⟨_, _, h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · rw [hrun] at h; cases h
  · exact h
  · rw [hrun] at h; cases h

theorem spins {P : Prog C [] Δ} (h : fits P = true) (hs : P.run start = .error .diverge) :
    Spins P := by
  obtain ⟨r, hr⟩ := accepted h
  refine ⟨r, hr, hs, fun st => ?_⟩
  rcases r.correct_exact (hr.2 st) with ⟨_, _, h, _⟩ | ⟨h | ⟨_, h⟩, _⟩ | ⟨_, h⟩
  all_goals first | exact h | (rw [hs] at h; cases h)

/-! ## 1. A loop of no turn, of one turn, and one that halts in its condition -/
namespace Turns

def zero := (sol{
  uint i = 3; while (i < 3) { uint x = 1; i = i + x; total = 7; }
  require(i == 3 && total == 0); } : Prog C [] _)
theorem zero_follows : Follows zero := follows (by decide +kernel) (by decide +kernel)

def once := (sol{
  uint i = 2; while (i < 3) { uint x = 1; i = i + x; total = total + 7; }
  require(i == 3 && total == 7); } : Prog C [] _)
theorem once_follows : Follows once := follows (by decide +kernel) (by decide +kernel)

/-- `do … while` runs its body before the first test. -/
def doOnce := (sol{
  uint i = 5; do { i = i + 1; } while (i < 3); require(i == 6); } : Prog C [] _)
theorem doOnce_follows : Follows doOnce := follows (by decide +kernel) (by decide +kernel)

/-- The condition divides by zero before the first turn. -/
def haltFirst := (sol{ uint i; while (10 / i > 0) { i = i + 1; } } : Prog C [] _)
theorem haltFirst_rejects : Rejects haltFirst := rejects (by decide +kernel) (by decide +kernel)

/-- The condition divides by zero after two turns, which wrote storage. -/
def haltLater := (sol{
  uint i = 2; while (10 / i > 0) { total = total + 1; i = i - 1; } } : Prog C [] _)
theorem haltLater_rejects : Rejects haltLater := rejects (by decide +kernel) (by decide +kernel)

/-- The condition is a call whose body reverts at the third test. -/
def haltCall := (sol{ uint i; while (gate(i)) { i = i + 1; } } : Prog C [] _)
theorem haltCall_rejects : Rejects haltCall := rejects (by decide +kernel) (by decide +kernel)

end Turns

/-! ## 2. A loop that never ends -/
namespace Endless

open Lean Elab Tactic in
/-- `Eq.refl`, compared by the kernel alone. -/
local elab "kernel_refl" : tactic => do
  let goal ← getMainGoal
  let some (_, left, _) := (← instantiateMVars (← goal.getType)).eq?
    | throwError "kernel_refl: not an equation"
  goal.assign (← Meta.mkEqRefl left)

/-- A loop whose turn comes back to the state it started from never ends. -/
theorem diverges {Γ₁ : Ctx} {σ : State C []} {a : LoopAnn C []} {c : Val C [] .bool}
    {body : Prog C [] Γ₁} {P : Prog C [] Δ} (hc : c.evalT σ = .ok true)
    (hb : (body.runF 8 σ).map (fun o => (⟨o.st.drop body.ext, (List.prefix_refl _).trans o.ext⟩ :
      Solidity.Out C σ.H [])) = .ok ⟨σ, List.prefix_refl _⟩) :
    (Prog.cons (.loop a c body) P).run σ = .error .diverge := by
  have hd : body.runF 8 σ = body.run σ := (Prog.runF_approx 8 body σ).eq fun h => by
    rw [h] at hb; cases hb
  rw [hd] at hb
  refine Prog.run_cons_error ((Stmt.run_loop σ a c body).trans ?_)
  exact Taclets.LoopRun.run_of_fixed (Taclets.LoopRun.step_of hc hb)

def bare := (sol{ while (true) { } total = 1; } : Prog C [] _)
theorem bare_spins : Spins bare := spins (by decide +kernel) (diverges rfl rfl)

/-- Every turn declares locals, runs an inner loop to its end and takes a branch. -/
def busy := (sol{
  while (total == 0) {
    uint x; uint j;
    while (j < 2) { uint y = j; x = x + y; j = j + 1; }
    if (x == 5) { total = 1; } else { uint z = x; count = z - 1; } }
  total = 1; } : Prog C [] _)
theorem busy_spins : Spins busy :=
  spins (by decide +kernel) (diverges (by kernel_refl) (by kernel_refl))

end Endless

/-! ## 3. Nested loops with locals in both bodies -/
namespace Nested

/-- A supported loop (`inFragP`) whose typed run returns `.ok` leaves the stack as it found it, on
every related machine (`Sim`) and in any context: an inner loop too. The elaborator turns `break`,
`continue` and `return` into flags and tests, so a loop with them is of this form; `continue` skips
the rest of a turn and does not end the loop (`jumps`). A loop may also revert (`stops`). -/
theorem loop_exit {C : Contract} {Γ Γ₁ : Ctx} {L b : Nat} {F F' : Frag Γ} {σ : State C Γ}
    {m : Machine} {a : LoopAnn C Γ} {c : Val C Γ .bool} {body : Prog C Γ Γ₁}
    (hP : inFragP F (Prog.cons (.loop a c body) .nil) = some F') (hm : Sim C L b F σ m)
    {o : Solidity.Out C σ.H Γ} (ho : (Prog.cons (.loop a c body) .nil).run σ = .ok o) :
    ∃ m', run [.loop (compileVal b c) (compileProg b body)] m = .ok m' 0 ∧ m'.stack = m.stack :=
  have ⟨m', h, hst, _⟩ := (Compiler.Compilation.core (b := b) F' hP).compile_success
    (L := L) (frame := 0) (base := base) ⟨hm, hm.bound⟩ ho
  ⟨m', h, hst⟩

/-- A local without initializer is zero again in every turn, and the outer local survives. -/
def through := (sol{
  uint a = 11; uint i;
  while (i < 3) {
    uint x; uint j;
    while (j < 2) { uint y; y = y + 1; x = x + y; j = j + 1; }
    require(x == 2); total = total + x; i = i + 1; }
  uint z; require(a == 11 && total == 6 && z == 0); } : Prog C [] _)
theorem through_follows : Follows through := follows (by decide +kernel) (by decide +kernel)

/-- `break` out of the inner body, `continue` and `break` in the outer one, past their locals. -/
def jumps := (sol{
  uint a = 11; uint s;
  for (uint i = 0; i < 5; i++) {
    uint p = i;
    if (p == 1) { uint q = 9; s = s + q; continue; }
    for (uint j = 0; j < 4; j++) { uint r = i + j; if (r == 3) { break; } s = s + 1; }
    if (p == 3) { uint t = 100; s = s + t; break; } }
  uint z; require(a == 11 && s == 113 && z == 0); } : Prog C [] _)
theorem jumps_follows : Follows jumps := follows (by decide +kernel) (by decide +kernel)

/-- `return` out of both loops of a callee, and the way past both. -/
def leaves := (sol{
  uint a = 11; uint x = find(4); uint y = find(20);
  require(a == 11 && x == 13 && y == 99); } : Prog C [] _)
theorem leaves_follows : Follows leaves := follows (by decide +kernel) (by decide +kernel)

/-- A revert in the inner body, after turns that wrote storage. -/
def stops := (sol{
  uint i; while (i < 3) { uint j; while (j < 3) { uint y = i + j; total = y; require(y < 3); j++; }
    i++; } } : Prog C [] _)
theorem stops_rejects : Rejects stops := rejects (by decide +kernel) (by decide +kernel)

end Nested

/-! ## 4. A branch that declares locals in one arm only -/
namespace Arm

/-- One call takes each arm. -/
def both := (sol{ uint p = arm(11); uint q = arm(1); require(p == 6 && q == 1); } : Prog C [] _)
theorem both_follows : Follows both := follows (by decide +kernel) (by decide +kernel)

/-- No `else`; the next local takes the cell the arm's one had, and starts at zero. -/
def alone := (sol{
  uint a = 11; if (a > 3) { uint x = 5; x = x + 1; total = x; }
  uint c; require(a == 11 && total == 6 && c == 0); } : Prog C [] _)
theorem alone_follows : Follows alone := follows (by decide +kernel) (by decide +kernel)

end Arm

/-! ## 5. A call inside a condition, an index and an argument -/
namespace Inside

/-- As the condition of a branch, a loop and a conditional expression. -/
def condition := (sol{
  uint a = 11; uint s; if (inc(2) == 3) { s = 5; }
  while (bump() < 4) { uint t = s; s = t + 1; }
  uint x = inc(2) == 3 ? bump() : twice(bump());
  require(a == 11 && s == 8 && count == 5 && x == 5); } : Prog C [] _)
theorem condition_follows : Follows condition := follows (by decide +kernel) (by decide +kernel)

/-- An operand that is not evaluated makes no call. -/
def short := (sol{
  bool b = false && bump() == 1; if (true || bump() == 1) { total = 1; }
  require(!b && count == 0 && total == 1); } : Prog C [] _)
theorem short_follows : Follows short := follows (by decide +kernel) (by decide +kernel)

/-- As an index; the right side of an assignment runs first. -/
def index := (sol{
  m[inc(2)] = 7; m[bump()] = bump(); uint x = m[twice(1)];
  require(x == 7 && m[2] == 1 && count == 2); } : Prog C [] _)
theorem index_follows : Follows index := follows (by decide +kernel) (by decide +kernel)

/-- As an argument, three deep, with a caller's local that has the callee's names. -/
def argument := (sol{
  uint r = 100; uint x = 50; uint t = inc(twice(inc(x)));
  require(r == 100 && x == 50 && t == 54); } : Prog C [] _)
theorem argument_follows : Follows argument := follows (by decide +kernel) (by decide +kernel)

/-- The legacy schedule: the right operand of `+` runs first. -/
def operands := (sol{ uint x = bump() * 10 + bump(); require(x == 21); } : Prog C [] _)
theorem operands_follows : Follows operands := follows (by decide +kernel) (by decide +kernel)

end Inside

/-! ## 6. Recursion -/
namespace Recursion

/-- No branch of the v3 entry accepts `P`, though its typed run succeeds. -/
def Refused (P : Prog C [] Δ) : Prop :=
  Backend.Passes.CompilerV3.compile 0 (Frag.init []) P = none ∧ ends P = some true

/-- What v3 refuses, the entry of the endpoint theorem refuses. -/
theorem refused_v1 {P : Prog C [] Δ} (h : Refused P) :
    Compiler.compile 0 (Frag.init []) P = none := by
  cases hr : Compiler.compile 0 (Frag.init []) P with
  | none => rfl
  | some r => exact absurd (h.1.symm.trans (Backend.Passes.CompilerV3.compile_of_v1 hr)) nofun

def direct := (sol{ uint x = fact(4); require(x == 24); } : Prog C [] _)
theorem direct_refused : Refused direct :=
  ⟨Option.isNone_iff_eq_none.mp (by decide +kernel), by decide +kernel⟩

/-- Each frame requires after its call that its own local is unchanged. -/
def mutual_ := (sol{ bool x = even(4); bool y = even(3); require(x && !y); } : Prog C [] _)
theorem mutual_refused : Refused mutual_ :=
  ⟨Option.isNone_iff_eq_none.mp (by decide +kernel), by decide +kernel⟩

end Recursion

/-! ## 7. The limit of the stack instructions -/
namespace Limit

open Examples.RedTeam.Evm.Dup17 (beyond16)

/-- Nine parameters, a result and nine locals, all in scope at the last statement of `wide`. -/
def wide := (sol{
  uint a = 11; uint x = wide(1, 2, 3, 4, 5, 6, 7, 8, 9); require(a == 11 && x == 601); } :
    Prog C [] _)
theorem wide_follows : Follows wide := follows (by decide +kernel) (by decide +kernel)

/-- Locals are memory cells, so the code needs no deep `DUP` or `SWAP`. -/
theorem wide_shallow : (compileProg 0 wide).any beyond16 = false := by decide +kernel

/-- `total + (total + … )` with `n` additions. -/
def nest : Nat → Val C [] .uint
  | 0 => .read (.root "total" rfl)
  | n + 1 => .binop .add rfl rfl (.read (.root "total" rfl)) (nest n)

def tall (n : Nat) : Prog C [] [] :=
  .cons (.assign (.root "count" rfl) (.val (nest n))) .nil

theorem nest_in (n : Nat) : valIn (Frag.init []) (nest n) = true := by
  induction n with
  | zero => decide
  | succ n ih => simp only [nest, valIn, ih]; decide

theorem nest_value (n : Nat) : (nest n).evalT start = (nest 0).evalT start := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nest, Val.evalT] at ih ⊢; rw [ih]; rfl

theorem tall_follows (n : Nat) : Follows (tall n) := by
  refine follows ?_ (Eq.trans (b := ends (tall 0)) ?_ (by decide +kernel))
  · simp only [fits, tall, inFragP, inFrag, assignIn, locIn, nest_in, Frag.guard, Bool.and_true,
      Evm.Prog.pushes, Evm.Stmt.pushes, if_true, Option.isSome_some, Bool.true_and]
    exact (by decide : decide (1 + (0 + 0) ≤ Lmax) = true)
  · have h : (tall n).runF 8 start = (tall 0).runF 8 start := by
      simp only [Prog.runF_eq, tall, Prog.runFC, Stmt.runFC, TRun.seq, TRun.assign, Src.valueT,
        nest_value n]
    unfold ends
    rw [h]

theorem nest_height (n : Nat) (rest : List Instr) (m : Machine) :
    ∃ m', run ((compileVal 0 (nest n) ++ rest).take (2 * (n + 1))) m = .ok m' 0 ∧
      m'.stack.length = m.stack.length + (n + 1) := by
  induction n generalizing rest m with
  | zero => exact ⟨_, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨m', h, hl⟩ := ih (binTail .uint .add ++ rest)
      { m with stack := .val (m.store.cells (rootSlot C "total")) :: m.stack }
    refine ⟨m', ?_, by rw [hl]; simp only [List.length_cons]; omega⟩
    rw [← h]
    simp only [nest, compileVal, compileLoc, List.append_assoc, List.cons_append, List.nil_append,
      show 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 by omega, List.take_succ_cons]
    rfl

/-- The code of `tall n` brings an empty stack to `n + 1` words: `1025` for `tall 1024`, one more
than an EVM stack holds. The model's stack has no bound. -/
theorem tall_height (n : Nat) : ∃ k m,
    run ((compileProg 0 (tall n)).take k) (world []) = .ok m 0 ∧ m.stack.length = n + 1 := by
  obtain ⟨m, h, hl⟩ := nest_height n [.push (.slot (rootSlot C "count")), .sstore] (world [])
  refine ⟨2 * (n + 1), m, Eq.trans ?_ h, by rw [hl]; exact Nat.zero_add _⟩
  simp only [tall, compileProg, compileStmt, assignCode, compileLoc, List.append_assoc,
    List.append_nil, List.cons_append, List.nil_append]

end Limit

/-! ## 8. A revert in a nested call after storage writes -/
namespace Undone

def nested := (sol{ total = 3; uint r = mid(1); total = r; } : Prog C [] _)
theorem nested_rejects : Rejects nested := rejects (by decide +kernel) (by decide +kernel)

/-- The same calls when the inner `require` holds. -/
def passes := (sol{
  total = 3; uint r = mid(7); require(r == 7 && total == 9 && count == 5); } : Prog C [] _)
theorem passes_follows : Follows passes := follows (by decide +kernel) (by decide +kernel)

/-- The second turn reverts, after a turn that ran to its end. -/
def turn := (sol{
  uint i = 7; while (i > 0) { uint r = mid(i); m[i] = r; i = i - 6; } } : Prog C [] _)
theorem turn_rejects : Rejects turn := rejects (by decide +kernel) (by decide +kernel)

end Undone

open Lean Elab Command in
run_elab do
  for target in [``Turns.zero_follows, ``Turns.once_follows, ``Turns.doOnce_follows,
      ``Turns.haltFirst_rejects, ``Turns.haltLater_rejects, ``Turns.haltCall_rejects,
      ``Endless.diverges, ``Endless.bare_spins, ``Endless.busy_spins, ``Nested.through_follows,
      ``Nested.jumps_follows, ``Nested.leaves_follows, ``Nested.stops_rejects,
      ``Arm.both_follows, ``Nested.loop_exit, ``Arm.alone_follows, ``Inside.condition_follows,
      ``Inside.short_follows, ``Inside.index_follows, ``Inside.argument_follows,
      ``Inside.operands_follows, ``Recursion.refused_v1, ``Recursion.direct_refused,
      ``Recursion.mutual_refused, ``Limit.wide_follows, ``Limit.wide_shallow, ``Limit.nest_in,
      ``Limit.nest_value, ``Limit.tall_follows, ``Limit.nest_height, ``Limit.tall_height,
      ``Undone.nested_rejects, ``Undone.passes_follows, ``Undone.turn_rejects] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntCompiledControlFlow
