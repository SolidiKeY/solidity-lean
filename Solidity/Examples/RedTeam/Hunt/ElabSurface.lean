import Solidity.Calculus.Blocks
import Solidity.Calculus.Logic
import Solidity.Examples.Semantics.Surface.ElabCompare

/-!
# Surface elaborator hunt: loops, against production and solc

## Finding: renaming a local captures the bound variable of an invariant (`captured_false`)

**Claim.** `Solidity/Syntax/Elab/Context.lean`, `freshenBlocks`: a block's locals are "renamed
apart", so an accepted loop keeps the invariant that its source states.

**Witness.** In `{ uint t = 5; while (t > 2) … } uint t = 1;` the first `t` is renamed `t_1`. The
clause `\forall uint t_1; t < 6` then reads `\forall uint t_1; t_1 < 6`: `t`, `5` at the loop, has
become the bound variable, and the clause is false (`captured_false`). With the bound variable
called `z` it holds (`renamed_holds`). `elabLowered` accepts the same wrong clause
(`capturedSurface_false`, against `renamedSurface_holds`). An inlined callee has the same fault in
both: its parameter becomes `se1`, and `\forall uint se1` captures it (`inlined_captured`).

**Culprit.** `RawInv.rename` renames under `\forall` without a capture check, and the fresh names do
not avoid the bound variable. For a block, `freshenBlocks` avoids the names of `RawStmt.namesList`,
which reads a clause through `RawInv.exprs` (`Solidity/Syntax/Raw.lean`), and that drops the
variable of `\forall`: it is avoided only when something else names it. For a callee, the counter of
fresh names starts past the caller's block (`RawStmt.maxIdxs`), and the callee's names are not
scanned.

**Outside source.** solc 0.8.38 accepts the witness, with a shadowing warning, and gives the comment
no meaning. That the name of a bound variable does not matter is the usual rule for `\forall`.

**Limits.** Only quantified clauses are affected: no run changes, since runs ignore annotations, and
the loop rules stay sound for the clause that they are given. That clause is not the written one.

**Suggested fix** (not tried). Make `RawInv.rename` rename a bound variable that is a target of the
renaming, which covers both paths.

## Comparison: no other wrong result

`Corpus` has programs for eight items. Each is elaborated by `production` and `surface`
(`ElabCompare`: the body in its own frame) and as a block by `elabProgS` and `elabLowered`, then
run for `n` from `0` to `4` against the results of solc 0.8.38's code (`solc`, below). This is
evaluation, not a kernel proof: `elabStmtP` is `partial`. solc's rules, and what the elaborators do:

1. `continue` in a `for` runs the update, then the condition. Followed.
2. `break` leaves the innermost loop and skips its update; `return` leaves all of them. Followed in
   a function's frame; a block outside a function refuses `return`.
3. A local lives to the end of its block, is zero again at each turn, and may shadow with a warning.
   Followed; shadowing a local in scope or a state variable is refused.
4. `try` inside a loop may hold loops and jumps. Followed without jumps; any jump there is refused,
   even one of a loop inside the `try`.
   The surface also refuses a `return` inside any `try`, as `ElabCompare` records.
5. `unchecked` wraps the arithmetic written in it, conditions, updates and `return` included, and
   nothing after it. Followed; `++` or `--` inside an expression there is refused.
6. A condition runs again at each turn, its effects included, and `&&` and `||` skip their right
   side. Followed in `if` and in a `while` without annotations; an effect or a call in the condition
   of an annotated `while`, a `for` or a `do … while` is refused.
7. A return variable keeps the value it had at the `break`, and `return e` overwrites it. Followed.
8. A comment above a loop has no effect. Followed by the runs; for its meaning see the finding.
   `ElabCompare` records that production adds `flag || !flag` and the surface does not.
-/

namespace Solidity.HuntElabSurface

/-! ### The finding -/

open Lean Elab Term in
/-- `spliced[C] b`: the program that `b : Except String (Blk C [])` computes, quoted and checked by
the kernel as `sol[C]{ … }` is. -/
elab "spliced[" c:term "] " b:term:max : term =>
  elabAgainst c fun q => `(($b : Except String (Blk $c [])).map fun b => (Prog.quoteShared $q b.2).1)

def C : Contract := contract!{
  uint total;
  function bad(uint n) internal returns (uint r) {
    /// @custom:key invariant \forall uint se1; n < 6
    while (r < n) { r = r + 1; } }
  function good(uint n) internal returns (uint r) {
    /// @custom:key invariant \forall uint z; n < 6
    while (r < n) { r = r + 1; } }
}

/-- The invariant says `t < 6` for every `t_1`; the second `t` makes `freshenBlocks` rename the
first one. -/
def written : List RawStmt := sol_raw!{
  { uint t = 5;
    /// @custom:key invariant \forall uint t_1; t < 6
    while (t > 2) { t = t - 1; } }
  uint t = 1; total = t; }

/-- The same program and clause, its unused bound variable called `z`. -/
def control : List RawStmt := sol_raw!{
  { uint t = 5;
    /// @custom:key invariant \forall uint z; t < 6
    while (t > 2) { t = t - 1; } }
  uint t = 1; total = t; }

/-- What `elabLowered` makes of a block, as a sequence of one statement. -/
def lowered (ss : List RawStmt) : Except String (Blk C []) :=
  (elabLowered C ss).map fun s => ⟨_, .cons s .nil⟩

def captured := (spliced[C] (elabProgS C written) : Prog C [] _)
def renamed := (spliced[C] (elabProgS C control) : Prog C [] _)
def capturedSurface := (spliced[C] (lowered written) : Prog C [] _)
def renamedSurface := (spliced[C] (lowered control) : Prog C [] _)

/-- The quantified clauses of the first loop that a run of the sequence reaches from `σ`, in at most
`k` statements, said of the state it is reached in, as the loop rules read them (`LoopQ.toFml`);
`none` when it finds no loop with an invariant. A block is entered for good: what follows it in the
sequence is not searched. Any other statement is run as one step, so a loop inside a branch or a call
is not seen. -/
def atLoop {C : Contract} : Nat → {Γ Γ' : Ctx} → State C Γ → Prog C Γ Γ' → Option Prop
  | k + 1, _, _, σ, .cons s P =>
    match s with
    | .loop (.inv _ _ _ qs) _ _ => some (∀ q ∈ qs, holds σ q.toFml)
    | .block b => atLoop k σ b
    | s => match s.run σ with
      | .ok o => atLoop k o.st P
      | .error _ => none
  | _, _, _, _, _ => none

/-- Expected: the loop is reached with `t` at `5`, and the clause holds there. -/
theorem renamed_holds : ∃ φ, atLoop 9 (State.init C) renamed = some φ ∧ φ :=
  ⟨_, rfl, fun | _, .head _ => fun _ => rfl⟩

/-- Actual: the loop is reached, and the clause with the bound variable called `t_1` is false
there: the proof takes `6` for `t_1`. -/
theorem captured_false : ∃ φ, atLoop 9 (State.init C) captured = some φ ∧ ¬ φ :=
  ⟨_, rfl, fun h => by cases h _ (.head _) (Examples.SurfaceElab.seedPrim 6 .uint)⟩

theorem renamedSurface_holds : ∃ φ, atLoop 9 (State.init C) renamedSurface = some φ ∧ φ :=
  ⟨_, rfl, fun | _, .head _ => fun _ => rfl⟩

theorem capturedSurface_false : ∃ φ, atLoop 9 (State.init C) capturedSurface = some φ ∧ ¬ φ :=
  ⟨_, rfl, fun h => by cases h _ (.head _) (Examples.SurfaceElab.seedPrim 6 .uint)⟩

/-- The position of a variable in its context, the innermost first. -/
def depth {Γ : Ctx} {β : _} : Idx Γ β → Nat
  | .here => 0
  | .there i => depth i + 1

/-- If the first call's body starts with a loop of one quantified clause that compares a variable on
the left, the position of that variable: `0` is the bound one, then the callee's result and its
parameter. As in `atLoop`, what follows a block is not searched. -/
def readsLeft : Nat → {Γ Γ' : Ctx} → Prog C Γ Γ' → Option Nat
  | k + 1, _, _, .cons s P =>
    match s with
    | .call _ _ _ (.cons (.loop (.inv _ _ _
        [.all _ _ (.val (.binop _ _ _ (.simple (.local i)) _))]) _ _) _) => some (depth i)
    | .call .. => none
    | .block b => readsLeft k b
    | _ => readsLeft k P
  | _, _, _, _ => none

def callsBad : List RawStmt := sol_raw!{ uint y = bad(3); }
def callsGood : List RawStmt := sol_raw!{ uint y = good(3); }

/-- An inlined callee's parameter is captured by `\forall uint se1` in both elaborators; under
`\forall uint z` the clause is there in both and reads the parameter. -/
theorem inlined_captured :
    readsLeft 9 (spliced[C] (elabProgS C callsBad) : Prog C [] _) = some 0 ∧
    readsLeft 9 (spliced[C] (lowered callsBad) : Prog C [] _) = some 0 ∧
    readsLeft 9 (spliced[C] (elabProgS C callsGood) : Prog C [] _) = some 2 ∧
    readsLeft 9 (spliced[C] (lowered callsGood) : Prog C [] _) = some 2 := by decide +kernel

/-! ### The comparison -/

/-- `tick` and `plain`, then the programs of each item. -/
def Corpus : Contract := contract!{
  uint total;
  uint aux;
  uint out;
  function tick(uint k) internal returns (uint r) {
    total = total * 10 + k; r = total; }
  function plain(uint x) public returns (uint r) {
    require(x != 3); total = total + 100; r = x + 1; }
  -- 1. `continue` in a `for` whose update has effects
  function contUpdate(uint n) public returns (uint r) {
    uint i; for (; i < n; total += i++) { if (i == 1) { continue; } if (i == 4) { break; }
      r = r * 10 + i; } aux = i; }
  function contBlock(uint n) public returns (uint r) {
    for (uint i = 0; i < n; r = r + aux++) { i++; { if (i == 3) { continue; } } aux = aux + 2; } }
  function contNested(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) { for (uint j = 0; j < 3; j++) { if (j == i) { continue; }
      r = r * 10 + j; } if (i == 1) { continue; } total += r; } }
  -- 2. `break` and `return` from nested loops
  function nestedExit(uint n) public returns (uint r) {
    for (uint i = 0; i < 4; i++) { for (uint j = 0; j < 4; j++) { if (j == n) { break; }
      if (i + j == n + 2) { return r + 1000; } r++; } total = total * 10 + i; } r = r + 500; }
  function returnInner(uint n) public returns (uint) {
    uint k; while (k < 9) { do { k++; if (k == n) { return k * 7; } if (k % 3 == 0) { break; }
      } while (true); total++; } return k; }
  function returnSkipsUpdate(uint n) public returns (uint r) {
    for (uint i = 0; i < 3; total = tick(i) + 1) { i++; for (;;) { if (i == n) { return total; }
      break; } } r = 5; }
  function returnTwoLoops(uint n) public returns (uint r) {
    uint i; while (i++ < n) { for (uint j = i; j < 4; j += i) { if (j == 2) { continue; }
      if (j == 3) { return r * 100 + i; } r += j; } } aux = i; }
  -- 3. shadowed names, block scopes
  function siblingBlocks(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) { uint t = i; { uint u = t + 1; r += u; } { uint u = t * 2;
      r += u; } } uint t = 3; r += t; }
  function branchScopes(uint n) public returns (uint r) {
    while (r < n) { uint t = 1; if (r == 2) { uint u = 4; r += u; } else { uint u = 1; r += u; }
      r += t; } uint u = r; total = u; }
  function freshEachTurn(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) { bool b; if (b) { r += 100; } b = true; if (b) { r++; } } }
  function contPastLocals(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) { uint t = 2; if (i == 1) { uint u = 5; if (u > t) { continue; }
      } r += t; } { uint t = 9; r += t; } }
  function shadowCounter(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) { uint i = 3; r += i; } }
  function shadowState(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) { uint total = i; r += total; } total = 6; }
  -- 4. `try` inside a loop
  function tryInLoop(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) { try this.plain(i) returns (uint v) { r += v; } catch { r += 50;
      } } }
  function loopsInTry(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) { try this.plain(i) returns (uint v) {
      for (uint j = 0; j < v; j++) { r++; } } catch { while (r < 40) { r += 7; } } } }
  function breakInTry(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) { try this.plain(i) returns (uint v) { r += v; } catch { break; }
      } }
  function innerBreakInTry(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) { try this.plain(i) returns (uint v) {
      for (uint j = 0; j < v; j++) { if (j == 1) { break; } r++; } } catch { r = 40; } } }
  function returnInTry(uint n) public returns (uint r) {
    try this.plain(n) returns (uint v) { for (uint j = 0; j < 9; j++) { if (j == v) { return 5; }
      } } catch { r = 40; } total++; }
  -- 5. `unchecked` inside and around loops
  function uncheckedBody(uint n) public returns (uint r) {
    for (uint i = 0; i < 3; i++) { unchecked { if (i == n) { continue; } r -= 1; } r = r - 1; } }
  function uncheckedAround(uint n) public returns (uint r) {
    unchecked { for (uint i = 0; i < n; i++) { r−−; } } r = r + 1; }
  function uncheckedReturn(uint n) public returns (uint r) {
    unchecked { for (uint i = 0; i < 4; i++) { if (i == n) { return r - 5; } } } }
  function uncheckedTest(uint n) public returns (uint r) {
    for (uint i = 0; i < n; i++) { unchecked { if (r - 1 > 5) { r += 3; continue; } } r += 1; } }
  function uncheckedInner(uint n) public returns (uint r) {
    for (uint i = 0; i < 3; i++) { unchecked { for (uint j = 0; j < 3; j++) { if (j == n) { break;
      } r -= 1; } } if (i == 1) { r = r + 1; } } }
  function uncheckedDec(uint n) public returns (uint r) {
    unchecked { uint i = n; while (i−− > 0) { r += 2; } r = i; } }
  -- 6. conditions with `++`, `--` or a call
  function postIncrement(uint n) public returns (uint r) {
    uint i; while (i++ < n) { if (i == 2) { continue; } r = r * 10 + i; } total = i; }
  function shortCircuit(uint n) public returns (uint r) {
    uint i = n; uint j; while (i > 0 && j++ < 3) { i−−; r++; } total = j; aux = i; }
  function callInCondition(uint n) public returns (uint r) {
    while (tick(1) < 200 && r < n) { r++; } }
  function incrementInIf(uint n) public returns (uint r) {
    uint i; while (i++ < n) { if (i++ == 2) { continue; } if (i > 5) { return i; } r += i; }
      total = i; }
  function orIncrement(uint n) public returns (uint r) {
    uint i; while (i < 6) { if (i++ == n || i++ == 3) { r += 10; continue; } r += i; } aux = i; }
  function decrementCondition(uint n) public returns (uint r) {
    uint i = n; while (i−− > 0) { r += 2; } r = i; }
  function forCondition(uint n) public returns (uint r) {
    for (uint i = 0; i++ < n; ) { r = r * 10 + i; } }
  function doCondition(uint n) public returns (uint r) {
    uint i; do { r = r * 10 + i; } while (i++ < n); total = i; }
  function forCallCondition(uint n) public returns (uint r) {
    for (uint i; tick(i) < 50; i++) { if (i == n) { continue; } r += i; } }
  -- 7. return values set before a `break`
  function setThenBreak(uint n) public returns (uint r) {
    while (true) { r = 7; if (n > 2) { break; } r = 8; n++; } }
  function returnOrBreak(uint n) public returns (uint r) {
    for (uint i = 0; i < 9; i++) { r = i * 3; if (i == n) { return r; } if (i == 4) { break; } }
      r++; }
  function doWhileExits(uint n) public returns (uint r) {
    do { r = 5; if (n == 0) { break; } r = 6; if (n == 1) { continue; } r = 9; if (n == 2) {
      return 11; } } while (n > 7); r += 20; }
  function breakInBlock(uint n) public returns (uint r) {
    while (true) { r = n; { r += 1; if (n > 1) { { break; } } r += 1; } return r; } r *= 2; }
  -- 8. annotated loops
  function annotatedFor(uint n) public returns (uint r) {
  /// @custom:key invariant r <= 1
  for (uint i = 0; i < n; i++) {
    if (i == 1) { continue; } r += i; } }
  function annotatedUnchecked(uint n) public returns (uint r) {
    unchecked {
    /// @custom:key invariant r - 1 <= n
    while (r < n) { r = r + 1; } } }
  function annotatedJumps(uint n) public returns (uint r) {
  /// @custom:key invariant n <= 1
  /// @custom:key decreases n - r
  while (r < n) {
    uint t = r; if (t == 2) { continue; } r++; if (r == 2) { return 8; } } }
  function annotatedOuterCounter(uint n) public returns (uint r) {
    unchecked { uint i;
    /// @custom:key invariant r - 1 <= n
    /// @custom:key decreases n - i
    for (i = 0; i < n; i++) { r−−; if (i == 2) { break; } } r -= i; } }
  function annotatedEffect(uint n) public returns (uint r) {
    uint i;
    /// @custom:key invariant r <= 100
    while (i++ < n) { r += i; } }
}

/-- What solc 0.8.38's code leaves (legacy and `--via-ir`, each called on fresh storage with
`n` from `0` to `4`): the returned word, then `total` and `aux`; `-k` is `2^256 - k`. -/
def solc : List (String × String) := [
  ("contUpdate", "0/0/0 0/0/1 0/1/2 2/3/3 23/6/4"),
  ("contBlock", "0/0/0 2/0/3 7/0/6 13/0/7 22/0/10"),
  ("contNested", "0/0/0 12/12/0 1202/12/0 120201/120213/0 120201012/120321225/0"),
  ("nestedExit", "500/123/0 1003/12/0 1007/12/0 1011/12/0 1015/12/0"),
  ("returnInner", "9/3/0 7/0/0 14/0/0 21/0/0 28/1/0"),
  ("returnSkipsUpdate", "5/234/0 0/0/0 2/2/0 23/23/0 5/234/0"),
  ("returnTwoLoops", "0/0/1 101/0/0 101/0/0 101/0/0 101/0/0"),
  ("siblingBlocks", "3/0/0 4/0/0 8/0/0 15/0/0 25/0/0"),
  ("branchScopes", "0/0/0 2/2/0 2/2/0 7/7/0 7/7/0"),
  ("freshEachTurn", "0/0/0 1/0/0 2/0/0 3/0/0 4/0/0"),
  ("contPastLocals", "9/0/0 11/0/0 11/0/0 13/0/0 15/0/0"),
  ("shadowCounter", "0/0/0 3/0/0 6/0/0 9/0/0 12/0/0"),
  ("shadowState", "0/6/0 0/6/0 1/6/0 3/6/0 6/6/0"),
  ("tryInLoop", "0/0/0 1/100/0 3/200/0 6/300/0 56/300/0"),
  ("loopsInTry", "0/0/0 1/100/0 3/200/0 6/300/0 41/300/0"),
  ("breakInTry", "0/0/0 1/100/0 3/200/0 6/300/0 6/300/0"),
  ("innerBreakInTry", "0/0/0 1/100/0 2/200/0 3/300/0 40/300/0"),
  ("returnInTry", "5/100/0 5/100/0 5/100/0 40/1/0 5/100/0"),
  ("uncheckedBody", "-4/0/0 -4/0/0 -4/0/0 -6/0/0 -6/0/0"),
  ("uncheckedAround", "1/0/0 revert -1/0/0 -2/0/0 -3/0/0"),
  ("uncheckedReturn", "-5/0/0 -5/0/0 -5/0/0 -5/0/0 0/0/0"),
  ("uncheckedTest", "0/0/0 3/0/0 4/0/0 5/0/0 6/0/0"),
  ("uncheckedInner", "1/0/0 -2/0/0 -5/0/0 -8/0/0 -8/0/0"),
  ("uncheckedDec", "-1/0/0 -1/0/0 -1/0/0 -1/0/0 -1/0/0"),
  ("postIncrement", "0/1/0 1/2/0 1/3/0 13/4/0 134/5/0"),
  ("shortCircuit", "0/0/0 1/1/0 2/2/0 3/3/0 3/4/1"),
  ("callInCondition", "0/1/0 1/11/0 2/111/0 3/1111/0 3/1111/0"),
  ("incrementInIf", "0/1/0 2/3/0 2/3/0 6/5/0 6/5/0"),
  ("orIncrement", "25/0/7 18/0/6 24/0/7 18/0/6 29/0/7"),
  ("decrementCondition", "revert revert revert revert revert"),
  ("forCondition", "0/0/0 1/0/0 12/0/0 123/0/0 1234/0/0"),
  ("doCondition", "0/1/0 1/2/0 12/3/0 123/4/0 1234/5/0"),
  ("forCallCondition", "3/123/0 2/123/0 1/123/0 3/123/0 3/123/0"),
  ("setThenBreak", "7/0/0 7/0/0 7/0/0 7/0/0 7/0/0"),
  ("returnOrBreak", "0/0/0 3/0/0 6/0/0 9/0/0 12/0/0"),
  ("doWhileExits", "25/0/0 26/0/0 11/0/0 29/0/0 29/0/0"),
  ("breakInBlock", "2/0/0 3/0/0 6/0/0 8/0/0 10/0/0"),
  ("annotatedFor", "0/0/0 0/0/0 0/0/0 2/0/0 5/0/0"),
  ("annotatedUnchecked", "0/0/0 1/0/0 2/0/0 3/0/0 4/0/0"),
  ("annotatedJumps", "0/0/0 1/0/0 8/0/0 8/0/0 8/0/0"),
  ("annotatedOuterCounter", "0/0/0 -2/0/0 -4/0/0 -5/0/0 -5/0/0"),
  ("annotatedEffect", "0/0/0 1/0/0 3/0/0 6/0/0 10/0/0")]

open Examples.SurfaceElab (frame production surface showEnv)

/-- The word written in `s`, as `solc` writes it. -/
def word (s : String) : String :=
  match s.toInt? with
  | some v => if v < 2 ^ 255 then s else s!"-{2 ^ 256 - v}"
  | none => s

/-- The contract at a nonzero address (address zero holds no code), its first local `n`, the
others at their defaults. -/
def start (n : Nat) : (Γ : Ctx) → State Corpus Γ
  | [] => { State.init Corpus with tx := { selfAddress := Examples.SurfaceElab.seedPrim 1 .uint } }
  | .val p :: Γ => (start n Γ).push (t := .val p)
      (if Γ.isEmpty then Examples.SurfaceElab.seedPrim n p else PrimTy.dflt p)
  | t :: Γ => Examples.SurfaceElab.seedState Corpus 0 true (t :: Γ)

/-- One entry of a `solc` row, from a run whose result is the newest local, or `out` when it
leaves none; each loop is entered at most 45 times. -/
def outcome (n : Nat) {Γ : Ctx} (s : Stmt Corpus Γ Γ) : String :=
  match s.runF 45 (start n Γ) with
  | .error .diverge => "diverge"
  | .error _ => "revert"
  | .ok o =>
    let vars := (SFields.fold Tools.fmtFoldShadow o.st.storage).map fun (x, v) =>
      (toString x, word v)
    let var (x : String) := (vars.lookup x).getD "?"
    s!"{((showEnv Γ o.st.env).head?.map word).getD (var "out")}/{var "total"}/{var "aux"}"

def row (run : Nat → Except String String) : String :=
  match (List.range 5).mapM run with
  | .ok os => " ".intercalate os
  | .error e => s!"refused: {(e.splitOn " (an effect").headD e}"

/-- `d`'s body as a block: `uint n = k; uint r; … out = r;`. -/
def asBlock (d : FunDecl) (k : Nat) : List RawStmt :=
  .decl (.named "uint") "n" (some (.num k)) :: .decl (.named "uint") "r" none :: d.body ++
    [.assign (.name "out") (.name "r")]

/-- The four rows of a function: its body in its own frame, as production and the surface
elaborate it, then as a block, by `elabProgS` and `elabLowered`. -/
def rows (i : Nat) (d : FunDecl) : List (String × String) :=
  let funs := Corpus.funs.take i
  let body := match frame d with
    | none => []
    | some Γ => [
      ("production", row fun n =>
        (production Corpus funs d Γ).map fun b => outcome n (.block b.2)),
      ("surface", row fun n => (surface Corpus funs d Γ).map (outcome n))]
  body ++ [
    ("elabProgS", row fun n =>
      (elabProgS Corpus (asBlock d n)).map fun b => outcome n (.block b.2)),
    ("elabLowered", row fun n => (elabLowered Corpus (asBlock d n)).map (outcome n))]

/-- The rows against solc's, equal verdicts together. -/
def verdict (i : Nat) (f : String) (d : FunDecl) : String :=
  let vs := (rows i d).map fun (w, r) => (w, if solc.lookup f == some r then "as solc"
    else if r.startsWith "refused" then r else s!"DIFFERS: {r}")
  "; ".intercalate <| (vs.map (·.2)).eraseDups.map fun v =>
    let ws := (vs.filter (·.2 == v)).map (·.1)
    if ws.length == 4 then s!"all {v}" else s!"{", ".intercalate ws} {v}"

/--
info: contUpdate: all as solc
contBlock: all as solc
contNested: all as solc
nestedExit: production, surface as solc; elabProgS, elabLowered refused: `return` outside a function's body
returnInner: production, surface as solc; elabProgS, elabLowered refused: `return` outside a function's body
returnSkipsUpdate: production, surface as solc; elabProgS, elabLowered refused: `return` outside a function's body
returnTwoLoops: production, surface as solc; elabProgS, elabLowered refused: `return` outside a function's body
siblingBlocks: all as solc
branchScopes: all as solc
freshEachTurn: all as solc
contPastLocals: all as solc
shadowCounter: all refused: i is already declared, or names a state variable
shadowState: all refused: total is already declared, or names a state variable
tryInLoop: all as solc
loopsInTry: all as solc
breakInTry: all refused: `break`, `continue` or `return` inside `try` inside a loop
innerBreakInTry: all refused: `break`, `continue` or `return` inside `try` inside a loop
returnInTry: production as solc; surface, elabLowered refused: `return` inside `try` on the surface; elabProgS refused: `return` outside a function's body
uncheckedBody: all as solc
uncheckedAround: all as solc
uncheckedReturn: production, surface as solc; elabProgS, elabLowered refused: `return` outside a function's body
uncheckedTest: all as solc
uncheckedInner: all as solc
uncheckedDec: all refused: `++` or `−−` inside an expression in `unchecked`
postIncrement: all as solc
shortCircuit: all as solc
callInCondition: all as solc
incrementInIf: production, surface as solc; elabProgS, elabLowered refused: `return` outside a function's body
orIncrement: all as solc
decrementCondition: all as solc
forCondition: all refused: i++ < n: a loop's condition needs a statement before it
doCondition: production, elabProgS refused: first1 || (i++ < n): a loop's condition needs a statement before it; surface, elabLowered refused: i++ < n: a loop's condition needs a statement before it
forCallCondition: all refused: tick(i) < 50: a loop's condition needs a statement before it
setThenBreak: all as solc
returnOrBreak: production, surface as solc; elabProgS, elabLowered refused: `return` outside a function's body
doWhileExits: production, surface as solc; elabProgS, elabLowered refused: `return` outside a function's body
breakInBlock: production, surface as solc; elabProgS, elabLowered refused: `return` outside a function's body
annotatedFor: all as solc
annotatedUnchecked: all as solc
annotatedJumps: production, surface as solc; elabProgS, elabLowered refused: `return` outside a function's body
annotatedOuterCounter: all as solc
annotatedEffect: all refused: i++ < n: a loop's condition needs a statement before it
-/
#guard_msgs in
#eval Corpus.funs.zipIdx.forM fun ((f, d), i) =>
  if (solc.lookup f).isSome then IO.println s!"{f}: {verdict i f d}" else pure ()

open Lean Elab Command in
run_elab do
  for target in [``renamed_holds, ``captured_false, ``renamedSurface_holds,
      ``capturedSurface_false, ``inlined_captured] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntElabSurface
