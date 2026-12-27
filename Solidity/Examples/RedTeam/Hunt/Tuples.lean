import Solidity.Calculus.Closers
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Examples.RedTeam.Source.Run
import Solidity.Syntax.Splice

/-!
# Tuple hunt: a storage component is copied to memory too early

**Claim.** `Solidity/Syntax/Elab/Stmt.lean:683` (`elabTupleWith`): each component goes "into a fresh
temporary, left to right, then each target [is] assigned its temporary". So
`st.x = 5; (m, k) = (st, inc());`, with `m` a memory struct, `st` a storage one and `inc()` adding
one to `st.x`, leaves `m.x == 5`, and the calculus derives it.

**Outside source.** solc 0.8.38 evaluates every component first, a storage component to a storage
reference, and converts the tuple to the target types afterwards. The copy to memory therefore sees
the effects of the later components: `m.x == 6`. The runtime code (legacy and via-IR, optimizer
off), run on `@ethereumjs/evm` (Osaka), returns 6 for each program below except `split`, which
returns 5.

**Culprit.** The temporary of a memory target is `T memory mv = e;`, which copies at the component's
position. `lowerReturn` (`Solidity/Syntax/Elab/Lower.lean:452`) has the same order: with no
component reading a return variable, `return (st, inc());` is `m = st; k = inc();`. So has, by
reading only, a tuple declaration (`direct`, `Stmt.lean:753`); `sol{ … }` has no syntax for one with
a data location, and no theorem here covers it.

**Witness.** `callee`, `postInc`, `array` and `returned` are derivable and false of the compiled
code; `run_callee` and `run_returned` are the typed runs. `split` is the program whose result the
model gives to the tuple.

**The source semantics** (not the calculus) agrees with solc on the tuple declaration, whose values
it converts after the evaluation (`pushVals`), and not on the `return`, whose components it converts
one by one
(`retTuple`, `Solidity/Source/Eval.lean:1160`): the `#guard`s at the end.

**Not a documented limit.** `docs/solc-alignment.md` ("Evaluation order") records the implicit
copies of *internal-call arguments* as a via-IR gap (`copiesBeforeEffects`). This is a tuple, and
legacy differs as well. The same section's "Reference-source/target ordering also has documented
limits" names no case, and the reference-return tuples listed as open in `docs/semantic-gaps.md` are
a missing feature, where `returned` is accepted.

**Suggested fix.** Bind a storage component of a memory target to a storage alias and copy it with
the assignments, or refuse the tuple when a later component has an effect; the same for
declarations, in `lowerReturn` and in `retTuple`.

**The other tuple forms** (`Classes`) follow solc 0.8.38 on the programs tried, or are refused. Its
rule: the right side is evaluated first, then the locations on the left, left to right, then the
values are stored right to left. Each program was run as above, a refused one from the values its
section names, with the same result in both pipelines.
-/

namespace Solidity.HuntTuples

def C : Contract := contract!{
  struct S { uint x; uint y; }
  S st; uint c; uint[] a;
  function inc() internal returns (uint r) { st.x += 1; r = 9; }
  function pair() internal returns (S memory m, uint k) { return (st, inc()); } }

local instance : InContract := ⟨C⟩

section Calculus
open scoped Scoped

/-- Actual: 5. solc: 6. -/
theorem callee : ⊢ dl!{ ⟨ st.x = 5; S memory m; uint k; (m, k) = (st, inc()); c = m.x; ⟩
    c == 5 } := by sol_prove

/-- No call is needed. Actual: 5. solc: 6. -/
theorem postInc : ⊢ dl!{ ⟨ st.x = 5; S memory m; uint k; (m, k) = (st, st.x++); c = m.x; ⟩
    c == 5 } := by sol_prove

/-- A dynamic array. Actual: 5. solc, from the empty array: 6. -/
theorem array : ⊢ dl!{ a.length == 0 →
    ⟨ a.push(5); uint[] memory m; uint k; (m, k) = (a, a[0]++); c = m[0]; ⟩ c == 5 } := by
  sol_prove

/-- The tuple of a `return`. Actual: 5. solc: 6. -/
theorem returned : ⊢ dl!{ ⟨ st.x = 5; S memory m; uint k; (m, k) = pair(); c = m.x; ⟩
    c == 5 } := by sol_prove

/-- Control: two statements copy before the call. Actual and solc: 5. -/
theorem split : ⊢ dl!{ ⟨ st.x = 5; S memory m; uint k; m = st; k = inc(); c = m.x; ⟩
    c == 5 } := by sol_prove

end Calculus

/-- Actual: the typed run passes the `assert` that fails in solc's code, and fails the other. -/
theorem run_callee :
    (Prog.run (State.init C) (sol[C]{ st.x = 5; S memory m; uint k; (m, k) = (st, inc());
      assert(m.x == 5); } : Prog C [] _)).isOk = true ∧
    (Prog.run (State.init C) (sol[C]{ st.x = 5; S memory m; uint k; (m, k) = (st, inc());
      assert(m.x == 6); } : Prog C [] _)).isOk = false := by decide +kernel

theorem run_returned :
    (Prog.run (State.init C) (sol[C]{ st.x = 5; S memory m; uint k; (m, k) = pair();
      assert(m.x == 5); } : Prog C [] _)).isOk = true ∧
    (Prog.run (State.init C) (sol[C]{ st.x = 5; S memory m; uint k; (m, k) = pair();
      assert(m.x == 6); } : Prog C [] _)).isOk = false := by decide +kernel

section Source
open Solidity.Roadmap (Pipeline)
open Solidity.Examples.RedTeam.Source (run ret)

def src : String := "
contract U {
  struct S { uint x; uint y; }
  S st;
  function inc() internal returns (uint r) { st.x += 1; r = 9; }
  function pair() internal returns (S memory m, uint k) { return (st, inc()); }
  function declared() external returns (uint) {
    st.x = 5; (S memory m, uint k) = (st, inc()); return m.x; }
  function returned() external returns (uint) {
    st.x = 5; (S memory m, uint k) = pair(); return m.x; }
}"

/-- The source semantics returns `n` from `f`, after the deployment. -/
def gives (p : Pipeline) (f : String) (n : Nat) : Bool :=
  run p src "U" [⟨f, 0, []⟩] == some [.success [], ret n]

-- agreement with solc
#guard gives .legacy "declared()" 6
#guard gives .viaIR "declared()" 6
-- solc, both pipelines: 6
#guard gives .legacy "returned()" 5
#guard gives .viaIR "returned()" 5

end Source

namespace Classes

def D : Contract := contract!{
  struct S { uint x; uint y; }
  S st; S s2; uint c; uint d; uint[] a;
  function inc() internal returns (uint r) { c += 1; r = c; }
  function two() public returns (uint x, uint y) { x = 3; y = 4; }
  function named(uint n) internal returns (uint x, uint y) {
    x = 1; y = 2; if (n == 0) { return (y, x); } x = 7; } }

/-- The run of `P` from the fresh state succeeds, so each of its `assert`s holds. -/
def ok {Γ : Ctx} (P : Prog D [] Γ) : Bool := (Prog.run (State.init D) P).isOk

/-! 1. Swaps of values: all are read before the first is written. -/

theorem swap_locals : ok (sol[D]{
    uint x = 1; uint y = 2; (x, y) = (y, x); assert(x == 2 && y == 1); }) = true := by
  decide +kernel

theorem swap_state : ok (sol[D]{
    c = 1; d = 2; (c, d) = (d, c); assert(c == 2 && d == 1); }) = true := by
  decide +kernel

theorem swap_memory : ok (sol[D]{
    S memory m; m.x = 1; m.y = 2; (m.x, m.y) = (m.y, m.x); assert(m.x == 2 && m.y == 1);
    }) = true := by
  decide +kernel

/-! 2. Swaps of storage structs: solc copies one after the other, the right one first, so from
`st.x = 1`, `s2.x = 2` both end at 1. Swapped storage pointers are only exchanged. -/

-- solc: 1, 1
/-- error: Solidity elaboration failed: a tuple assignment to two targets that are not stack locals -/
#guard_msgs in #check sol[D]{ (st, s2) = (s2, st); }

-- solc: `st.x == 2`, `z == 1`
/-- error: Solidity elaboration failed: st: a tuple's reference target must be a local alias -/
#guard_msgs in #check sol[D]{ uint z; (st, z) = (s2, st.x); }

theorem swap_pointers : ok (sol[D]{
    st.x = 1; s2.x = 2; S storage p = st; S storage q = s2; (p, q) = (q, p);
    assert(p.x == 2 && q.x == 1); }) = true := by
  decide +kernel

/-! 3. A component without a target is still evaluated. -/

/-- `c` is 0. solc: `Panic(0x12)`. -/
theorem skipped_fails : ok (sol[D]{
    (uint x, ) = (1, 1 / c); }) = false := by
  decide +kernel

theorem skipped_runs : ok (sol[D]{
    (uint x, ) = (1, inc()); assert(x == 1 && c == 1); }) = true := by
  decide +kernel

/-! 4. The same target twice: the left value is stored last and stays. -/

theorem twice_local : ok (sol[D]{
    uint x; (x, x) = (1, 2); assert(x == 1); }) = true := by
  decide +kernel

theorem twice_state : ok (sol[D]{
    (c, c) = (1, 2); assert(c == 1); }) = true := by
  decide +kernel

theorem twice_aliased : ok (sol[D]{
    S storage p = st; S storage q = st; (p.x, q.x) = (1, 2); assert(st.x == 1); }) = true := by
  decide +kernel

theorem twice_call : ok (sol[D]{
    (c, c) = two(); assert(c == 3); }) = true := by
  decide +kernel

/-! 5. An index on the left is evaluated after the right side; one with an effect is refused.
solc's results are from an `a` of two zeros and `c == 0`. -/

-- solc: `a[0] == 7`, `z == 0`, `i == 1`
/-- error: Solidity elaboration failed: a[i++]: a tuple's target with an effect -/
#guard_msgs in #check sol[D]{ uint i; uint z; (a[i++], z) = (7, i); }

-- solc: `a[1] == 7`, `z == 0`, `c == 1`
/-- error: Solidity elaboration failed: a[inc()]: a tuple's target with an effect -/
#guard_msgs in #check sol[D]{ uint z; (a[inc()], z) = (7, c); }

/-- `inc()` sets `c` to 1 before `a[c]` is located. -/
theorem index_late : ok (sol[D]{
    a.push(0); a.push(0); uint z; (a[c], z) = (7, inc());
    assert(a[0] == 0 && a[1] == 7 && z == 1); }) = true := by
  decide +kernel

/-! 6. Several returns of a call. -/

theorem internal_call : ok (sol[D]{
    uint x; uint y; (y, x) = two(); assert(x == 4 && y == 3); }) = true := by
  decide +kernel

-- solc: `x == 4`, `y == 3`
/-- error: Solidity elaboration failed: se1(…): an external function value in a tuple assignment -/
#guard_msgs in #check sol[D]{ uint x; uint y; (y, x) = this.two(); }

/-! 7. Named returns: an explicit `return` reads them before it writes them; without one they
stay. -/

theorem named_return : ok (sol[D]{
    (uint x, uint y) = named(0); assert(x == 2 && y == 1); }) = true := by
  decide +kernel

theorem named_fallthrough : ok (sol[D]{
    (uint x, uint y) = named(1); assert(x == 7 && y == 2); }) = true := by
  decide +kernel

/-! 8. Nested tuples and conversions: a component is computed at its own type, then
converted. -/

-- solc: 1, 2, 3
/-- error: Solidity elaboration failed: a tuple is the right-hand side of a tuple assignment or of a `return` -/
#guard_msgs in #check sol[D]{ uint x; uint y; uint z; (x, (y, z)) = (1, (2, 3)); }

/-- The sum overflows `uint8`. solc: `Panic(0x11)`. -/
theorem narrow_sum : ok (sol[D]{
    uint8 p = 200; uint8 q = 100; uint x; uint y; (x, y) = (p + q, 1); }) = false := by
  decide +kernel

theorem widened : ok (sol[D]{
    uint8 p = 200; uint8 q = 100; uint x; uint y; (x, y) = (p, q);
    assert(x == 200 && y == 100); }) = true := by
  decide +kernel

theorem conditional : ok (sol[D]{
    uint x = 1; uint y = 2; (x, y) = x == 1 ? (y, x) : (x, y); assert(x == 2 && y == 1);
    }) = true := by
  decide +kernel

end Classes

open Lean Elab Command in
run_elab do
  for target in [``callee, ``postInc, ``array, ``returned, ``split, ``run_callee, ``run_returned,
      ``Classes.swap_locals, ``Classes.swap_state, ``Classes.swap_memory, ``Classes.swap_pointers,
      ``Classes.skipped_fails, ``Classes.skipped_runs, ``Classes.twice_local,
      ``Classes.twice_state, ``Classes.twice_aliased, ``Classes.twice_call, ``Classes.index_late,
      ``Classes.internal_call, ``Classes.named_return, ``Classes.named_fallthrough,
      ``Classes.narrow_sum, ``Classes.widened, ``Classes.conditional] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntTuples
