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

open Lean Elab Command in
run_elab do
  for target in [``callee, ``postInc, ``array, ``returned, ``split, ``run_callee,
      ``run_returned] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntTuples
