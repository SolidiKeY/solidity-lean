import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# Stress test, enumerable map: what is refused or stays open

Each construct or claim of `Stress/EnumerableMap.lean` that the front end refuses or
`sol_prove` leaves open, on `Small`. `fail_if_success` pins that the tactic stops; it does
not say that the claim is false. The disjunction makes Lean check that the claim is well formed.
-/
namespace Solidity.Examples.Stress.EnumerableMap.Blockers

open Lean Elab Command Parser in
/-- Fails unless `contract!{ s }` parses exactly when `ok`. -/
def parses (s : String) (ok : Bool) : CommandElabM Unit := do
  let r := runParserCategory (← getEnv) `command s!"def C := contract!\{ {s} }"
  unless r.isOk == ok do throwError "unexpected parser verdict on {s}"
/-! `at_refused`: `at` is a Lean keyword; the escaped name parses. -/
run_cmd parses "function at(uint i) { }" false
run_cmd parses "function «at»(uint i) { }" true
/-! `comments_refused`: no form of Solidity comment is read between members. -/
run_cmd parses "uint x; // note\n uint y;" false
run_cmd parses "uint x; /// note\n uint y;" false
run_cmd parses "uint x; /* note */ uint y;" false
run_cmd parses "uint x; uint y;" true

/-- One function per blocker. -/
def Small : Contract := contract!{
  address owner;
  address[] ks;
  mapping(address => uint256) ix;
  error Missing(uint256 n);
  event Seen(uint256 n);
  ensures \forall uint256 j; j < ks.length -> ks[j] == \old(ks[j]);
  function idle() external { }
  requires \forall uint256 j; j < ks.length -> ix[ks[j]] == j + 1;
  ensures \forall uint256 j; j < ks.length -> ix[ks[j]] == j + 1;
  function linked() external { owner = msg.sender; }
  ensures ks.length == \old(ks.length);
  function loop(uint256 n) external {
    uint256 m = ks.length;
    /// @custom:key invariant m == ks.length
    for (uint256 i = 0; i < n; ) { ix[msg.sender] = i; ++i; }
  }
  ensures ks.length == 0;
  function wipe() external {
    uint256 m = ks.length;
    /// @custom:key invariant true
    for (uint256 i = 0; i < m; ) { address k = ks[i]; delete ix[k]; unchecked { ++i; } }
    delete ks;
  }
  ensures (\result).length == ks.length;
  function all() external view returns (address[] memory) { return ks; }
  function copy() external view returns (address[] memory) { return ks; }
  function give(address to) external {
    require(msg.sender == owner);
    require(to != address(0));
    owner = to;
  }
  function bump(uint256 n) external { ix[owner] += n; }
}
local instance : InContract := ⟨Small⟩
open scoped Scoped
/-- `element_frame`: `ks[j] == \old(ks[j])` below the length, although nothing is written.
So no clause above frames the elements of `_keys`; the lengths and mappings are framed. -/
example : (⊢ spec!{ idle }) ∨ True := by
  fail_if_success (left; sol_prove; done)
  exact .inr trivial
/-- `quantified_link`: an array and its inverse index, kept by a write elsewhere. -/
example : (⊢ spec!{ linked }) ∨ True := by
  fail_if_success (left; sol_prove; done)
  exact .inr trivial
/-- `loop_length`: the length of an array the loop does not write. -/
example : (⊢ spec!{ loop }) ∨ True := by
  fail_if_success (left; sol_prove; all_goals (sol_leaf; sol_close); done)
  exact .inr trivial
/-- `loop_delete`: an array deleted after a loop is empty. This is what `clear` needs. -/
example : (⊢ spec!{ wipe }) ∨ True := by
  fail_if_success (left; sol_prove; all_goals (sol_leaf; sol_close); done)
  exact .inr trivial
/-- `copy_element`: an element of a memory copy of a storage array. -/
example : (⊢ dl!{ i < ks.length → [ address[] memory r = copy(); ] r[i] == ks[i] }) ∨ True := by
  fail_if_success (left; sol_prove; all_goals (sol_leaf; sol_close); done)
  exact .inr trivial
/-- `overflow_reverts`: a checked `+=` past the largest word. -/
example : (⊢ dl!{ ix[owner] > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - v →
    [ bump(v); ] false }) ∨ True := by
  fail_if_success (left; sol_prove; done)
  exact .inr trivial
/-- `disjunctive_premise`: two reasons to revert in one premise; each alone is proved. -/
example : (⊢ dl!{ msg.sender != owner ∨ to == 0 → [ give(to); ] false }) ∨ True := by
  fail_if_success (left; sol_prove; done)
  exact .inr trivial
example : ⊢ dl!{ msg.sender != owner → [ give(to); ] false } := by sol_prove
example : ⊢ dl!{ to == 0 → [ give(to); ] false } := by sol_prove
/-! `reference_result`: clauses on a function that returns an array. -/
/-- error: Solidity elaboration failed: all returns a reference (uint[]): a call's value is a value type -/
#guard_msgs in example := spec!{ all }
/-- `event_dropped`: the log leaves no statement, so no clause can speak of it. -/
example : Prog.toStr [] (sol{ emit Seen(3); }) = "" := rfl
/-- `error_dropped`: a custom error's name and argument are dropped. -/
example : Prog.toStr [] (sol{ revert Missing(3); }) = "revert();" := rfl
end Solidity.Examples.Stress.EnumerableMap.Blockers
