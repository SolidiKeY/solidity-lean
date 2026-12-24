import Solidity.Examples.Stress.MerkleDistributor.Runs
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# Stress test: a Merkle distributor

`MerkleDistributor/MerkleDistributor.sol` (written for this test) pays `amount` to `account` once
per `index`, against a Merkle proof. It has immutables, custom errors, events, two modifiers,
two-step ownership, a bitmap, a `calldata` proof, `unchecked` and an ERC-20 token.

Input path: `solc_import` of solc's AST. The source stays the unmodified file solc compiles, and the
import reports each function's status and reason, which `contract!` does not.

## Verdicts

| Function | Import | Specification |
|---|---|---|
| `constructor`, `setPaused`, `transferOwnership`, `acceptOwnership` | accepted | proved |
| `isClaimed`, `_setClaimed` | accepted | only what they may write is proved: no clause can name the bit |
| `sweep` | refused; accepted with `try` | proved for `try` |
| `claim` | refused; accepted with `try` | open (`claimTarget`): the loop rule |
| `_verify`, `_hashPair` | accepted | `assignable \nothing`, by the typed run of the adapted contract |

The clauses are the `@custom:key` lines of the source; none mentions an event or the balance the
token holds. Every obligation is a box in the deterministic reading (`Proves`): a reverting run
satisfies it, so "when it reverts" is written as what a completed run found
(`\old(owner) == msg.sender`), and the token does not call back during `sweep` or `claim`
(`docs/options.md`).

`claimTarget`: `sol_auto` ends after about 45 s in the one leaf `false`, at the loop of `_verify`
(`hashLoop` below is the small case). Its clauses say nothing of the bitmap or the proof.
`spec!{ _hashPair }`: `sol_derive` exceeds the 200k heartbeats, `sol_prove` 5 GB:
`abi.encodePacked` of two `bytes32` is a statement per byte (`encodePacked_cost`).

"Each index is paid at most once and only with a valid proof" is neither stated nor proved here.
-/

solc_import "MerkleDistributor/MerkleDistributor.ast.json" hash 0xb39c524b60a1bc9b
  as Solidity.Examples.Stress.MerkleDistributor.MerkleDistributor testing
solc_import "MerkleDistributor/TokenCalls.ast.json" hash 0x542591ac7c86b4ef
  as Solidity.Examples.Stress.MerkleDistributor.TokenCalls testing

namespace Solidity.Examples.Stress.MerkleDistributor

open Solidity.Frontend

local instance : InContract := ⟨MerkleDistributor⟩
open scoped Scoped

/-! ## What the frontend accepts -/

/-- The functions an import refuses, each with its reason. -/
def refused (rows : List ImportRow) : List (String × String) :=
  (rows.filter (·.status != .elaborated)).map fun r => (r.sourceName, r.reason)

#guard MerkleDistributor.report.length == 10 && refused MerkleDistributor.report == [
  ("claim", "MerkleDistributor.sol:76: token.transfer(…): the callee is not a function value"),
  ("sweep", "MerkleDistributor.sol:120: member access .balanceOf on a non-struct")]
#guard Adapted.MerkleDistributor.report.length == 10 && refused Adapted.MerkleDistributor.report == []

/-- Minimal: the result of a typed external call is refused in a condition and in an initializer;
the call as a statement and in a `try` is accepted. -/
example : TokenCalls.report.length = 4 ∧ refused TokenCalls.report = [
    ("condition", "TokenCalls.sol:14: token.transfer(…): the callee is not a function value"),
    ("initializer", "TokenCalls.sol:17: member access .balanceOf on a non-struct")] := by
  decide +kernel

/-! ## The functions' specifications -/

theorem constructor_spec : ⊢ spec!{ constructor } := by sol_prove
theorem isClaimed_spec : ⊢ spec!{ isClaimed } := by sol_prove
theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_prove
theorem transferOwnership_spec : ⊢ spec!{ transferOwnership } := by sol_prove
theorem acceptOwnership_spec : ⊢ spec!{ acceptOwnership } := by sol_prove
theorem setClaimed_spec : ⊢ spec!{ _setClaimed } := by sol_prove
theorem sweep_spec : ⊢ spec[A]{ sweep } := by sol_auto

/-- Open: the clauses of `claim`, which are not the contract-wide property (header). -/
def claimTarget := spec[A]{ claim }

/-- `assignable \nothing` of `_hashPair` and `_verify`, for a completed run. -/
theorem hashPair_keeps {σ τ} (h : Prog.runSt σ Adapted.MerkleDistributor._hashPair = .ok τ) :
    τ.storage = σ.storage := (view_ok (by decide +kernel) h).1
theorem verify_keeps {σ τ} (h : Prog.runSt σ Adapted.MerkleDistributor._verify = .ok τ) :
    τ.storage = σ.storage := (view_ok (by decide +kernel) h).1

/-! ## Each obstacle, alone -/

/-- One function per obstacle. -/
def Small : Contract := contract!{
  function hashLoop(uint256 n) public pure returns (bytes32) {
    bytes32 h = bytes32(n);
    /// @custom:key invariant true
    while (n > 0) { h = keccak256(abi.encodePacked(h)); n = n - 1; }
    return h;
  }
  function plainLoop(uint256 n) public pure returns (bytes32) {
    bytes32 h = bytes32(n);
    /// @custom:key invariant true
    while (n > 0) { h = bytes32(n); n = n - 1; }
    return h;
  }
  ensures words.length == 0 -> \result;
  function noWords(uint256[] calldata words) public pure returns (bool) { return words.length == 0; }
  ensures proof.length == 0 -> \result;
  function noProof(bytes32[] calldata proof) public pure returns (bool) { return proof.length == 0; }
}

section
local instance (priority := high) : InContract := ⟨Small⟩

/-- Control: the same loop without the hash is walked and closed. -/
theorem plain_loop : ⊢ dl!{ [ bytes32 r = plainLoop(n); ] true } := by sol_auto

/--
error: sol_auto: no tactic closes leaf1:
  dl{ ∀ uint n, { r := 0 }, { se1 := n }, { se2 := 0 }, { se4 := se1 }, { se3 := se4 } ⟹ false }
-/
#guard_msgs in
/-- A loop whose body allocates (`abi.encodePacked`) leaves the goal `false`, although the invariant
and the postcondition are `true`: `LeanTaclet.whileClose` is the rule with that premise. For the loop
of the contract, `verify_keeps` holds. -/
example : ⊢ dl!{ [ bytes32 r = hashLoop(n); ] true } := by sol_auto

/--
error: sol_auto: no tactic closes leaf1:
  dl{ ∀ uint m, ∀ uint x,
    { se1 := ‹Tm.app2 (Op2.binop BinOp.bor ⋯) (Tm.pvV Idx.here.there.there) (Tm.pvV Idx.here.there.there.there)› },
    { r := ‹Tm.app2 (Op2.binop BinOp.band ⋯) (Tm.pvV Idx.here) (Tm.pvV Idx.here.there.there.there)› } ⟹ r = m }
-/
#guard_msgs in
/-- `isClaimed` after `_setClaimed` is statable as a box and needs this law, absorption with symbolic
operands. The closers have `x & x`, and `&` with `0` and `1` (`Calculus/CloseLemmas.lean`). -/
example : ⊢ dl!{ [ uint r = (x | m) & m; ] r == m } := by sol_auto

/-- Control: a clause names a `uint256[] calldata` parameter. -/
theorem noWords_spec : ⊢ spec!{ noWords } := by sol_auto

/-- error: Solidity elaboration failed: unknown name proof -/
#guard_msgs in
/-- A clause cannot name a `bytes32[]` parameter. -/
example := spec!{ noProof }

/--
error: Solidity elaboration failed: p has narrow positions none where ·[]#bytes 32 bits wide are expected: solc converts no reference type to one of another element type
-/
#guard_msgs in
/-- A formula cannot pass a `bytes32[]` variable. -/
example := dl!{ [ bool r = noProof(p); ] true }

end

/-- Whether `ensures e;` parses. -/
def clauseParses (e : String) : Lean.CoreM Bool := do
  let s := s!"contract!\{ uint x; ensures {e}; function f() public \{ } }"
  return (Lean.Parser.runParserCategory (← Lean.getEnv) `term s).isOk

/-- info: [true, false, false, false, false] -/
#guard_msgs in #eval ["x == 1", "x & 1 == 1", "x >> 8 == 1", "f(x) == 1", "keccak256(x) == 1"].mapM clauseParses

/-- The statements of a program, branches not entered. -/
def steps {C : Contract} : {Γ Γ' : Ctx} → Prog C Γ Γ' → Nat
  | _, _, .nil => 0
  | _, _, .cons _ P => steps P + 1

/-- The branches of `_hashPair`'s conditional. -/
noncomputable def hashPairBranches : Nat × Nat :=
  match Adapted.MerkleDistributor._hashPair with
  | .cons _ (.cons (.ite _ thn els) .nil) => (steps thn, steps els)
  | _ => (0, 0)

/-- `keccak256(abi.encodePacked(a, b))` of two `bytes32` is a program of two statements for each of
its 64 bytes and nine more, once per branch. -/
theorem encodePacked_cost : hashPairBranches = (137, 137) := by decide +kernel

/-- info: 'Solidity.Examples.Stress.MerkleDistributor.constructor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constructor_spec
/-- info: 'Solidity.Examples.Stress.MerkleDistributor.isClaimed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isClaimed_spec
/-- info: 'Solidity.Examples.Stress.MerkleDistributor.setPaused_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setPaused_spec
/-- info: 'Solidity.Examples.Stress.MerkleDistributor.transferOwnership_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transferOwnership_spec
/-- info: 'Solidity.Examples.Stress.MerkleDistributor.acceptOwnership_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms acceptOwnership_spec
/-- info: 'Solidity.Examples.Stress.MerkleDistributor.setClaimed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setClaimed_spec
/-- info: 'Solidity.Examples.Stress.MerkleDistributor.sweep_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sweep_spec
/-- info: 'Solidity.Examples.Stress.MerkleDistributor.hashPair_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hashPair_keeps
/-- info: 'Solidity.Examples.Stress.MerkleDistributor.verify_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms verify_keeps

end Solidity.Examples.Stress.MerkleDistributor
