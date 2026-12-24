import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# What the EIP-712 stress test cannot say or prove, each at its smallest

The contract's own refusals are guarded at its import (`Eip712Hashing.lean`). Here are the
clauses the specification language does not parse (`clauses`), the frame `sol_prove` leaves open
(`flags_spec_open`), and the equal hashes the closer does not identify (`rehash_open`), with
what holds instead.
-/

namespace Solidity.Examples.Stress.Eip712Hashing.Refusals

open scoped Scoped

/-- Whether an `ensures` with this expression parses. -/
def clauses (es : List String) : Lean.MetaM (List Bool) := do
  let env ← Lean.getEnv
  return es.map fun e => (Lean.Parser.runParserCategory env `spec_expr e).toOption.isSome

/-- info: [true, true, true] -/
#guard_msgs in #eval clauses ["s > 3", "a == address(0)", "p.wallet == a"]
-- No `uint256(x)` cast, no `type(T).max`, no hash.
/-- info: [false, false, false] -/
#guard_msgs in #eval clauses ["uint256(s) > 3", "x == type(uint256).max", "h == keccak256(x)"]

def Small : Contract := contract!{
  mapping(address => uint256) nonces;
  mapping(address => mapping(uint256 => bool)) flags;
  assignable flags[msg.sender][k];
  function flag(uint256 k) { flags[msg.sender][k] = true; }
  function next() returns (uint256 c) { unchecked { c = nonces[msg.sender]; nonces[msg.sender] = c + 1; } }
}

local instance : InContract := ⟨Small⟩

/-- A frame quantified over both keys of a mapping. -/
theorem flags_spec_open : True := by
  fail_if_success have : ⊢ spec!{ flag } := by sol_prove
  trivial
/-- The same frame at keys the program names. -/
theorem flag_keeps : ⊨ᶠ dl!{ ¬ (j == k) → flags[a][j] == true → [ flag(k); ] flags[a][j] == true } := by
  sol_symex; sol_decide

/-- One word, encoded and hashed twice. -/
theorem rehash_open : True := by
  fail_if_success
    have : ⊨ᶠ dl!{ [ bytes32 a = keccak256(abi.encode(uint8(x))); bytes32 b = keccak256(abi.encode(uint8(x))); ]
      a == b } := by sol_symex; sol_decide
  trivial
/-- Encoded once and hashed twice. -/
theorem rehash_buffer : ⊨ᶠ dl!{ [ bytes memory e = abi.encode(uint8(x)); bytes32 a = keccak256(e);
    bytes32 b = keccak256(e); ] a == b } := by sol_symex; sol_decide

/-- `useNonce` with `c = nonces[msg.sender]++` split in two: what the refused form would do. -/
theorem next_steps : ⊢ dl!{ 0 <= n →
    n < 115792089237316195423570985008687907853269984665640564039457584007913129639935 → nonces[msg.sender] == n →
    [ uint c = next(); ] (c == n ∧ nonces[msg.sender] == n + 1) } := by sol_auto
theorem next_wraps : ⊨ᶠ dl!{
    nonces[msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    ⟨ uint c = next(); ⟩ nonces[msg.sender] == 0 } := by sol_symex; sol_decide

/-- info: 'Solidity.Examples.Stress.Eip712Hashing.Refusals.flag_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flag_keeps

end Solidity.Examples.Stress.Eip712Hashing.Refusals
