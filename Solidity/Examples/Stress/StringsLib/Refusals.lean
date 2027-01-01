import Solidity.Examples.Stress.StringsLib.Contract
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# StringsLib: what the verifier refused or left open

Each blocker of the contract, cut down to a small checked fact: the refusal itself, or the tactic
that fails.  Two cost the most: no `spec!` obligation can name a returned string, and no
loop that writes memory goes through by its invariant.  An open specification `φ` is stated as
`(⊢ φ) ∨ True`, so `φ` elaborates, and only the tactic can fail on it.
-/

namespace Solidity.StringsLib.Refusals
local instance : InContract := ⟨StringsLib⟩
open scoped Scoped

/-! ### The front end -/

/- One function of fifteen, counting the constructor, is refused: `setLabel`. -/
#guard StringsLib.report.length = 15
#guard (StringsLib.report.filter (·.status != .elaborated)).map (fun r => (r.name, r.status, r.reason)) =
  [("setLabel", .unsupported, "StringsLib.sol:172: labels[id]: a write through calldata or a memory \
    binding of it: solc refuses the first and copies calldata to memory for the second, where the \
    model would share the object")]

/-- The refused store alone, and the same on a `memory` string. -/
def Store : Contract := contract!{
  mapping(uint256 => string) labels;
  function set(uint256 id, string calldata label) external { labels[id] = label; }
  function setMemory(uint256 id, string memory label) external { labels[id] = label; }
}

/- solc copies the string, so nothing is shared.  After the store `calldataCheck` counts the root
`labels` as bound to calldata (`roStmt`, `Syntax/Elab/Context.lean`), as it must for a memory name,
and then refuses the store as a write through it. -/
/-- error: Solidity elaboration failed: labels[id]: a write through calldata or a memory binding of it: solc refuses the first and copies calldata to memory for the second, where the model would share the object -/
#guard_msgs in
example : Fml Store [] := spec[Store]{ set }

example : Fml Store [] := spec[Store]{ setMemory }

/-! ### The clause language -/

/- No obligation from the clauses of a function that returns a string: six of the fifteen. -/
/-- error: Solidity elaboration failed: toDecimalString returns a reference (uint[]): a call's value is a value type -/
#guard_msgs in
example : Fml StringsLib [] := spec!{toDecimalString}

/-- The box over a call that binds the string is a formula, though: open, at the loops below. -/
example : (⊢ dl!{ [ string memory s = toDecimalString(value); ] s.length >= 1 }) ∨ True := by
  fail_if_success (apply Or.inl; sol_prove; done)
  exact .inr trivial

/-- Does the clause language parse `s`? -/
def parses (s : String) : Lean.Elab.Command.CommandElabM Bool :=
  return (Lean.Parser.runParserCategory (← Lean.getEnv) `spec_expr s).toOption.isSome

/- No conversion (`magnitude` is `uint256(value)` from zero on) and no power (the digits of `value`
are bounded by one). -/
/-- info: [true, false, false] -/
#guard_msgs in
#eval ["value == 0", "\\result == uint256(value)", "value < 10 ** 2"].mapM parses

/-! ### Loops that write memory -/

/-- `buffer[cursor] = 48;`, the body of the fill loops. -/
def writeByte : Prog StringsLib [.mem bytesR, .val .uint] [.mem bytesR, .val .uint] :=
  .cons (.assignMem (.index .dyn (.var .here rfl) (.simple (.local (.there .here))))
    (.val (.simple (.lit 48 rfl)))) .nil

/-- It has no frame, which the invariant rules ask for (`Taclet.whileInvariantBox`), so the loops
of `toString` and `toHexString` end in the leaf `false`. -/
example : writeByte.frame = none := rfl

def Fill : Contract := contract!{
  function fill(uint256 n) public pure returns (uint256) {
    bytes memory b = new bytes(n);
    /// @custom:key invariant n <= b.length
    /// @custom:key decreases n
    while (n != 0) { n -= 1; b[n] = 0x30; }
    return b.length;
  }
}

/-- Nothing survives the loop: not `r >= 0` at a symbolic `n`, nor the length at a concrete one. -/
example : (⊢ dl[Fill]{ [ uint r = fill(n); ] r >= 0 }) ∨ True := by
  fail_if_success (apply Or.inl; sol_prove <;> (sol_leaf; sol_close); done)
  exact .inr trivial

example : (⊢ dl[Fill]{ [ uint r = fill(2); ] r = 2 }) ∨ True := by
  fail_if_success (apply Or.inl; sol_prove <;> (sol_leaf; sol_close); done)
  exact .inr trivial

/-! ### Storage strings -/

/-- The lengths of the stored strings are kept (`transferOwnership_keeps`, `StringsLib.lean`); that
their bytes are is left open, though the write is to another slot. -/
example : (⊢ dl!{ k < labels[j].length → { old := storage }
    [ transferOwnership(newOwner); ] find(storage, labels[j][k]) = find(old, labels[j][k]) }) ∨ True := by
  fail_if_success (apply Or.inl; sol_prove; done)
  exact .inr trivial

/-- So a frame clause (`assignable owner`) over a contract with a string mapping is open too. -/
example : (⊢ spec!{transferOwnership}) ∨ True := by
  fail_if_success (apply Or.inl; sol_prove; done)
  exact .inr trivial

/-- And `clearLabel`'s own three clauses, in one obligation. -/
example : (⊢ spec!{clearLabel}) ∨ True := by
  fail_if_success (apply Or.inl; sol_prove; done)
  exact .inr trivial

/-! ### Unchecked arithmetic, and a loop over a string -/

/-- The decrement of `clearLabel`, alone. -/
def Down : Contract := contract!{
  uint256 count;
  function down() external { unchecked { count -= 1; } }
}

/-- It takes one off a symbolic count that does not wrap: open, though
`clearLabel` closes at a concrete one. -/
example : (⊢ dl[Down]{ count = n → n >= 1 → n <= 1000 → [ down(); ] count = n - 1 }) ∨ True := by
  fail_if_success (apply Or.inl; sol_prove; done)
  exact .inr trivial

example : ⊢ dl!{ labelCount = 5 → [ clearLabel(id); ] labelCount = 4 } := by sol_prove

/-- `equal` on two stored strings that differ in a byte: open, as it compares their hashes. (Itself
and another length are `equal_self` and `equal_lengths`, `StringsLib.lean`.) -/
example : (⊢ dl!{ k < labels[i].length → ¬ labels[i][k] = labels[j][k] →
    [ string memory a = labels[i]; string memory b = labels[j]; bool r = equal(a, b); ] r = false }) ∨
    True := by
  fail_if_success (apply Or.inl; sol_prove; done)
  exact .inr trivial

/-- `parseDecimal` on a given number: its invariant says nothing of the value read so far, and the
clause language has no fold to say it with. -/
example : (⊢ dl!{ ⟨ string memory a = "12"; uint r = parseDecimal(a); ⟩ r = 12 }) ∨ True := by
  fail_if_success (apply Or.inl; sol_prove; done)
  exact .inr trivial

end Solidity.StringsLib.Refusals
