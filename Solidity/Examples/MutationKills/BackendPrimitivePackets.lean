import Solidity.Backend.PrimitivePackets.Bitwise.Selected
import Solidity.Backend.PrimitivePackets.Comparisons.LocalReads

/-!
# Mutation kills: instruction packets of primitive operations

Each theorem is a law of a definition of `Backend/PrimitivePackets/Bitwise/` or
`Backend/PrimitivePackets/Comparisons/` that one small change of the definition breaks,
where the core modules importing it still checked (`Bridge/` was not run).  The docstrings
name the change.
-/

namespace Solidity.Examples.MutationKills.BackendPrimitivePackets
open Solidity.Backend.PrimitivePackets Solidity.Evm

/-- Off the three bitwise operators the packet's core operator is `&`.
Mutant: the default arm of `coreOp` is `|`. -/
theorem coreOp_unsupported (op : Source.BinOp) (h : ¬ Bitwise.Supported op) :
    Bitwise.coreOp op = .band := by
  cases op <;> first | rfl | exact absurd (by simp [Bitwise.Supported]) h

/-- Off the three bitwise operators the packet's opcode is `AND`, as `coreOp` says.
Mutant: the default arm of `instruction` is `OR`. -/
theorem instruction_unsupported (op : Source.BinOp) (h : ¬ Bitwise.Supported op) :
    Bitwise.instruction op = .and := by
  cases op <;> first | rfl | exact absurd (by simp [Bitwise.Supported]) h

/-- Off the three bitwise operators the value function is `0`.
Mutant: the default arm of `value` is `1`. -/
theorem value_unsupported (op : Source.BinOp) (h : ¬ Bitwise.Supported op) (x y : Nat) :
    Bitwise.value op x y = 0 := by
  cases op <;> first | rfl | exact absurd (by simp [Bitwise.Supported]) h

/-- The signed packet loads its operands in the order of the unsigned one and ends with
the same opcode.  Mutant: `signedExpression` with its operands swapped. -/
theorem signed_code (C : Contract) (base : Nat) (op : Source.BinOp)
    (h : Bitwise.Supported op) :
    (Memory.compileVal base (Frag.init _) (Bitwise.signedExpression C op)).map
      (fun c => c.code) = some (Bitwise.code base op) := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- The compared Source type has every value of its target carrier.
Mutant: `Comparisons.ty` 248 bits wide. -/
theorem ty_covers_prim (signed : Bool) (z : Int)
    (h : (Comparisons.prim signed).inRange z = true) :
    (Comparisons.ty signed).lo ≤ z ∧ z ≤ (Comparisons.ty signed).hi := by
  cases signed
  · have h : 0 ≤ z ∧ z < ((2 ^ 256 : Nat) : Int) := of_decide_eq_true h
    change 0 ≤ z ∧ z ≤ ((2 ^ 256 : Nat) : Int) - 1
    omega
  · have h : -((2 ^ 255 : Nat) : Int) ≤ z ∧ z < ((2 ^ 255 : Nat) : Int) := of_decide_eq_true h
    change -((2 ^ 255 : Nat) : Int) ≤ z ∧ z ≤ ((2 ^ 255 : Nat) : Int) - 1
    omega

/-- info: 'Solidity.Examples.MutationKills.BackendPrimitivePackets.coreOp_unsupported' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms coreOp_unsupported
/-- info: 'Solidity.Examples.MutationKills.BackendPrimitivePackets.instruction_unsupported' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms instruction_unsupported
/-- info: 'Solidity.Examples.MutationKills.BackendPrimitivePackets.value_unsupported' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms value_unsupported
/-- info: 'Solidity.Examples.MutationKills.BackendPrimitivePackets.signed_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms signed_code
/-- info: 'Solidity.Examples.MutationKills.BackendPrimitivePackets.ty_covers_prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ty_covers_prim

end Solidity.Examples.MutationKills.BackendPrimitivePackets
