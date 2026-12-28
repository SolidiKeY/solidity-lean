import Solidity.Stipend.Rule

/-! Charges for the checked multiplication witness and its wrapping counterpart. -/

namespace Solidity.HuntStipendCheckedCharge

open Solidity.Stipend

variable {C : Contract}

private def product (op : BinOp) (accepts : op.accepts .uint = true)
    (ret : op.ret .uint = .uint) : Nat → Val C [] .uint
  | 0 => .simple (.env .msgValue rfl)
  | n + 1 => .binop op accepts ret (product op accepts ret n) (.simple (.env .msgValue rfl))

private def receiver (v : Val C [] .uint) : Body C :=
  ⟨.cons (.declLocal .uint (.user "y") (some v)) .nil⟩

/-- Eleven `msg.value` factors under checked multiplication cost 62 units, above the stipend. -/
theorem checked_product (C : Contract) :
    let b : Body C := receiver (product .mul rfl rfl 10)
    progCost b.prog = some 62 ∧ ¬(rule C).fits b :=
  ⟨rfl, of_decide_eq_true rfl⟩

/-- The same receiver with wrapping multiplication costs 22 units and fits the stipend. -/
theorem wrapping_product (C : Contract) :
    let b : Body C := receiver (product .mulW rfl rfl 10)
    progCost b.prog = some 22 ∧ (rule C).fits b :=
  ⟨rfl, of_decide_eq_true rfl⟩

end Solidity.HuntStipendCheckedCharge
