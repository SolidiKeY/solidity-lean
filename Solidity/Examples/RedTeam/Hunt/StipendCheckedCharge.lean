import Solidity.Stipend.Rule

/-! Operator charges and the checked and wrapping multiplication receivers. -/

namespace Solidity.HuntStipendCheckedCharge

open Solidity.Stipend

variable {C : Contract}

private def product (op : BinOp) (accepts : op.accepts .uint = true)
    (ret : op.ret .uint = .uint) : Nat → Val C [] .uint
  | 0 => .simple (.env .msgValue rfl)
  | n + 1 => .binop op accepts ret (product op accepts ret n) (.simple (.env .msgValue rfl))

private def receiver (v : Val C [] .uint) : Body C :=
  ⟨.cons (.declLocal .uint (.user "y") (some v)) .nil⟩

/-- `receive() external payable { uint y = msg.value * … * msg.value; }`, with eleven factors. -/
def checkedReceiver (C : Contract) : Body C := receiver (product .mul rfl rfl 10)

/-- Eleven `msg.value` factors under checked multiplication cost 62 units, above the stipend. -/
theorem checked_product (C : Contract) :
    progCost (checkedReceiver C).prog = some 62 ∧ ¬(rule C).fits (checkedReceiver C) :=
  ⟨rfl, of_decide_eq_true rfl⟩

/-- The same receiver with wrapping multiplication costs 22 units and fits the stipend. -/
theorem wrapping_product (C : Contract) :
    let b : Body C := receiver (product .mulW rfl rfl 10)
    progCost b.prog = some 22 ∧ (rule C).fits b :=
  ⟨rfl, of_decide_eq_true rfl⟩

/-- On two one-unit operands, admitted checked binary arithmetic costs seven units and wrapping costs three. -/
theorem binary_charges (C : Contract) :
    let x : Val C [] .uint := .simple (.env .msgValue rfl)
    [valCost (.binop .add rfl rfl x x), valCost (.binop .sub rfl rfl x x),
      valCost (.binop .mul rfl rfl x x), valCost (.binop .div rfl rfl x x),
      valCost (.binop .mod rfl rfl x x)] = List.replicate 5 (some 7) ∧
    [valCost (.binop .addW rfl rfl x x), valCost (.binop .subW rfl rfl x x),
      valCost (.binop .mulW rfl rfl x x)] = List.replicate 3 (some 3) :=
  ⟨rfl, rfl⟩

/-- Signed negation adds three units and Boolean negation adds one. -/
theorem unary_charges (C : Contract) :
    valCost (.unop .neg rfl rfl (.simple (.lit 1 rfl)) : Val C [] .int) = some 4 ∧
    valCost (.unop .not rfl rfl (.simple (.bool true)) : Val C [] .bool) = some 2 :=
  ⟨rfl, rfl⟩

end Solidity.HuntStipendCheckedCharge
