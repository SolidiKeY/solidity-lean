import Solidity.Correctness.Lowering.Unchecked.WordProgram
import Solidity.Correctness.Lowering.Unchecked.WordOne
import Solidity.Correctness.Lowering.Unchecked.NamedOne
import Solidity.Syntax.Splice

namespace Solidity.Correctness.Lowering.Unchecked.WordProgramControls

private def Example : Contract := contract!{}

private def increment := sol[Example]{ uint x = 0; unchecked { x++; }; }
private def compound := sol[Example]{ uint x = 0; unchecked { x += 1; }; }
private def checking := sol[Example]{ uint x = 0; x += 1; }
private def byTwo := sol[Example]{ uint x = 0; unchecked { x += 2; }; }
private def redirected := sol[Example]{ uint x = 0; uint z = 0; unchecked { z = x + 1; }; }
private def repeated := sol[Example]{ uint x = 0; unchecked { x++; x++; }; }

private def body (program : Prog Example [] [.val .uint]) :
    Prog Example [.val .uint] [.val .uint] :=
  match program with
  | .cons (.declLocal .uint _ _) rest => rest
  | _ => .nil

example : body (.cons .assumeFalse increment) = .nil := by
  rfl

example :
    (checkWordProgram .add (body (.cons .assumeFalse increment))).isNone = true := by
  rfl

private def sourceIncrement (E : Source.Env) (inc prefixResult : Bool) :
    Source.RStmt E [] false ⟨false, true⟩
      (Source.Agreement.sourceContext [.uint]) (Source.Agreement.sourceContext [.uint]) :=
  .expr (.incDec inc prefixResult (.local .here))

theorem paired_actual_output_accepted (E : Source.Env) (prefixResult : Bool) :
    (checkPairedUpdateV3 [] [] (sourceIncrement E true prefixResult)
      (body increment)).isSome = true := by
  rfl

theorem paired_direction_rejected (E : Source.Env) :
    (checkPairedUpdateV3 [] [] (sourceIncrement E false false)
      (body increment)).isNone = true := by
  rfl

theorem paired_checked_target_rejected (E : Source.Env) :
    (checkPairedUpdateV3 [] [] (sourceIncrement E true false)
      (body checking)).isNone = true := by
  rfl

theorem paired_nonupdate_rejected (E : Source.Env) :
    (checkPairedUpdateV3 [] []
      (.expr (.local .here) : Source.RStmt E [] false ⟨false, true⟩
        (Source.Agreement.sourceContext [.uint]) (Source.Agreement.sourceContext [.uint]))
      (body increment)).isNone = true := by
  rfl

theorem paired_source_slot_rejected (E : Source.Env) :
    (checkPairedUpdateV3 [.uint] []
      (.expr (.incDec true false (.local .here)) : Source.RStmt E [] false ⟨false, true⟩
        (Source.Agreement.sourceContext [.uint, .uint])
        (Source.Agreement.sourceContext [.uint, .uint]))
      (.cons (.assignLocal (.there .here)
        (.binop .addW rfl rfl (.simple (.local (.there .here)))
          (.simple (.lit 1 (by decide))))) .nil :
        Prog Example [.val .uint, .val .uint] [.val .uint, .val .uint])).isNone = true := by
  rfl

#print axioms paired_actual_output_accepted
#print axioms paired_direction_rejected
#print axioms paired_checked_target_rejected
#print axioms paired_nonupdate_rejected
#print axioms paired_source_slot_rejected

private def decrement := sol[Example]{ uint x = 0; unchecked { x -= 1; }; }

private def sourceCompound (E : Source.Env) (inc : Bool) :
    Source.RStmt E [] false ⟨false, true⟩
      (Source.Agreement.sourceContext [.uint]) (Source.Agreement.sourceContext [.uint]) :=
  .expr (.compound (if inc then .add else .sub) (.local .here)
    (.const (Source.Q.ofInt 1)) (by cases inc <;> rfl))

theorem paired_compound_v3_accepted (E : Source.Env) (inc : Bool) :
    (checkPairedUpdateV3 [] [] (sourceCompound E inc)
      (if inc then body compound else body decrement)).isSome = true := by
  cases inc <;> rfl

theorem paired_increment_v3_accepted (E : Source.Env) (inc prefixResult : Bool) :
    (checkPairedUpdateV3 [] [] (sourceIncrement E inc prefixResult)
      (if inc then body increment else body decrement)).isSome = true := by
  cases inc <;> rfl

theorem paired_compound_v3_direction_rejected (E : Source.Env) :
    (checkPairedUpdateV3 [] [] (sourceCompound E false) (body compound)).isNone = true := by
  rfl

theorem paired_compound_v3_amount_rejected (E : Source.Env) :
    (checkPairedUpdateV3 [] []
      (.expr (.compound .add (.local .here) (.const (Source.Q.ofInt 2)) (by rfl)) :
        Source.RStmt E [] false ⟨false, true⟩
          (Source.Agreement.sourceContext [.uint]) (Source.Agreement.sourceContext [.uint]))
      (body compound)).isNone = true := by
  rfl

theorem paired_compound_v3_checked_rejected (E : Source.Env) :
    (checkPairedUpdateV3 [] [] (sourceCompound E true) (body checking)).isNone = true := by
  rfl

#print axioms paired_compound_v3_accepted
#print axioms paired_increment_v3_accepted
#print axioms paired_compound_v3_direction_rejected
#print axioms paired_compound_v3_amount_rejected
#print axioms paired_compound_v3_checked_rejected

theorem compound_increment_same : compound = increment := by
  rfl

theorem actual_output_accepted : (checkWordProgram .add (body increment)).isSome = true := by
  rfl

theorem wrong_operator_rejected : (checkWordProgram .sub (body increment)).isNone = true := by
  rfl

theorem checked_output_rejected : (checkWordProgram .add (body checking)).isNone = true := by
  rfl

theorem extra_statement_rejected : (checkWordProgram .add (body repeated)).isNone = true := by
  rfl

private def bodyTwo (program : Prog Example [] [.val .uint, .val .uint]) :
    Prog Example [.val .uint, .val .uint] [.val .uint, .val .uint] :=
  match program with
  | .cons (.declLocal .uint _ _) (.cons (.declLocal .uint _ _) rest) => rest
  | _ => .nil

theorem actual_increment_associated : (checkWordOne true (body increment)).isSome = true := by
  rfl

theorem redirected_general_accepted : (checkWordProgram .add (bodyTwo redirected)).isSome = true := by
  rfl

theorem redirected_increment_rejected : (checkWordOne true (bodyTwo redirected)).isNone = true := by
  rfl

theorem by_two_general_accepted : (checkWordProgram .add (body byTwo)).isSome = true := by
  rfl

theorem by_two_increment_rejected : (checkWordOne true (body byTwo)).isNone = true := by
  rfl

local instance : FreshNames := inferInstance

example (base : String) (h : base ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"])
    (index : Nat) : Var.ofName (toString (Var.fresh base index)) = .fresh base index := by
  change Var.ofName (FreshNames.name base index) = _
  unfold Var.ofName
  rw [FreshNames.roundTrip base h index]

private def contextX : NCtx := [(.user "x", .val .uint)]
private def rawIncrement : RawStmt := .incDec .postInc (.name "x")
private def rawWrapping : RawStmt := .opAssign .addW (.name "x") (.num 1)

theorem named_actual_output_accepted :
    (checkNamedOne contextX rawIncrement rawWrapping (body increment)).isSome = true := by
  decide

theorem raw_destination_rejected :
    (checkRawOne rawIncrement (.opAssign .addW (.name "z") (.num 1))).isNone = true := by
  rfl

theorem raw_checked_operation_rejected :
    (checkRawOne rawIncrement (.opAssign .add (.name "x") (.num 1))).isNone = true := by
  rfl

theorem raw_increment_tokens_accepted (token : IncDec) :
    (checkRawOne (.incDec token (.name "x"))
      (.opAssign (if token.isIncrement then .addW else .subW) (.name "x") (.num 1))).isSome = true := by
  cases token <;> rfl

private def oldSlotProgram {Γ : Ctx} (slot : Idx Γ (.val .uint)) : Prog Example Γ Γ :=
  .cons (.assignLocal slot (.binop .addW rfl rfl (.simple (.local slot))
    (.simple (.lit 1 (by decide))))) .nil

private def shadowed : NCtx := [(.user "x", .val .uint), (.user "x", .val .uint)]

theorem outer_slot_shape_accepted :
    (checkWordOne true (oldSlotProgram (Γ := shadowed.ctx) (.there .here))).isSome = true := by
  rfl

theorem shadowed_outer_slot_rejected :
    (checkNamedOne shadowed rawIncrement rawWrapping
      (oldSlotProgram (Γ := shadowed.ctx) (.there .here))).isNone = true := by
  decide

private def wrongType : NCtx := [(.user "x", .val .bool), (.user "x", .val .uint)]

theorem shadowed_type_rejected :
    (checkNamedOne wrongType rawIncrement rawWrapping
      (oldSlotProgram (Γ := wrongType.ctx) (.there .here))).isNone = true := by
  decide

section ParsedNames

private def parsedContext : NCtx :=
  [(.user "ie1", .val .uint), (.fresh "ie" 1, .val .uint)]
private def parsedInput : RawStmt := .incDec .postInc (.name "ie1")
private def parsedOutput : RawStmt := .opAssign .addW (.name "ie1") (.num 1)

theorem parsed_name_accepted :
    (checkNamedOne parsedContext parsedInput parsedOutput
      (oldSlotProgram (Γ := parsedContext.ctx) (.there .here))).isSome = true := by
  decide

theorem parsed_user_slot_rejected :
    (checkNamedOne parsedContext parsedInput parsedOutput
      (oldSlotProgram (Γ := parsedContext.ctx) .here)).isNone = true := by
  decide

local instance : FreshNames := .ofPrefixes "se" "sp" "idx" "mv" (by decide +kernel)

private def customContext : NCtx :=
  [(.user "idx1", .val .uint), (.fresh "ie" 1, .val .uint)]
private def customInput : RawStmt := .incDec .postInc (.name "idx1")
private def customOutput : RawStmt := .opAssign .addW (.name "idx1") (.num 1)

theorem custom_parsed_name_accepted :
    (checkNamedOne customContext customInput customOutput
      (oldSlotProgram (Γ := customContext.ctx) (.there .here))).isSome = true := by
  decide

theorem custom_user_slot_rejected :
    (checkNamedOne customContext customInput customOutput
      (oldSlotProgram (Γ := customContext.ctx) .here)).isNone = true := by
  decide

end ParsedNames

#print axioms compound_increment_same
#print axioms actual_output_accepted
#print axioms wrong_operator_rejected
#print axioms checked_output_rejected
#print axioms extra_statement_rejected
#print axioms actual_increment_associated
#print axioms redirected_general_accepted
#print axioms redirected_increment_rejected
#print axioms by_two_general_accepted
#print axioms by_two_increment_rejected
#print axioms named_actual_output_accepted
#print axioms raw_destination_rejected
#print axioms raw_checked_operation_rejected
#print axioms raw_increment_tokens_accepted
#print axioms outer_slot_shape_accepted
#print axioms shadowed_outer_slot_rejected
#print axioms shadowed_type_rejected
#print axioms parsed_name_accepted
#print axioms parsed_user_slot_rejected
#print axioms custom_parsed_name_accepted
#print axioms custom_user_slot_rejected

end Solidity.Correctness.Lowering.Unchecked.WordProgramControls
