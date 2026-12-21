import Solidity.Correctness.Lowering.Total.Decode.Casts
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
import Solidity.Lowering.V07.AddressConversions

namespace Solidity.Examples.Lowering.Total.AddressEnvironment
open Solidity.Correctness.Lowering.Total
open Version.AddressEnvironment

/-- The checked msg.value loop request. -/
def request : Request :=
  ⟨{ vars := [] },
    ⟨.ofPrefixes "se" "sp" "ie" "mv", none,
      [.whileLoop {} (.bool false) [.decl (.named "uint") "loopResult"
        (some (.call "address" [.env .msgValue]))]],
      { funs := [] }, ⟨([], 0), {}⟩⟩, none⟩

/-- Frozen decoding still refuses this exact request. -/
theorem frozen_refuses : Decode.decode request = none := by
  have h : (Decode.decode request).isNone = true := by decide +kernel
  exact Option.isNone_iff_eq_none.mp h

/-- Exact Source syntax: the address node remains inside the numeric projection. -/
def sourceItems : Source.Syn (.list (.item .body)) :=
  .cons (.stmtItem (.whileStmt (.lit (.bool false))
    (.blockStmt (.block (.cons (.stmtItem
      (.simpleStmt (.declVar (.varDecl (.elem Decode.uintElem) none "loopResult")
        (.some (numeric (.member (.ident "msg") "value")))))) .nil))))) .nil

/-- The actual context used by the checked request's Source inference. -/
def sourceContext : Source.Ctx :=
  { env := (Source.Syn.unit (.cons (.contract false Decode.contractName .none .nil .nil)
      .nil)).env, scope := some Decode.contractName, locals := [], rets := [] }

/-- The request's builtin read is typed without a resolution premise. -/
def typedMsg : Source.Typed sourceContext
    (.member (.ident "msg") "value") (.int Source.IntTy.u256) :=
  .magic rfl rfl rfl rfl

/-- Actual initializer inference returns exactly the evaluated conversion derivation. -/
theorem inferred_numeric : Source.Typed.infer sourceContext
    (numeric (.member (.ident "msg") "value")) = some ⟨_, typed typedMsg⟩ := rfl

/-- Inference and execution share the same resolved initializer. -/
theorem inferred_resolved : (typed typedMsg).toR =
    resolved (.magic .msg "value" rfl) := rfl

/-- The inferred program is pinned by explicit Source syntax and context. -/
def sourceOutcome : Option SourceProgram := do
  let C := sourceContext
  let ⟨L, d⟩ ← Source.ItemsD.infer C [] sourceItems
  pure ⟨C.env, C.rets, C.inModifier, .body, [], Source.tysOf L, d.toR⟩

/-- The exact request selects exactly that Source inference outcome. -/
theorem exact_source : decode request = sourceOutcome := by
  rw [fallback frozen_refuses]
  rfl

/-- The versioned decoder accepts the same request, without a new premise.
Reuse the exact Source result to avoid repeating kernel reduction of both decoders. -/
theorem accepts : (decode request).isSome = true := by
  rw [exact_source]
  decide +kernel

/-- High input bits are discarded, not assumed absent. -/
theorem high_bits : ((addressValue ((2^160 : Nat) + 7)).val : Int) = 7 := by
  rw [address_value]
  decide

#print axioms inferred_numeric
#print axioms inferred_resolved
#print axioms Version.AddressEnvironment.msg_association
#print axioms Version.AddressEnvironment.address_value
#print axioms Version.AddressEnvironment.origin
#print axioms frozen_refuses
#print axioms accepts
#print axioms high_bits
#print axioms exact_source
#print axioms Version.AddressEnvironment.expression
#print axioms Version.AddressEnvironment.association
#print axioms Version.AddressEnvironment.resolves
#print axioms Version.AddressEnvironment.eval_resolved
#print axioms Version.AddressEnvironment.eval_msg
#print axioms Version.AddressEnvironment.eval_msg_numeric
#print axioms Version.AddressEnvironment.capture_origin
#print axioms Version.AddressEnvironment.typed
#print axioms Version.AddressEnvironment.modulo
#print axioms Version.AddressEnvironment.source_address
#print axioms Version.AddressEnvironment.source_numeric
#print axioms Version.AddressEnvironment.preserves

end Solidity.Examples.Lowering.Total.AddressEnvironment
