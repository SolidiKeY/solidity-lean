import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.Arithmetic

namespace Solidity.Examples.Lowering.Sim.UncheckedV2
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering

example : diagramV3.Assoc Coverage.uncheckedBody Coverage.uncheckedEmitted
    Solidity.Lowering.V07.ContextMap.empty := UncheckedV2.unchecked_associated

example (b : Body) (u : Emitted) (m : Solidity.Lowering.V07.ContextMap b.ctx u.Γ)
    (h : AssociationV2.AssocV2 b u m) : diagramV3.Assoc b u m :=
  UncheckedV2.of_assocV2 h

example [FreshNames] : diagramV3.FrameTotal := UncheckedV2.frame_matching

#print axioms UncheckedV2.unchecked_associated
#print axioms UncheckedV2.initial_matching
#print axioms UncheckedV2.frame_matching
#print axioms UncheckedV2.empty_normalization
#check @UncheckedV2.arithmetic_simulates
#print axioms UncheckedV2.arithmetic_simulates

end Solidity.Examples.Lowering.Sim.UncheckedV2

private def producerTag {C : Solidity.Contract} {Γ Δ : Solidity.Ctx} : Solidity.Stmt C Γ Δ → String
  | .assignLocal _ (.binop op _ _ _ _) => if op == .add then "checked add" else if op == .addW then "wrapping addW" else "other binop"
  | _ => "other statement"

-- Executable producer regression, not a kernel proof of Production.
private def producerEntry (explicitBlock : Bool) : String := Id.run do
  letI : Solidity.FreshNames := Solidity.Goals.Shrink.Lowering.productionNames
  let C : Solidity.Contract := { vars := [] }
  let body : List Solidity.RawStmt := [.assign (.name "z") (.binop .add (.name "a") (.name "b"))]
  let raw := if explicitBlock then [.unchecked body] else body
  let locals : Solidity.ECtx := [("z", .val .uint), ("a", .val .uint), ("b", .val .uint)]
  match (((Solidity.elabStmtsP C raw).run { funs := [], unchecked := !explicitBlock }).run (locals, 0)).run {} with
  | .error e => return e
  | .ok ((p, _), _) => return String.intercalate "," (p.map fun s => producerTag s.s)

/-- info: ("checked add", "wrapping addW") -/
#guard_msgs in
#eval (producerEntry false, producerEntry true)

example : Solidity.Correctness.Lowering.Total.Decode.binop .addW = none := rfl
